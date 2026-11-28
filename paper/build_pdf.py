#!/usr/bin/env python3
"""Print the HTML edition and make its local PDF links portable. Requires pypdf 6."""
import argparse
from collections import Counter
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
from urllib.parse import quote, unquote, urlsplit

from pypdf import PdfReader, PdfWriter
from pypdf.generic import NameObject, TextStringObject

ROOT=Path(__file__).resolve().parents[1]


def annotations(doc):
    for page in doc.pages:
        for ref in page.get('/Annots', []):
            obj=ref.get_object()
            if obj.get('/Subtype')=='/Link':
                yield obj


def rewrite(raw, output):
    reader=PdfReader(raw, strict=True)
    writer=PdfWriter(clone_from=reader)
    expected=Counter()
    for item in annotations(writer):
        action=item.get('/A')
        if not action:
            continue
        action=action.get_object()
        if action.get('/S')!='/URI':
            raise ValueError(f'Unexpected PDF external action {action}')
        old=str(action['/URI'])
        url=urlsplit(old)
        if url.scheme=='file':
            path=Path(unquote(url.path)).resolve()
            if url.netloc not in ('','localhost') or not path.is_relative_to(ROOT) or not path.is_file():
                raise ValueError(f'Invalid source-file URI: {old}')
            rel=quote(path.relative_to(ROOT).as_posix(),safe='/')
            new=rel+('?' + url.query if url.query else '')+('#' + url.fragment if url.fragment else '')
            action[NameObject('/URI')]=TextStringObject(new)
            expected['relative']+=1
        elif url.scheme in ('https','http','mailto'):
            expected['external']+=1
        else:
            raise ValueError(f'Unrecognized URI: {old}')
    # Keep production independent of the build clock while preserving document identity.
    writer.metadata={k:v for k,v in reader.metadata.items() if k not in ('/CreationDate','/ModDate')}
    writer.write(output)
    doc=PdfReader(output,strict=True)
    actual=Counter()
    dests=doc.named_destinations
    for item in annotations(doc):
        if '/Dest' in item:
            dest=item['/Dest']
            if isinstance(dest,str) and dest not in dests:
                raise ValueError(f'Internal link target missing: {dest}')
            actual['internal']+=1
            continue
        uri=str(item['/A']['/URI'])
        u=urlsplit(uri)
        if not u.scheme:
            if u.netloc or Path(unquote(u.path)).is_absolute() or not (ROOT/unquote(u.path)).is_file():
                raise ValueError(f'Nonportable relative PDF link: {uri}')
            actual['relative']+=1
        elif u.scheme in ('https','http','mailto'):
            actual['external']+=1
        else:
            raise ValueError(f'Nonportable PDF URI: {uri}')
    for cat in ('relative','external'):
        if expected[cat]!=actual[cat]:
            raise ValueError(f'Lost {cat} link on rewriting')
    nlinks=sum(1 for _ in annotations(reader))
    if sum(actual.values())!=nlinks or len(doc.pages)!=len(reader.pages) or set(dests)!=set(reader.named_destinations):
        raise ValueError('Changed PDF destinations, link count, or pagination')
    if not doc.outline or len(doc.outline)!=len(reader.outline) or '/StructTreeRoot' not in doc.root_object:
        raise ValueError('Missing document outline or accessibility structure')
    if not all(abs(float(p.mediabox.width)-595.28)<1 and abs(float(p.mediabox.height)-841.89)<1 for p in doc.pages):
        raise ValueError('Unexpected print paper size')
    if '/URI' in doc.root_object:
        raise ValueError('Absolute base URI would override relative links')
    return len(doc.pages),actual


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--chromium',default=os.environ.get('CHROMIUM'),help='Chromium or chrome-headless-shell executable')
    p.add_argument('--no-sandbox',action='store_true',help='Pass Chromium this option on hosts requiring it')
    args=p.parse_args()
    chrome=args.chromium or next((x for x in ('chromium','google-chrome','chrome-headless-shell') if shutil.which(x)),None)
    if not chrome:
        p.error('Pass --chromium PATH or set CHROMIUM to a Chromium executable.')
    subprocess.run([sys.executable,str(ROOT/'paper/build.py')],check=True)
    with tempfile.TemporaryDirectory() as tmp:
        dest=Path(tmp)/'chromium.pdf'
        command=[chrome,'--headless','--disable-background-networking','--disable-gpu','--disable-dev-shm-usage',
                 '--no-pdf-header-footer','--export-tagged-pdf','--generate-pdf-document-outline',
                 f'--user-data-dir={tmp}/profile',f'--print-to-pdf={dest}']
        if args.no_sandbox:
            command.append('--no-sandbox')
        subprocess.run(command+[(ROOT/'paper.html').as_uri()], check=True, stdout=subprocess.PIPE)
        with tempfile.NamedTemporaryFile(dir=ROOT,suffix='.pdf',delete=False) as file:
            staging=Path(file.name)
        try:
            pages,links=rewrite(dest,staging)
            staging.chmod(0o644)
            staging.replace(ROOT/'paper.pdf')
        finally:
            staging.unlink(missing_ok=True)
        print(f'paper.pdf: {pages} A4 pages, {links["internal"]} internal links, '
              f'{links["relative"]} repository-relative links, {links["external"]} external citations')


if __name__=='__main__':
    main()
