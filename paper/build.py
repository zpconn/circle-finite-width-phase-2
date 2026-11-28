#!/usr/bin/env python3
"""Build the offline MathML edition. Requires Python 3.10+ and Pandoc 3."""
import argparse
import base64
import html
import json
import mimetypes
import os
import re
import subprocess
import tempfile
from pathlib import Path
from html.parser import HTMLParser
from urllib.parse import quote, unquote, urlsplit

ROOT = Path(__file__).resolve().parents[1]
SOURCES = [
    ('manuscript.md', 'Manuscript'),
    ('kernel-reference.md', 'Population kernel'),
    ('smooth-theorem.md', 'Smoothness theorem'),
    ('smooth_endpoint_counterexample.md', 'Smooth endpoint counterexample'),
    ('kink_projection.md', 'Boundary projection'),
    ('boundary_transport.md', 'Boundary transport'),
    ('boundary-limit.md', 'Mirrored limit'),
    ('endpoint_integrability.md', 'All-seed endpoints'),
    ('endpoint_growth.md', 'Endpoint growth'),
    ('gaussian_regularity.md', 'Gaussian characteristics'),
    ('gaussian-limit.md', 'Gaussian limit'),
    ('large_n.md', 'Large-grid coefficient'),
    ('uniform-width.md', 'Joint width and grid limit'),
    ('proof-audit.md', 'Fixed-grid proof audit'),
    ('gaussian-proof-audit.md', 'Gaussian proof audit'),
    ('gaussian_kink.md', 'Gaussian coefficient integration'),
    ('boundary_control_check.md', 'Finite-width control'),
    ('boundary_transport_precision.md', 'Coefficient precision'),
    ('target-generality.md', 'Target generality'),
    ('threshold-critical.md', 'Critical-scale gate changes'),
    ('nonlinear-continuum.md', 'Nonlinear continuum validation'),
    ('n3-calibration.md', 'Independent three-node calibration'),
    ('n3_step.md', 'Matched step refinements'),
    ('n3_event.md', 'Event-aware endpoint check'),
    ('n3-endpoint-bound.md', 'Continuation beyond the numerical stop'),
    ('n3_step_stream.md', 'Streaming the largest networks'),
    ('n3-feedback-controls.md', 'Seed and kernel controls'),
    ('n3-log-audit.md', 'Radial logarithmic correction'),
    ('n3-curvature.md', 'Independent width curvature'),
    ('n3-joint-inference.md', 'Joint width-model inference'),
    ('smooth-boundary-audit.md', 'Smooth theorem and endpoint scope'),
    ('full-network-audit.md', 'Nonlinear proof audit'),
    ('gaussian-bridge.md', 'Gaussian initialization bridge'),
    ('signed-row-threshold.md', 'Sufficient width for the endpoint'),
    ('signed-row-audit.md', 'Log-free cubic width bound'),
    ('threshold-necessity.md', 'Critical profile and necessity'),
    ('critical-feedback.md', 'Signed feedback at critical width'),
    ('critical-growing-horizon.md', 'Critical contrast at growing times'),
    ('critical-static-resolvent.md', 'Frozen critical fluctuations'),
    ('critical-tail-audit.md', 'Measured late-time critical alias'),
    ('tier-one.md', 'Machine-checked results'),
    ('related-work.md', 'Related work'),
]
escape = html.escape


def pandoc(args, data=None):
    result = subprocess.run(['pandoc', '--fail-if-warnings', *args], input=data,
                            stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    if result.returncode:
        raise RuntimeError(result.stderr)
    return result.stdout


def appendix_letter(index):
    result = ''
    while index:
        index, remainder = divmod(index - 1, 26)
        result = chr(ord('A') + remainder) + result
    return result


def docid(path):
    return path.stem.replace('_', '-')


def nodes(obj):
    if isinstance(obj, dict):
        if 't' in obj:
            yield obj
        for v in obj.values():
            yield from nodes(v)
    elif isinstance(obj, list):
        for v in obj:
            yield from nodes(v)


def readable(inlines):
    return ''.join(n['c'] if n['t']=='Str' else ' ' for n in nodes(inlines)
                   if n['t'] in ('Str','Space','SoftBreak')).strip()


def normalized_tex(expr):
    # Pandoc's TeX reader recognizes the modern grouped font commands.
    expr = re.sub(r'\{\\(rm|bf|it|cal)(?![a-zA-Z])\s*([^{}]+)\}',
                  lambda m:'{\\math'+m[1]+'{'+m[2]+'}}', expr)
    # texmath omits \tag in visible MathML; preserve numbered cross-references.
    return re.sub(r'\\tag\{([^{}]+)\}',r'\\qquad\\text{(\1)}',expr)


def render(path, included):
    tree=json.loads(pandoc(['-f','markdown+tex_math_single_backslash','-t','json',str(path)]))
    slug=docid(path)
    sections=[]
    for n in nodes(tree['blocks']):
        kind, c=n['t'],n.get('c')
        if kind=='Header':
            level, attrs, content=c
            is_title=level==1
            attrs[0]=slug if is_title else slug+'--'+attrs[0]
            if level==2 and path.name=='manuscript.md':
                sections.append((attrs[0],readable(content)))
            if path.name!='manuscript.md':
                c[0]=min(6,level+1)
        elif kind=='Math':
            c[1]=normalized_tex(c[1])
        elif kind in ('Image','Link'):
            dest=c[2]
            url=urlsplit(dest[0])
            if url.scheme or url.netloc:
                if kind=='Image':
                    raise ValueError(f'Remote image in {path}: {dest[0]}')
                continue
            target=(path.parent/unquote(url.path)).resolve() if url.path else path
            if not target.exists() or not target.is_relative_to(ROOT):
                raise ValueError(f'Invalid local reference {dest[0]} in {path.name}')
            if kind=='Image':
                mime=mimetypes.guess_type(target.name)[0]
                dest[0]=f'data:{mime};base64,'+base64.b64encode(target.read_bytes()).decode()
            elif target in included:
                dest[0]='#'+docid(target)+(('--'+unquote(url.fragment)) if url.fragment else '')
            else:
                dest[0]=quote(target.relative_to(ROOT).as_posix(),safe='/')+('#'+url.fragment if url.fragment else '')
    body=pandoc(['-f','json','-t','html5','--mathml','--syntax-highlighting=none','--wrap=none'],json.dumps(tree))
    body=re.sub(r'(<math display="inline"[^>]*>.*?</math>)',
                lambda m:'<span class="inline-equation">'+m[1]+'</span>',body,flags=re.DOTALL)
    return body,sections


class LinkCheck(HTMLParser):
    def __init__(self):
        super().__init__()
        self.ids=set()
        self.jumps=set()

    def handle_starttag(self, tag, attrs):
        attr=dict(attrs)
        anchor=attr.get('id')
        if anchor:
            if anchor in self.ids:
                raise ValueError(f'Duplicate id {anchor}')
            self.ids.add(anchor)
        href=attr.get('href','')
        if href.startswith('#'):
            self.jumps.add(unquote(href[1:]))
        elif href and not urlsplit(href).scheme and not (ROOT/unquote(urlsplit(href).path)).exists():
            raise ValueError(f'Broken local source or data link {href}')
        if tag in ('img','script') and attr.get('src') and not attr['src'].startswith('data:'):
            raise ValueError(f'Unembedded resource {attr["src"]}')


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--output',type=Path,default=ROOT/'paper.html')
    a=p.parse_args()
    if a.output.resolve().parent!=ROOT:
        p.error('Write the edition at the repository root so source and data links resolve.')
    included={ROOT/path for path, label in SOURCES}
    articles=[]; nav_sections=[]; nav_appendices=[]
    for k,(name,label) in enumerate(SOURCES):
        path=ROOT/name
        body,sections=render(path,included)
        if k==0:
            title=readable(json.loads(pandoc(['-f','markdown','-t','json'],path.read_text().splitlines()[0]))['blocks'][0]['c'][2])
            nav_sections=['<li><a href="#'+escape(ref)+'">'+escape(txt)+'</a></li>' for ref,txt in sections]
        else:
            letter=appendix_letter(k)
            nav_appendices.append(f'<li><a href="#{docid(path)}"><span>{letter}</span>{escape(label)}</a></li>')
            body=f'<div class="appendix-label">Appendix {letter}</div>'+body
        source=f'<p class="source"><a href="{escape(name)}">Markdown source</a></p>'
        articles.append(f'<article class="{"main-paper" if not k else "appendix"}">{body}{source}</article>')
    print_contents=('<section class="print-contents" aria-label="Printed table of contents">'
                    '<h2>Contents</h2><div><h3>Manuscript</h3><ol class="sections">'
                    + ''.join(nav_sections) + '</ol><h3>Appendices</h3><ol class="appendices">'
                    + ''.join(nav_appendices) + '</ol></div></section>')
    articles[0]=articles[0].replace('<h2 ',print_contents+'<h2 ',1)
    style=(ROOT/'paper/edition.css').read_text()
    parts={'TITLE':escape(title),'STYLE':style,'SECTIONS':''.join(nav_sections),
           'APPENDICES':''.join(nav_appendices),'TEXT':'\n'.join(articles)}
    template=(ROOT/'paper/edition.html').read_text()
    document=re.sub(r'@@([A-Z]+)@@',lambda m:parts[m[1]],template)
    audit=LinkCheck()
    audit.feed(document)
    if audit.jumps-audit.ids:
        raise ValueError(f'Broken internal anchors: {sorted(audit.jumps-audit.ids)}')
    with tempfile.NamedTemporaryFile(dir=ROOT,suffix='.html',mode='w',delete=False) as out:
        out.write(document)
    os.chmod(out.name,0o644)
    os.replace(out.name,a.output)
    nmath=document.count('<math ')
    nfig=document.count('src="data:image/')
    print(f'{a.output.name}: {len(SOURCES)} documents, {len(nav_sections)} manuscript sections, '
          f'{nmath} MathML expressions, {nfig} embedded figures')


if __name__=='__main__':
    main()
