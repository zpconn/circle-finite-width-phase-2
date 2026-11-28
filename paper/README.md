# Building the printable edition

From the repository root run the following command with Python 3 and Pandoc
available on the path. The build was checked with Python 3.12 and Pandoc 3.10.2.

```sh
python3 paper/build.py
```

Open the generated [paper.html](../paper.html) directly in a modern browser.
The document contains the manuscript, mathematical appendices, coefficient
checks, native MathML equations and figures. Links between included chapters
resolve within the edition. Relative source and raw-data links resolve when
the file is opened at the repository root. Images, mathematical rendering,
navigation and typography require no network requests.

The **Print edition** button opens the browser print dialog. Its A4 stylesheet
supplies a two-column contents list, page numbers, table heading repetition,
fitted display equations and new appendix pages. Choose **Save as PDF** to
export a copy. The HTML retains native math semantics and a TeX annotation
for each mathematical expression.

The chapter list is in `build.py`, the document layout in `edition.html`,
and the screen and print rules in `edition.css`. The builder fails on Pandoc
conversion warnings, broken local paths and internal links, and duplicate
document IDs. Rebuilding identical sources with the same Pandoc version
produces identical output.

## Portable PDF

The [released PDF](../paper.pdf) contains tagged text and mathematics, an
outline, internal appendix destinations, and A4 pagination. Source and data
annotations use repository-relative URIs. Keep the PDF at the repository
root to open these links in a reader that permits local file links.
Public literature links retain their HTTPS destinations.

The optional release command rebuilds the HTML, prints it locally with
Chromium, and rewrites the generated file-URI annotations. It requires
Pandoc, Chromium or `chrome-headless-shell`, and Python with `pypdf` 6.
The release used pypdf 6.7.5. The command detects common Chromium executable
names or accepts a path via `--chromium`. For a host that requires
Chromium’s no-sandbox mode, pass `--no-sandbox` explicitly.

```sh
python3 paper/build_pdf.py
```

The PDF build checks every page’s paper size, preserves the named
destinations and print outline, checks the accessibility structure,
and verifies that each relative source/data target exists. The build
prints current page and link counts. Font and pagination details can
vary across browser versions and installed fonts.
