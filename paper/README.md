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
