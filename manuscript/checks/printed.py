"""Optional independent PDF checks via Poppler. No files are changed."""
from pathlib import Path
import re
import subprocess
import sys
from xml.etree import ElementTree

from pypdf import PdfReader


root = Path(__file__).resolve().parents[1]


def require(test, reason):
    if not test:
        raise ValueError(reason)


def poppler(*args):
    run = subprocess.run(args, capture_output=True, check=True)
    require(not run.stderr.strip(), run.stderr.decode("utf-8", errors="replace"))
    return run.stdout


def main(pdf):
    reader = PdfReader(pdf, strict=True)
    fonts = poppler("pdffonts", pdf).splitlines()[2:]
    require(fonts and all(row.split()[-5:-2] == [b"yes"]*3 for row in fonts),
            "expected embedded, subset fonts with Unicode maps")
    require(not poppler("pdfimages", "-list", pdf).splitlines()[2:], "unexpected bitmap")
    print(f"PASS {len(fonts)} embedded subset font entries with Unicode maps, no bitmaps")

    # Check glyphs for which some default encoding tables omit Unicode.
    text = poppler("pdftotext", "-enc", "UTF-8", "-layout", pdf, "-").decode("utf-8")
    require(not re.search(r"[\x00-\x08\x0b\x0e-\x1f\ufffd]", text), "invalid text character")
    tex = "\n".join(p.read_text(encoding="utf-8") for p in root.glob("*.tex"))
    for command, symbol in ((r"\\int(?![a-zA-Z])", "∫"), (r"\\sqrt(?![a-zA-Z])", "√")):
        require(len(re.findall(command, tex)) == text.count(symbol) > 0,
                f"wrong extraction count for {symbol}")
    print(f"PASS text extraction: {text.count('∫')} integral signs, "
          f"{text.count('√')} radicals, no unexpected control characters")

    # XML parsing is also sensitive to unmapped large delimiters.
    bbox = ElementTree.fromstring(poppler("pdftotext", "-bbox-layout", pdf, "-"))
    pages = bbox.findall(".//{*}page")
    require(len(pages) == len(reader.pages), "page count mismatch")
    count = 0
    for i, page in enumerate(pages, 1):
        words = page.findall(".//{*}word")
        require(words, f"no extractable text on page {i}")
        count += len(words)
        for word in words:
            xmin, ymin, xmax, ymax = (float(word.get(k)) for k in ("xMin", "yMin", "xMax", "yMax"))
            # A combining overlay such as U+0338 in a negated relation
            # has zero advance width. Its position still lies on the page.
            require(0 < xmin <= xmax < float(page.get("width")) and
                    0 < ymin < ymax < float(page.get("height")), f"text outside page {i}")
    print(f"PASS {count} text boxes within {len(pages)} pages (including folios)")


if __name__ == "__main__":
    main(Path(sys.argv[1]) if len(sys.argv) > 1 else root/"build/main.pdf")
