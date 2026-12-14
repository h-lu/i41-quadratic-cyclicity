"""Audit the PDF produced directly by pdfLaTeX. No network requests."""
from pathlib import Path
import re

from pypdf import PdfReader


root = Path(__file__).resolve().parents[1]
build = root / "build"


def require(test, message):
    if not test:
        raise ValueError(message)


def bookmarks(reader, entries):
    for item in entries:
        if isinstance(item, list):
            yield from bookmarks(reader, item)
        else:
            page = reader.get_destination_page_number(item)
            require(page is not None and 0 <= page < len(reader.pages),
                    f"bookmark {item.title!r} has no page")
            yield item.title, page


def main():
    pdf = PdfReader(build / "main.pdf", strict=True)
    total = len(pdf.pages)
    require(pdf.metadata.author == "Haibo Lu" and "I₄¹" in pdf.metadata.title,
            "author or title metadata")
    require(pdf.page_labels == [str(i+1) for i in range(total)], "page labels")
    dest = {name: pdf.get_destination_page_number(item)
            for name, item in pdf.named_destinations.items()}
    for name, page in dest.items():
        require(page is not None and 0 <= page < total, f"destination {name}")
    outline = list(bookmarks(pdf, pdf.outline))
    require([p for _, p in outline] == sorted(p for _, p in outline), "bookmark order")
    require([t for t, _ in outline[-3:]] == ["Reproducibility", "Declarations", "References"],
            "missing end matter in bookmarks")

    # The hyperref aux records contain a printed page and a named PDF anchor.
    aux = (build / "main.aux").read_text(encoding="utf-8")
    labels = re.findall(r"^\\newlabel\{([^}]+)\}\{\{[^}]*\}\{(\d+)\}\{.*\}\{([^}]+)\}\{\}\}$",
                        aux, flags=re.MULTILINE)
    require(len(labels) == aux.count(r"\newlabel{") == len(set(a for a, _, _ in labels)),
            "unparsed or duplicate label")
    for key, page, anchor in labels:
        require(dest.get(anchor) == int(page)-1, f"page mismatch for {key}")
    sources = "\n".join((root / name).read_text(encoding="utf-8")
                        for name in ("main.tex", "references.bib"))
    expected = set(re.findall(r"\\href\{([^}]+)\}", sources))
    citations = {"cite."+key for key in re.findall(r"\\bibcite\{([^}]+)\}", aux)}
    internal, external = [], []
    for i, page in enumerate(pdf.pages):
        for box in (page.mediabox, page.cropbox):
            require(abs(float(box.width)-595.276) < 0.1 and
                    abs(float(box.height)-841.890) < 0.1 and page.rotation == 0,
                    f"page {i+1} is not portrait A4")
        require(dest.get(f"page.{i+1}") == i, f"page anchor {i+1}")
        require(page.get_contents().get_data().strip(), f"empty page {i+1}")
        for ref in page.get("/Annots", []):
            annot = ref.get_object()
            require(annot["/Subtype"] == "/Link", "unexpected annotation")
            action = annot["/A"]
            if action["/S"] == "/URI":
                external.append(str(action["/URI"]))
            else:
                require(action["/S"] == "/GoTo" and action["/D"] in dest,
                        f"unresolved link on page {i+1}")
                internal.append((i, str(action["/D"])))
    require(expected == set(external), f"URI mismatch: {expected ^ set(external)}")
    require(citations == {k for _, k in internal if k.startswith("cite.")},
            "uncited or missing bibliography entry")
    start = dest["appendix.C"]
    require(any(i < start and k == "theorem.C.1" for i, k in internal),
            "missing forward reference to Theorem C.1")
    for anchor in ("theorem.2.4", "theorem.3.1"):
        require(any(i >= start and k == anchor for i, k in internal),
                f"missing link from Appendix C to {anchor}")
    print(f"PASS {total} A4 pages, {len(outline)} bookmarks, {len(labels)} labels, "
          f"{len(citations)} citations, {len(internal)} internal links, "
          f"{len(external)} external links (URI strings only)")


if __name__ == "__main__":
    main()
