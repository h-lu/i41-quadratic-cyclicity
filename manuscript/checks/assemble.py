"""Assemble the two TeX outputs, then audit page contents and link targets."""
from pathlib import Path

from pypdf import PdfReader, PdfWriter
from pypdf.constants import PageLabelStyle
from pypdf.generic import Fit, TextStringObject

build = Path(__file__).resolve().parents[1] / "build"
output = build / "I41-complete.pdf"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def page_links(reader, page, offset=0):
    """Return a list of local destinations (page and coordinates) and URIs."""
    links = []
    for ref in page.get("/Annots", []):
        annot = ref.get_object()
        require(annot["/Subtype"] == "/Link", "unexpected annotation")
        action = annot["/A"]
        if action["/S"] == "/URI":
            links.append(("URI", str(action["/URI"])))
            continue
        require(action["/S"] == "/GoTo", "unexpected link type")
        target = action["/D"]
        if isinstance(target, str):
            target = reader.named_destinations[target].dest_array
        number = reader.get_page_number(target[0].get_object())
        require(number is not None and number >= 0, "unresolved internal link")
        links.append(("GoTo", number+offset, tuple(map(str, target[1:]))))
    return sorted(links)


def add_part(writer, reader, title):
    offset = len(writer.pages)
    for page in reader.pages:
        writer.add_page(page)
    for name, dest in reader.named_destinations.items():
        target = dest.dest_array
        number = reader.get_destination_page_number(dest)
        target[0] = writer.pages[offset+number].indirect_reference
        writer.add_named_destination_array(TextStringObject(name), target)

    def add_outline(entries, parent):
        previous = None
        for entry in entries:
            if isinstance(entry, list):
                add_outline(entry, previous)
            else:
                page = offset+reader.get_destination_page_number(entry)
                previous = writer.add_outline_item(
                    entry.title, page, parent=parent,
                    fit=Fit(entry.typ, entry.dest_array[2:]))

    add_outline(reader.outline, writer.add_outline_item(title, offset))


def main():
    parts = [PdfReader(build / name) for name in ("main.pdf", "four-cycles.pdf")]
    article, supplement = parts
    require(not (article.named_destinations.keys() & supplement.named_destinations.keys()),
            "overlapping TeX destinations")
    writer = PdfWriter()
    add_part(writer, article, "Article — Local cyclicity of I₄¹")
    add_part(writer, supplement, "Supplement — Four limit cycles")
    split = len(article.pages)
    total = split+len(supplement.pages)
    writer.set_page_label(0, split-1, style=PageLabelStyle.DECIMAL, start=1)
    writer.set_page_label(split, total-1, style=PageLabelStyle.DECIMAL, prefix="S", start=1)
    writer.add_metadata({
        "/Title": "The local cyclicity of the quadratic graphic I₄¹ is three (with supplement)",
        "/Author": "Haibo Lu",
    })
    writer.write(output)
    result = PdfReader(output, strict=True)
    require(len(result.pages) == total, "page count")
    require(result.page_labels[split] == "S1", "supplement label")
    count = 0
    for part, offset in zip(parts, (0, split)):
        for i, page in enumerate(part.pages):
            joined = result.pages[offset+i]
            require(joined.get_contents().get_data() == page.get_contents().get_data(),
                    f"content changed on page {offset+i+1}")
            expected = page_links(part, page, offset)
            require(page_links(result, joined) == expected, f"links on page {offset+i+1}")
            count += len(expected)
    print(f"PASS {split} + {total-split} = {total} pages, {count} link targets")
    print("Combined PDF", output.name)


if __name__ == "__main__":
    main()

