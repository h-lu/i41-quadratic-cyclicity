"""Negative tests on in-memory copies of the compiled PDF. No file is changed."""
from decimal import Decimal
from pathlib import Path

from pypdf import PdfReader
from pypdf.generic import FloatObject, NameObject

from drawings import overview, profile, require


PDF = Path(__file__).resolve().parents[1]/"build/main.pdf"


def shift(args, index, amount):
    args[index] = FloatObject(Decimal(str(args[index]))+Decimal(str(amount)))


def change_oval(ops, index, dy=0, bend=False):
    # PGF writes the centre, a move to the right endpoint, four cubics,
    # a close and the centre again. The second handle ends at the top.
    codes = [op for args, op in ops]
    starts = [i for i in range(len(codes)) if codes[i:i+8] ==
              [b"m", b"m", b"c", b"c", b"c", b"c", b"h", b"m"]]
    start = starts[index]
    if bend:
        shift(ops[start+2][0], 3, -1)
    else:
        for args, _ in ops[start:start+8]:
            for j in range(1, len(args), 2):
                shift(args, j, dy)


def change_vertex(ops):
    codes = [op for args, op in ops]
    start = next(i for i in range(len(ops)) if codes[i:i+12] == [b"m"]+[b"l"]*11)
    shift(ops[start+121][0], 1, ".02")  # About 0.007 mm.


def reject(figure, what, mutate, expected):
    pdf = PdfReader(PDF, strict=True)
    dest = pdf.named_destinations[f"figure.{figure}"]
    page = pdf.pages[pdf.get_destination_page_number(dest)]
    stream = page.get_contents()
    # Reassign operations so that the content stream serializes the changes.
    ops = stream.operations
    mutate(ops)
    stream.operations = ops
    page[NameObject("/Contents")] = stream
    try:
        (overview if figure == 1 else profile)(pdf)
    except ValueError as error:
        require(expected in str(error), f"{what}: unexpected error {error}")
        print(f"PASS rejected {what}")
    else:
        raise ValueError(f"missed {what}")


def move_fourth(ops):
    for i in (9, 10):  # Move the orbit and its enclosed point together.
        change_oval(ops, i, dy=10)


def main():
    # A pair of radii differs by less than 6 PDF points. A shift of 7
    # creates two crossings while the loops still enclose the origin.
    reject(1, "crossing cycles", lambda ops: change_oval(ops, 7, dy=7), "nested centers")
    reject(1, "displaced pole", lambda ops: change_oval(ops, 11, dy=-2), "equatorial marks")
    reject(1, "corner at contact", lambda ops: change_oval(ops, 4, bend=True), "wrong tangent")
    reject(1, "overlapping fourth cycle", move_fourth, "fourth cycle not separate")
    reject(3, "shifted plot vertex", change_vertex, "polyline exceeds")
    reject(3, "misplaced root", lambda ops: change_oval(ops, 1, dy=".02"), "root marker")


if __name__ == "__main__":
    main()
