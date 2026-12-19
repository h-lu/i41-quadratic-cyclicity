"""Geometric checks on the final pdfLaTeX paths, in PDF points (1/72 inch).

For Figure 1 check the actual four-cubic PGF contours. For Figure 3 bound
the distance between each polyline and the graph of (6.3) over its entire
plotted domain. Both tests concern vector centrelines, not the rasterizer,
text, line thickness, or trajectories of a vector field.
"""
from dataclasses import dataclass
from fractions import Fraction as F
from math import asin, comb, isqrt, pi, sqrt, tan
from pathlib import Path
import re
import sys

from pypdf import PdfReader


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


@dataclass
class Oval:
    center: tuple
    arcs: list
    paint: bytes
    width: F

    @property
    def vertices(self):
        return [arc[0] for arc in self.arcs]  # right, top, left, bottom

    def check_quadrants(self):
        """Each arc is regular, monotone in both coordinates and in one quadrant."""
        x, y = self.center
        for j, arc in enumerate(self.arcs):
            pts = [(u-x, v-y) for u, v in arc]
            for _ in range(j):
                pts = [(v, -u) for u, v in pts]
            a, b, c, d = pts
            require(a[1] == d[0] == 0 and a[0] == b[0] > c[0] > 0
                    and 0 < b[1] < c[1] == d[1], "nonmonotone quadrant or wrong tangent")
            require(arc[-1] == self.vertices[(j+1) % 4], "open contour")


def paths(pdf, number):
    """Read just the native PGF paths used here. Fail if their format changes.

    Check that all paths under test share a single translation without any
    scaling. PGF emits numeric operators with short decimal operands. Parse
    the operands from the PDF bytes as rationals and cross-check their order
    against the decoded PDF operators.
    """
    dest = pdf.named_destinations[f"figure.{number}"]
    page = pdf.pages[pdf.get_destination_page_number(dest)]
    require(page.rotation == 0 and page.user_unit == 1, "unexpected PDF units")
    stream = page.get_contents()
    raw = stream.get_data()
    ops = stream.operations
    codes = [op for _, op in ops]
    # Match inline operators too, including arrowheads and typeset rules.
    raw_ops = re.findall(rb"(?<!\S)((?:[-+.0-9]+\s+)+)(cm|m|l|c|w)(?!\S)", raw)
    indices = [i for i, op in enumerate(codes) if op in {b"cm", b"m", b"l", b"c", b"w"}]
    require(len(raw_ops) == len(indices), "unrecognized decimal operator")
    decimal = {}
    for i, (raw_args, raw_op) in zip(indices, raw_ops):
        args, op = ops[i]
        exact = tuple(F(x.decode("ascii")) for x in raw_args.split())
        require(raw_op == op and exact == tuple(F(str(float(x))) for x in args),
                "operator or operands differ from PDF decimals")
        decimal[i] = exact
    require(not {b"v", b"y", b"W", b"W*", b"Do"}.intersection(codes),
            "unexpected path, clip or external graphic")

    contours, frames, polylines, arrows, segments = [], [], [], [], []
    origin, pen, stack, shifts = (0, 0), F(1), [], set()
    for i, (args, op) in enumerate(ops):
        if op == b"q":
            stack.append((origin, pen))
        elif op == b"Q":
            origin, pen = stack.pop()
        elif op == b"w":
            pen = decimal[i][0]
        elif op == b"cm":
            a, b, c, d, x, y = decimal[i]
            if origin is None or (a, b, c, d) != (1, 0, 0, 1):
                require(number == 1 and (c, d) == (-b, a) and
                        codes[i+4:i+10] == [b"m", b"l", b"l", b"l", b"h", b"B"],
                        "unexpected arrow transformation")
                shifts.add(origin)
                tip, wing, tail, other = (decimal[j] for j in range(i+4, i+8))
                require(tip[0] > tail[0] > wing[0] == other[0] and
                        tip[1] == tail[1] == 0 and wing[1] > 0 > other[1], "arrowhead")
                arrows.append(((x+a*tip[0], y+b*tip[0]), (a, b)))
                origin = None
            else:
                origin = (origin[0]+x, origin[1]+y)
        elif op == b"m":
            if codes[i:i+8] == [b"m", b"m", b"c", b"c", b"c", b"c", b"h", b"m"]:
                shifts.add(origin)
                center, start = decimal[i], decimal[i+1]
                require(center == decimal[i+7], "misplaced contour center")
                arcs = []
                for k in range(i+2, i+6):
                    x1, y1, x2, y2, x3, y3 = decimal[k]
                    arcs.append((start, (x1, y1), (x2, y2), (x3, y3)))
                    start = (x3, y3)
                oval = Oval(center, arcs, codes[i+8], pen)
                oval.check_quadrants()
                contours.append(oval)
            elif codes[i:i+8] == [b"m", b"m", b"l", b"l", b"l", b"h", b"m", b"S"]:
                shifts.add(origin)
                ll, ul, ur, lr = (decimal[j] for j in range(i+1, i+5))
                require(ul == (ll[0], ur[1]) and lr == (ur[0], ll[1]), "plot frame")
                frames.append((ll, ur))
            elif codes[i+1:i+3] == [b"l", b"S"]:
                segments.append((origin, decimal[i], decimal[i+1]))
            elif codes[i+1:i+4] == [b"l"]*3:
                end = i+1
                while codes[end] == b"l":
                    end += 1
                if end-i > 10:
                    require(codes[end] == b"S", "plot is not stroked")
                    shifts.add(origin)
                    polylines.append([decimal[j] for j in range(i, end)])
    require(len(shifts) == 1 and None not in shifts, "inconsistent page transformations")
    require(not stack and codes.count(b"c") == 4*len(contours), "unmatched contours")
    # Ignore typeset rules in the surrounding text, drawn in other coordinates.
    segments = [(p, q) for shift, p, q in segments if shift in shifts]
    return contours, frames, polylines, arrows, segments


def squared_radius(arc, center):
    """Bernstein coefficients of |B(t)-center|^2 for a cubic Bezier B."""
    x, y = center
    result = [F(0)]*7
    for i, (xi, yi) in enumerate(arc):
        for j, (xj, yj) in enumerate(arc):
            dot = (xi-x)*(xj-x)+(yi-y)*(yj-y)
            result[i+j] += dot*comb(3, i)*comb(3, j)/comb(6, i+j)
    return result


def overview(pdf):
    contours, frames, lines, arrows, segments = paths(pdf, 1)
    require(len(contours) == 15 and not frames and not lines and not segments,
            "expected two Figure 1 panels")
    left, right, base, inner, middle, outer, fourth = [p for p in contours if p.paint == b"S"]
    dots = [p.center for p in contours if p.paint == b"f"]
    poles = [p.center for p in contours if p.paint == b"B"]
    require(dots == [left.center, right.center, base.vertices[2], fourth.center],
            "finite equilibria or p_* misplaced")
    require(poles == [p.vertices[j] for p in (left, right) for j in (1, 3)],
            "equatorial marks misplaced")
    require(left.vertices[0][0] < right.vertices[2][0], "panels meet")
    require(all(F(0) < p.width < F(6, 5) for p in contours), "line width")
    require(left.center == (0, 0) and right.center[1] == 0, "equator centers")
    radius = poles[0][1]
    for disk in (left, right):
        high, low = disk.vertices[1], disk.vertices[3]
        require(high[1] == -low[1] == radius > 63, "antipodal marks")
        for arc in disk.arcs:
            b = squared_radius(arc, disk.center)
            require(min(b) >= radius**2 and max(b) > radius**2, "equator bound")

    # The base curve lies inside the auxiliary circle, except at its top.
    # The equator lies outside it. Interior Bernstein weights are positive.
    require(base.vertices[1] == poles[0] and base.vertices[3][1] > -radius, "base contact")
    for arc in base.arcs:
        b = squared_radius(arc, left.center)
        require(max(b) <= radius**2 and min(b) < radius**2, "base curve leaves disk")
    require(base.vertices[3][1] < 0 < base.vertices[1][1], "base misses origin")
    require(len(arrows) == 2, "expected one arrow on each branch")
    for ((x, y), (a, b)), side in zip(arrows, (-1, 1)):
        u, v = x-base.center[0], y-base.center[1]
        require(side*u > 0 and side*v < 0 and 47**2 < u*u+v*v < 49**2 and
                u*b-v*a > 45, "arrow position or orientation")

    # The three curves occupy disjoint annuli. The common center is
    # inside each by quadrant monotonicity. Compare against the same
    # auxiliary circle to bound clearance at the equator.
    common = inner.center
    require(common == middle.center == outer.center and common[0] == right.center[0],
            "nested centers")
    require(0 < common[1] < 16, "origin outside inner loop")
    for oval, r in zip((inner, middle, outer), (30, 36, 42)):
        for arc in oval.arcs:
            b = squared_radius(arc, common)
            require((r-1)**2 < min(b) and max(b) < (r+1)**2, "annulus check")
    require(outer.vertices[3][1] - fourth.vertices[1][1] > 8, "fourth cycle not separate")
    for arc in fourth.arcs:
        require(max(squared_radius(arc, right.center)) < 55**2, "fourth cycle leaves disk")
    print("PASS PDF Fig. 1: both pole pairs, unique tangency, finite marks, "
          "three disjoint nested loops, fourth separate and all four interior")


def root_intervals():
    """Isolate one root in each sign gap from Lemma 6.1 by rational bisection."""
    def sign(r):
        return 1-r-8*r*(F(101, 100)-r*r)**2

    tests = [F(1, 20), F(1, 2), F(49, 50), F(999, 1000)]
    for lo, hi in zip(tests, tests[1:]):
        require(sign(lo)*sign(hi) < 0, "bad sign bracket")
        for _ in range(48):
            mid = (lo+hi)/2
            if sign(lo)*sign(mid) > 0:
                lo = mid
            else:
                hi = mid
        require(sign(lo)*sign(hi) <= 0 and hi-lo < F(1, 10**14), "root enclosure")
        yield lo, hi


def knots(a, k, n):
    """Propose a matching of printed vertices to the analytic curve.

    Trigonometry only suggests rational knots. All that matters for the
    proof is their checked order, endpoints and rational error bounds.
    """
    angle0 = asin(sqrt(a))
    scale = 10**12
    result = [F(1)]
    for i in range(1, n):
        angle = angle0+(pi/2-angle0)*i/n
        result.append(F(round(scale/(tan(angle)*sqrt(k))), scale))
    result.append(F(0))
    require(all(u > v for u, v in zip(result, result[1:])), "unordered parameters")
    return result


def model_panel(frame, line, dots, limits):
    """Bound Euclidean distances in PDF points by matched parametrizations.

    k=(1-a)/a, u decreases from 1 to 0, r=1/(1+k*u^2).
    Phi(r)=sqrt(k/8)*u + r^2 - 101/100 is regular even at u=0.
    """
    (left, bottom), (right, top) = frame
    a, b, low, high = map(F, limits)
    sx, sy = (right-left)/(b-a), (top-bottom)/(high-low)
    require(sx > 0 and sy > 0 and len(line) == 241, "frame or mesh")
    require(all(x[0] < y[0] for x, y in zip(line, line[1:])), "reversal in profile")
    k = (1-a)/a
    u = knots(a, k, len(line)-1)
    scale = 10**20
    h = F(isqrt(k.numerator*scale**2//(8*k.denominator)), scale)
    h_upper = h+F(1, scale)
    require(h*h <= k/8 < h_upper*h_upper, "radical bound")
    y_zero = bottom-sy*low

    # Bound both coordinate errors at every vertex of the PDF.
    errors = []
    for (x, y), t in zip(line, u):
        r = 1/(1+k*t*t)
        x_err = abs(x-left-sx*(r-a))
        y_err = max(abs(y-y_zero-sy*(g*t+r*r-F(101, 100))) for g in (h, h_upper))
        errors.append((x_err, y_err))

    # For r^j the second derivative is
    # 2*j*k*((2*j+1)*k*u^2-1)/(1+k*u^2)^(j+2).
    # On each chord add max|second derivative| * length^2 / 8.
    worst = F(0)
    for i, (v, w) in enumerate(zip(u, u[1:])):
        error_sq = F(0)
        for j, units in ((1, sx), (2, sy)):
            term = max(abs((2*j+1)*k*t*t-1) for t in (w, v))
            curvature = units*2*j*k*term/(1+k*w*w)**(j+2)
            endpoint = max(errors[i][j-1], errors[i+1][j-1])
            error_sq += (endpoint+curvature*(v-w)**2/8)**2
        worst = max(worst, error_sq)

    # PDF points to mm. Neither plotted dots nor curve thickness enter
    # the bound for the polyline. Test the dot centers independently.
    mm = F(127, 360)
    require(worst*mm**2 < F(1, 500)**2, "polyline exceeds 0.002 mm")
    brackets = [(lo, hi) for lo, hi in root_intervals() if lo > a]
    require(len(dots) == len(brackets), "wrong dot count")
    for dot, bracket in zip(dots, brackets):
        x, y = dot.center
        dx = max(abs(x-left-sx*(r-a)) for r in bracket)
        require((dx*dx+(y-y_zero)**2)*mm**2 < F(1, 2000)**2, "root marker exceeds 0.0005 mm")
    for first, second in zip(dots, dots[1:]):
        require(second.vertices[2][0] - first.vertices[0][0] > 1, "root dots too close")
    return worst*mm**2


def axes(frame, segments, limits, xticks, yticks):
    """Check the zero lines and tick positions against the axis scales."""
    (left, bottom), (right, top) = frame
    a, b, low, high = map(F, limits)
    sx, sy = (right-left)/(b-a), (top-bottom)/(high-low)
    tol = F(1, 100)  # PDF points
    (x0, y0), (x1, y1) = segments[0]
    require(x0 == left and x1 == right and y0 == y1 and
            abs(y0-bottom+sy*low) < tol, "wrong zero line")
    require(len(segments) == 1+len(xticks)+len(yticks), "tick count")
    for ((x, y), (u, v)), tick in zip(segments[1:], xticks):
        require(y == bottom and x == u and v < y and
                abs(x-left-sx*(F(tick)-a)) < tol, "horizontal scale")
    for ((x, y), (u, v)), tick in zip(segments[1+len(xticks):], yticks):
        require(x == left and y == v and u < x and
                abs(y-bottom-sy*(F(tick)-low)) < tol, "vertical scale")


def profile(pdf):
    dots, frames, curves, arrows, segments = paths(pdf, 3)
    require(len(frames) == len(curves) == 2 and len(dots) == 5 and not arrows,
            "Figure 3 format")
    require(all(dot.paint == b"f" for dot in dots), "unfilled root marker")
    left = (".08", "1.02", "-.45", ".25")
    right = (".965", "1.001", "-.012", ".008")
    axes(frames[0], segments[:11], left, (".1", ".3", ".5", ".7", ".9", "1"),
         ("-.4", "-.2", "0", ".2"))
    axes(frames[1], segments[11:], right, (".97", ".98", ".99", "1"),
         ("-.01", "-.005", "0", ".005"))
    full = model_panel(frames[0], curves[0], dots[:3], left)
    detail = model_panel(frames[1], curves[1], dots[3:], right)
    print("PASS PDF Fig. 3: 480 chords within 0.002 mm of the limiting graph, "
          "5 dot centers within 0.0005 mm of its zeros")
    return full, detail


if __name__ == "__main__":
    path = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parents[1]/"build/main.pdf"
    document = PdfReader(path, strict=True)
    overview(document)
    profile(document)
