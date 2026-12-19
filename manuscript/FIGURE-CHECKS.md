# What the drawings show and how to check them

The manuscript has two schematics and one graph of an explicit function. All three are native TikZ graphics. The orbit assertions are proved analytically, with no integration of sample trajectories. Run the commands below in the directory containing `main.tex`.

```sh
make check
python3 -B figures/profile.py --check
python3 -B checks/drawings.py build/main.pdf
python3 -B checks/test_drawings.py
```

The complete `make -j1 verify` target includes these checks. To test the separately supplied PDF, pass its path to `checks/drawings.py`. The tests use the figure destinations in that PDF. They are specific to the native pdfLaTeX and PGF path layout used for this document. A different graphics backend or a reprocessed PDF may require a different decoder.

## Figure 1 on page 3

Panel (a) represents $F_*$ in the original coordinates. Positive time on the two branches runs from $q_*$ to $p_*$ and back to $q_*$. Panel (b) represents four cycles of a single field $F_n$ of Theorem C.1. The open marks are reference directions on the equator. The dots represent the finite equilibria. The two arrows below the disks denote limits as $n\to\infty$. The loops specify containment and separation without specifying orbit shapes, a parameter value or a metric scale for the hemisphere.

The nominal design uses TeX points. The outer ellipse in each panel has semiaxes 85 and 64. The marked curve has centre $(0,16)$ and radius 48. The three cycles in panel (b) have centre $(0,16)$ relative to that disk and radii 30, 36 and 42. The fourth has centre $(0,-43)$ and semiaxes 16 and 8.

### Check the printed paths

[The geometry script](checks/drawings.py) parses the numeric operands for pen widths, coordinate transformations and paths from the PDF content stream. It checks their order and values against the decoded operators. The contours share a translation. A PDF point (bp) is $1/72$ inch. The path operands are finite decimal numbers, treated as exact rationals. PGF draws circles and ellipses with cubic arcs, so checking the nominal radii alone would miss errors between the four vertices.

For a cubic arc $B$ with control points $P_0,\ldots,P_3$ and a test centre $c$, the degree-six Bernstein coefficients of $|B-c|^2$ are

$$
b_k=\sum_{i+j=k}\frac{\binom3i\binom3j}{\binom6k}
            (P_i-c)\cdot(P_j-c),\qquad 0\le k\le 6.
$$

The polynomial is between the smallest and largest coefficients. All weights are positive in the open parameter interval, so a nonconstant list gives strict inequalities there. Quadrant checks verify closure, monotonicity, nonzero endpoint tangents and the cyclic order of the four arcs. Each contour is simple and encloses its centre.

* The equator paths lie on or outside a circle of radius $R=63.76172$ bp about the corresponding disk centre. Only the two poles lie on that circle. The open marks are centred at these vertices. The marked curve lies inside that circle except at its top vertex, exactly $q_*$. The handles there are horizontal. Its left vertex is $p_*$. The two arrowheads have the required orientation relative to the curve centre.
* In panel (b) the three curves lie in the disjoint open annuli with radii $(29,31)$, $(35,37)$ and $(41,43)$ bp about their common centre. This centre is less than 16 bp above the origin. Hence the origin lies inside the innermost curve. The outermost is less than $16+43=59$ bp from the disk centre everywhere. The vertical intervals cut out by the three curves in the reference PDF are $(-13.94788,45.82874)$, $(-19.92554,51.80640)$ and $(-25.90320,57.78406)$ bp, in order of inclusion.
* The fourth lies within 55 bp of the disk centre. Its highest point is more than 8 bp below the lowest point of the outermost of the three. It encloses the other finite dot alone. The stroke widths are below 1.2 bp. The annular and vertical separations exceed the sums of the respective half widths.

The path test concerns the drawn centrelines. Labels, colours, contrast and the distinction between time arrows and limit arrows also require inspection of the rendered page. For the actual periodic orbits, uniqueness, the two axis crossings, Jordan separation and the two Hausdorff limits are proved in Appendix C, especially §C.6.

## Figure 2 on page 9

The left diagram uses the transformed vertices $p,q$ and curve $\Gamma$ of §2.1. The right diagram is a map composition for a field admitting both passages. Compare the direction $\Sigma_+\to\Sigma_-$ via $T$ with (2.4), then follow $e_\theta$, multiplication by $m_\theta$ and $f_\theta$ back to $\Sigma_+$ in (2.11)–(2.13). At the base field the finite saddle-node blocks passage. No numerical curve is encoded. This diagram is checked against the equations by reading both panels.

## Figure 3 on page 22

The graph is the limit $\Phi$ as $\varepsilon$ tends to zero. For a numerical example of $Q_\varepsilon$ at fixed $\varepsilon$ after the passage limit $\varrho\to0$, see [model_sample.py](checks/model_sample.py). The sample does not generate the points in the figure.

[The sampling script](figures/profile.py) uses $r=\sin^2 t$ at equal angle increments, with 240 chords in each panel. The plotted intervals start at $a=0.08$ and $a=0.965$, ending at $1$ by the continuous left limit $\Phi(1)=-0.01$. The frames extend to $1.02$ and $1.001$. The vertical ranges are $[-0.45,0.25]$ and $[-0.012,0.008]$. The script checks the doubled mesh at midpoints and uses floating-point bisection for the dots. The analytic sign and derivative proof is in Lemma 6.1. The equation for entry and exit only uses $0<r<1$.

### A uniform error bound for the whole graph

The PDF check uses a separate parametrization. With $k=(1-a)/a$ and $u$ decreasing from 1 to 0, write

$$
r=(1+ku^2)^{-1},\qquad
\Phi(r)=\sqrt{k/8}\,u+r^2-101/100 .
$$

This removes the singular derivative in $r$ at the right endpoint. Trigonometry only proposes rational knots. The code checks their strict order and exact endpoints. An integer square root encloses $\sqrt{k/8}$ in a rational interval of width $10^{-20}$. The actual frame corners give the axis scales. The script checks zero lines and tick positions to within 0.01 bp. It compares the actual polyline vertices with the analytic coordinates at the knots.

On each interval of length $\Delta u$, linear interpolation adds at most $\max|f''|(\Delta u)^2/8$ per coordinate. The derivative used for $j=1,2$ is

$$
(r^j)''=\frac{2jk((2j+1)ku^2-1)}{(1+ku^2)^{j+2}}.
$$

The maximum absolute numerator is bounded using the endpoints and the denominator is smallest at the smaller $u$. Add the larger of the two endpoint errors to each scaled remainder. Sum the squares of the two bounds and use $127/360$ mm per bp. The linear matching traverses each entire chord and each entire graph segment. Hence one Euclidean bound gives both Hausdorff inclusions in the plane of the PDF. With the supplied paths the bounds are below 0.001578 mm and 0.000794 mm respectively. The automated test uses the common threshold of 0.002 mm stated in the paper.

The dots are tested separately. On $(0,1)$, $\Phi$ has the sign of $1-r-8r(101/100-r^2)^2$. Rational bisection on the three sign intervals of Lemma 6.1 gives brackets of width below $10^{-14}$. Each plotted centre is within 0.0005 mm of its zero in the frame coordinates. The closest two dots in the left panel have an edge gap exceeding 1 bp. These bounds exclude stroke thickness, ink spread and rasterization. They concern $\Phi$ only. The transition to real cycles of a single field follows from (6.8)–(6.14) and Appendix B.

## Negative tests

[The six regression tests](checks/test_drawings.py) modify copies of page streams in memory. The supplied PDF stays unchanged. The expected failures cover a pairwise crossing introduced by shifting the middle loop, a displaced pole, a nonhorizontal tangent, a fourth loop shifted into the outer loop, a displaced plot vertex and a displaced zero marker. Each test requires failure for the intended reason.
