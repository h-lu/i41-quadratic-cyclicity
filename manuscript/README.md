# Local cyclicity three for a quadratic realization of I₄¹ on an invariant parabola

Haibo Lu · Shanghai Institute of Technology · 15 December 2026

This source archive builds one A4 article. The sole entry point is [main.tex](main.tex). It includes the four-cycle construction as Appendix C. All plots, data, references and checks are included. With the dependencies installed, the build works offline without a Git checkout or shell escape.

## Rebuild and verify

Extract `I41-candidate-source.zip` into an empty directory and enter `manuscript/`. Run all commands in this README there. To build just the paper, run `make pdf`. The PDF is `build/main.pdf`.

For the complete checks use GNU Make, grep, diff, sha256sum, latexmk, pdfLaTeX, BibTeX and Python 3 with the versions of SymPy and pypdf in [requirements.txt](requirements.txt). If needed, prepare a Python environment with `python3 -m venv .venv`, `. .venv/bin/activate` and `python3 -m pip install -r requirements.txt` before going offline. TeX requires Latin Modern, the AMS packages, mathtools, geometry, microtype, TikZ/PGF, hyperref, bookmark and booktabs.

```sh
sha256sum -c SHA256SUMS
make -j1 verify
sha256sum build/main.pdf
```

The first command checks all supplied files except the manifest itself. The reference build has 37 pages, numbered 1–37. Its SHA-256 digest is

```
a7795ccc85d9a99c990d5b10a32cee6f0a6dfd60b23bd23fe3522244fa216324
```

The reference environment uses TeX Live 2025 on Debian, pdfTeX 1.40.28, BibTeX 0.99d, latexmk 4.87, PGF 3.1.11a, GNU Make 4.4.1, Python 3.14.4, pypdf 6.18.0, SymPy 1.14.0 and mpmath 1.3.0. The clock settings below fix PDF timestamps. Different TeX or font versions can change page breaks, the number of link annotations and the binary digest.

- `make check` builds the PDF, checks the final TeX and BibTeX logs and runs [the document checks](checks/document.py). These check A4 dimensions, page anchors, bookmarks, label destinations, references between the article and Appendix C, and the URI strings against the sources. They do not visit external sites.
- `make -j1 verify` also runs both algebra scripts and the plot checks. It compares their combined output in `build/check-output.txt` with [expected-check-output.txt](expected-check-output.txt).
- `make clean` removes generated files, including the bibliography and the check output. For an independent build, use a fresh extraction.

To compile manually in a fresh copy, use

```sh
export TZ=UTC SOURCE_DATE_EPOCH=1797292800 FORCE_SOURCE_DATE=1
mkdir -p build
pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode -output-directory=build main.tex
bibtex build/main
pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode -output-directory=build main.tex
pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode -output-directory=build main.tex
```

## The local count and the figures

[Theorem 1.1](introduction.tex) concerns the marked graphic at the field in (1.1) under arbitrary quadratic perturbations. Read `circuit.tex`, `slopes.tex`, `variation.tex` and `observations.tex` for the upper bound. Appendix A (`finite.tex`) proves the finite passage lemma. Section 6 (`sharpness.tex`) and Appendix B (`passage.tex`) give the independent construction of three simultaneous hyperbolic cycles.

```sh
python3 -B checks/identities.py
python3 -B figures/profile.py --check
```

The first script performs 97 exact checks.

| Functions | Calculations |
| --- | --- |
| `geometry`, `finite_equilibria` | Field, parabola, affine and time changes, determinant, chart, finite origin and the quadratic equilibrium equation and its double root in Section 2.1 |
| `scalar_graphs`, `common_phase`, `variations` | Height and slope identities, the affine parameter including the zero linear coefficient, scaled variables and derivatives at the moving section |
| `terminal`, `bounds` | Terminal derivatives, composition, signs and rational margins in the damping and curvature estimates |
| `model`, `realization`, `finite_gain` | Residues, action scale, test signs, critical points, the two clocks, outer graphs, transverse equation and gain |

Figure 1 is a schematic. Figure 2 plots (6.3) using equally spaced angles with `r = sin(angle)^2`. The two panels start at 0.08 and 0.965 and include the limit at 1. The second script checks chord errors on a doubled mesh, the bisection residuals for the dots and agreement with `figures/profile-data.tex`. Use `make figures` to regenerate those data. The proof of simplicity in Lemma 6.1 is analytic.

## The explicit four-cycle sequence

[Theorem C.1](four-cycles.tex) uses a different sequence. Equations (C.1)–(C.3) fix one field for every positive integer n. Sections C.2–C.5 prove existence and isolation. Section C.6 identifies the equilibria and the two Hausdorff limits. Only the final paragraph uses Proposition 3.1 for eventual hyperbolicity of the three cycles approaching the marked graphic.

```sh
python3 -B checks/four_cycles.py
python3 -B checks/four_cycles.py --field 1
```

The optional second command also prints all twelve coefficients in (C.3) for n = 1, in the original time and in exact arithmetic over the rationals extended by √3. Small indices are easiest to inspect. Floating-point rounding can erase the perturbation.

For fixed n the code omits subscripts n on coefficients, h and ρ. It uses ordinary letters for the sans-serif quantities, `B` for the image of the equilibrium O₋ under the inverse coordinate change and later for the chart factor Z with subscript σ, and `D` in the sign output for the displacement Δₙ. The four sign tests occur after (C.21).

The script pulls back (C.2), checks the two signed charts and energies, the section conversion (C.13), the cancellation (C.14), the transport equation (C.18) and the primitive of the gain. The rational bounds use ε ≤ 1/4096, ρₙ = ε³² and n√ε ≤ 1/64. Bounds on log 2 and π use the series for atanh(1/3) and atan(1/2) + atan(1/3). The four lower bounds for the signed displacement divided by ε² exceed 1/64, with signs +, −, +, −.

These scripts check explicit expressions. They do not parse the mathematics from TeX, certify solution domains, integrate sample orbits or establish the analytic arguments for existence, isolation, convergence and the uniform local count.
