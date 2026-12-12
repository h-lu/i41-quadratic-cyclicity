# The local cyclicity of the quadratic graphic I₄¹ is three

Extract `I41-source.zip` into an empty directory. Run the commands below from `manuscript/`, which contains this README and the Makefile. The article and supplement have separate TeX entry points. The default build joins both parts into one PDF, preserving each numbering scheme. No Git checkout, shell escape, network access or external data files are required once the dependencies are installed.

## Clean offline reproduction

    sha256sum -c SHA256SUMS
    make -j1 verify
    sha256sum build/I41-complete.pdf

The complete paper is `build/I41-complete.pdf`. The reference build has 29 article pages and 8 supplement pages (PDF labels S1 through S8). `checks/assemble.py` compares each combined page's content stream and link targets with its part. It keeps the article and supplement destinations separate, including two different equations numbered (1.1). The reference build checks 276 link targets. The comparison of external links checks the URI strings offline.

GNU Make, grep, latexmk, pdfLaTeX and BibTeX are used with Latin Modern, AMS packages, mathtools, geometry, microtype, TikZ/PGF, hyperref, bookmark and booktabs. The figures and plot data are included. The Python dependencies are pypdf for assembly and SymPy for algebra. The tested versions are Python 3.14.4, pypdf 6.18.0 and SymPy 1.14.0. The Makefile checks the final TeX and BibTeX logs for warnings, missing references or glyphs, and overfull or underfull boxes. The two `sha256sum` commands check the supplied source files and print the PDF digest for comparison below.

- `make parts` builds the two component PDFs using TeX alone.
- `make check` also assembles and checks the complete PDF and final logs.
- `make verify` additionally runs both algebra scripts and checks the figure data.
- `make clean` removes the generated PDFs and TeX work files, including `build/main.bbl`. For an independent check, extract the archive into a new empty directory.

To produce the same PDF manually in a fresh copy, run

    export TZ=UTC SOURCE_DATE_EPOCH=1797033600 FORCE_SOURCE_DATE=1
    mkdir -p build
    pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode -output-directory=build main.tex
    bibtex build/main
    pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode -output-directory=build main.tex
    pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode -output-directory=build main.tex
    pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode -output-directory=build four-cycles.tex
    pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode -output-directory=build four-cycles.tex

    python3 -B checks/assemble.py

The SHA-256 digest of the combined PDF in the reference environment is

    0dca2bb930587994f819bf9bf0fb7d6ba2f0f6906ecb18c67145ed61c1cab840

The clock settings fix PDF metadata. TeX and font versions can affect pagination and binary output. The reference environment uses TeX Live 2025 on Debian, pdfTeX 1.40.28, BibTeX 0.99d, latexmk 4.87 and PGF 3.1.11a.

## Article algebra and figures

    python3 -B checks/identities.py
    python3 -B figures/profile.py --check

Only the first of these two commands needs SymPy. The expected article algebra count is 94. An invalid identity or comparison stops the script with an error.

| Source | Equations and estimates checked |
| --- | --- |
| `geometry`, `scalar_graphs` | Original field and marked point, affine and time changes, slice determinant, chart, finite singularity, height equation, Taylor coefficients and slope integrals |
| `common_phase`, `variations` | Affine phase including the limit at zero linear coefficient, differentiated equations, scaled variables, implicit event at the inner section through third order |
| `terminal`, `bounds` | Derivatives at the terminal section, composition with the observation, signs and rational margins in the damping and integral estimates |
| `model`, `realization`, `finite_gain` | Residues, action scaling, four rational test signs, critical points, quadratic realization, fast and slow equations, both outer graphs, transverse variation and gain |

The symbolic script works with exact expressions. It does not parse TeX or prove estimates on solution intervals, the topological capture argument or convergence. These arguments are in the article. The proof gives no numerical coefficient radius or Hausdorff radius.

Figure 1 is a schematic. Figure 2 uses the explicit function in (6.3), with samples equally spaced in the angle for which `r = sin(angle)^2`. The two panels begin at 0.08 and 0.965 and include the limit at 1. The script checks the chord midpoint errors on a doubled mesh in plot coordinates, the bisection residuals for the illustrative dots, and agreement with `figures/profile-data.tex`. The exact sign and simplicity argument in Lemma 6.1 is independent of this plot. Running `make figures` regenerates the drawing data.

## Supplement algebra and uniform margins

    python3 -B checks/four_cycles.py
    python3 -B checks/four_cycles.py --field 1

The optional second invocation also prints all twelve coefficients of (1.3) in the original time for the indicated positive integer, using exact arithmetic in the field generated by the square root of three. Small values of the integer are easiest to inspect. Machine rounding can erase the perturbation.

The supplementary script starts with (1.2), pulls it back by the given matrix, differentiates the two signed charts and the conic, checks (4.4), (4.5), (4.9) and the primitive of the gain, and compares rational bounds in Sections 2–6. The bounds use ε ≤ 1/4096, ρ = ε³² and n√ε ≤ 1/64. Powers of ε are removed from the inequalities before using their extremal values. Bounds on log 2 and π follow from the series for atanh(1/3) and atan(1/2) + atan(1/3). Expect four signed lower bounds for the displacement divided by ε², each strictly above 1/64, with signs +, −, +, −. None of this requires integrating a stiff numerical orbit.

These are auxiliary calculations on explicit formulas. They do not parse TeX, certify solution domains or replace the proofs of return, isolation and convergence.

## Reading guide

Read `introduction.tex`, `circuit.tex`, `slopes.tex`, `variation.tex` and `observations.tex` in order for the upper bound. The proof of the finite passage lemma is in `finite.tex` (Appendix A). The lower bound uses `sharpness.tex` and `passage.tex` (Appendix B). The references are in `references.bib`.

Theorem 1 of the supplement is the example discussed after Theorem 1.1 of the article. Its sequence differs from the one in Section 6 of the article. Equations (1.1)–(1.3) of the supplement fix all coefficients before any initial value is chosen. Sections 2–5 prove existence and isolation for both returns. Section 6 identifies the two enclosed equilibria and the Hausdorff limits. The four-cycle existence proof is independent of the article. Only the final paragraph of the supplement uses the article's multiplicity bound to infer eventual hyperbolicity of the three upper cycles.
