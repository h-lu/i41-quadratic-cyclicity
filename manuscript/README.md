# Sharp local cyclicity of three for a quadratic realization of I₄¹ on an invariant parabola

Haibo Lu · Shanghai Institute of Technology · 19 December 2026

[main.tex](main.tex) builds the complete English paper with three figures, Appendices A–C, declarations and references. The reference build has 40 portrait A4 pages. All inputs for compilation and checks are local. There is no need for a Git checkout, shell escape, network access or an external manuscript.

## Build and check

Extract the archive into an empty directory. In the directory containing `main.tex`, run

```sh
sha256sum -c SHA256SUMS
make -j1 verify
sha256sum build/main.pdf
```

The manifest covers all 30 inputs in `I41-revised-source.zip` and excludes itself. Compare the digest with the reference value below. If the archive was extracted into a new subdirectory beside the `pdf` directory, run `cmp ../pdf/I41-revised.pdf build/main.pdf`.

```text
602413b97cfe8c7a545ebb18f81f095a8aa330465cd2c7d7204bc37630b6628b  build/main.pdf
```

The reference environment is TeX Live 2025 on Debian, pdfTeX 1.40.28, BibTeX 0.99d, latexmk 4.87, PGF 3.1.11a, GNU Make 4.4.1, Python 3.14.4, pypdf 6.18.0, SymPy 1.14.0 and mpmath 1.3.0. See [requirements.txt](requirements.txt) for the Python packages. The checks also use grep and diff. The TeX packages include Latin Modern, AMS, mathtools, geometry, microtype, TikZ/PGF, float, booktabs, hyperref and bookmark. The Makefile sets `TZ=UTC`, `SOURCE_DATE_EPOCH=1797638400` and `FORCE_SOURCE_DATE=1`. Changes in TeX, font or PGF versions may change pagination, PDF structure and the digest.

| Command | Purpose |
|---|---|
| `make pdf` | Compile the paper to `build/main.pdf` with latexmk, pdfLaTeX and BibTeX. |
| `make check` | Also check the final TeX and BibTeX logs. [document.py](checks/document.py) checks page dimensions and numbering, bookmarks, anchors, labels, citations, links and references to and from Appendix C. URI strings are compared locally. |
| `make -j1 verify` | Run the document checks, exact formula checks, plot reproduction, PDF geometry checks and six negative tests. Compare `build/check-output.txt` with [expected-check-output.txt](expected-check-output.txt). |
| `make figures` | Regenerate [profile-data.tex](figures/profile-data.tex) from [profile.py](figures/profile.py) using only the standard library. The two schematics are native TikZ. |
| `make clean` | Remove generated build products. For a fully independent build, start from a fresh extraction. |

With the optional Poppler utilities pdftotext, pdffonts and pdfimages, run `python3 -B checks/printed.py`. The script checks the embedded fonts, the absence of bitmaps, text boxes and the extraction of every integral and radical sign in the source. [pdf-text.tex](pdf-text.tex) supplies additional Unicode mappings for large mathematical delimiters and operators. The reference check used Poppler 26.01.0.

## Scope of the proof and the checks

[Theorem 1.1](introduction.tex) fixes the field (1.1) and the complete directed graphic (1.3). It counts geometric images of isolated nonconstant periodic orbits by two-sided Hausdorff distance on the closed upper hemisphere. All twelve coefficients may vary. Sections 2–5 and Appendix A prove the local upper bound. [Proposition 3.1](slopes.tex) bounds the total multiplicities of zeros of the logarithm of the return derivative and of the displacement by two and three, respectively, throughout (2.5). It allows any $C^3$ closing map satisfying its slope and logarithmic derivative hypotheses. Lemma 2.4 identifies the actual first return at each captured cycle. Section 6 and Appendix B construct three simultaneous hyperbolic cycles for a single choice of coefficients.

[identities.py](checks/identities.py) checks 97 identities and inequalities. They include the field and affine changes, the twelve-column determinant, the chart at infinity, the two graph equations, the common affine parameter including the case of zero slope, transport of the variations, derivatives at moving and terminal sections, the damping and curvature margins, and formulas for the three-cycle construction.

[Theorem C.1](four-cycles.tex) uses a separate explicit sequence. Each positive integer selects one field with at least four isolated cycles. Three converge to the complete graphic and a fourth to the antipodal point. After proving this theorem, §C.6 applies Proposition 3.1 to infer eventual hyperbolicity of the first three.

Sections 1 and C.7 compare the results with the statements in references [9] and [2]. The one-nest bound in [9] would suffice for the geometric upper bound after the ray argument on page 3. Lemma 18.2 of [2], combined with the cycles constructed in Appendix C, would give hyperbolicity of all four for every $n$. These implications are conditional. The proofs of Theorem 1.1, Proposition 3.1 and Theorem C.1 are independent of both manuscripts.

```sh
python3 -B checks/identities.py
python3 -B checks/four_cycles.py
python3 -B checks/comparison.py
python3 -B checks/four_cycles.py --field 1
python3 -B checks/model_sample.py
```

In [four_cycles.py](checks/four_cycles.py), `e` means $\varepsilon$, `rho` means $\rho_n$ and `D` in the four sign lines means $\Delta_n$. The script checks the two signed charts, their energy identities, (C.13), cancellation in (C.14), the transport equation (C.18), a primitive of the kernel and selected bounds. The four signs after (C.21) are $+,-,+,-$ with signed margins exceeding $\varepsilon^2/64$. The bounds use $\varepsilon\le 2^{-12}$, $\rho_n=\varepsilon^{32}$ and $n\sqrt\varepsilon\le 1/64$.

[comparison.py](checks/comparison.py) starts from the field in (C.2). It checks the base ray and focus, the affine transformation in (C.22)–(C.23), the leading Jacobian, the two direction calculations, the damping normalization, the drop in the right section coordinate and the multiplier identity. These are algebraic checks of the application. They do not verify either external manuscript.

The last two commands are optional. The `--field 1` option prints the twelve coefficients of (C.3) for $n=1$ in the original coordinates and time, over $\mathbb Q(\sqrt3)$. Floating-point arithmetic can erase these perturbations. [model_sample.py](checks/model_sample.py) uses 85 and 130 decimal digits to sample the fixed-$\varepsilon$ model in (6.2)–(6.4) at $c=1.01$. It solves the logarithmic form of the entry–exit equation by bisection at candidate zeros of $Q_\varepsilon$ and prints their slopes and model multipliers. The output is numerical and does not use orbit integration.

Figures 1 and 2 are schematics. Figure 3 plots $\Phi$ in (6.3). [FIGURE-CHECKS.md](FIGURE-CHECKS.md) explains the checks on the final PDF, including the full-interval error bound for each polyline. The scripts operate on explicit formulas and vector paths. The existence, domains, isolation, hyperbolicity, convergence and uniformity arguments are analytic and are given in the paper.
