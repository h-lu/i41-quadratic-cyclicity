# Local cyclicity three for a quadratic realization of I₄¹ on an invariant parabola

**Haibo Lu · Shanghai Institute of Technology · Manuscript, 15 December 2026**

[Read the complete 37-page PDF](I41.pdf) · [Download the reproducibility package](I41-source.zip) · [Build instructions](manuscript/README.md) · [Citation](CITATION.cff) · [All versions on Zenodo](https://doi.org/10.5281/zenodo.22768427)

## Results

- **Theorem 1.1 (article):** the full marked graphic I₄¹ at the specified quadratic base field with an invariant parabola has sharp local cyclicity three in the coefficient space of real planar quadratic vector fields. In a sufficiently small coefficient neighborhood, at most three limit cycles can lie sufficiently close to the entire graphic in Hausdorff distance. Arbitrarily small perturbations can attain the bound with three simultaneous hyperbolic limit cycles.
- **Appendix C:** an explicit sequence of quadratic fields approaching the same base field has at least four limit cycles in each field. Three are nested around the origin and approach the marked graphic. The fourth surrounds a different equilibrium and approaches the opposite point at infinity. This is a whole-plane lower bound for that sequence. It does not give a whole-plane upper bound or four cycles in one nest.

The article proves the local upper bound by controlling the derivatives of a first-return map on its admissible, moving domain. Appendix C specifies the field and separates the two limiting sets.

## Files and verification

| File or directory | Contents |
| --- | --- |
| [I41.pdf](I41.pdf) | 37-page A4 article with the four-cycle construction in Appendix C |
| [manuscript/](manuscript/) | TeX and bibliography, vector figures and plot data, exact checks, and Makefile |
| [I41-source.zip](I41-source.zip) | Downloadable copy of the same source tree |
| [expected-check-output.txt](expected-check-output.txt) | Output of the algebra, four-cycle and figure checks |
| [SHA256SUMS](SHA256SUMS) | Checksums for the distributed PDF, ZIP and check output |

With GNU Make, TeX Live (including latexmk, pdfLaTeX, BibTeX, Latin Modern and TikZ/PGF), and Python 3 installed, run the following from the repository root:

```sh
sha256sum -c SHA256SUMS
python3 -m venv .venv
.venv/bin/python -m pip install -r manuscript/requirements.txt
export PATH="$PWD/.venv/bin:$PATH"
cd manuscript
sha256sum -c SHA256SUMS
make -j1 verify
```

The rebuild is written to `manuscript/build/main.pdf`. The reference versions and exact build commands are in the [source README](manuscript/README.md). The checks cover 97 exact calculations, the four-cycle sign and bound checks, the plot data, and the PDF cross-references. The existence and isolation of the limit cycles and the uniform local upper bound are proved analytically in the text; the scripts are not a formalization of the theorem.

## Cite

Haibo Lu, *Local cyclicity three for a quadratic realization of I₄¹ on an invariant parabola*, manuscript, 15 December 2026. https://github.com/h-lu/i41-quadratic-cyclicity
