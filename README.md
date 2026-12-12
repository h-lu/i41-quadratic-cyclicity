# The local cyclicity of the quadratic graphic I₄¹ is three

**Haibo Lu · Shanghai Institute of Technology · Manuscript, 12 December 2026**

[Read the complete 37-page PDF](I41.pdf) · [Download the reproducibility package](I41-source.zip) · [Build instructions](manuscript/README.md) · [Citation](CITATION.cff)

## Results

- **Theorem 1.1 (article):** the full marked graphic I₄¹ has sharp local cyclicity three in the coefficient space of real planar quadratic vector fields. In a sufficiently small coefficient neighborhood, at most three limit cycles can lie sufficiently close to the entire graphic in Hausdorff distance. Arbitrarily small perturbations can attain the bound with three simultaneous hyperbolic limit cycles.
- **Theorem 1 (supplement):** an explicit sequence of quadratic fields approaching the same base field has at least four limit cycles in each field. Three are nested around the origin and approach the marked graphic. The fourth surrounds a different equilibrium and approaches the opposite point at infinity. This is a whole-plane lower bound for that sequence. It does not give a whole-plane upper bound or four cycles in one nest.

The article proves the local upper bound by controlling the derivatives of a first-return map on its admissible, moving domain. The supplement specifies the field and separates the two limiting sets.

## Files and verification

| File or directory | Contents |
| --- | --- |
| [I41.pdf](I41.pdf) | 29-page article and 8-page supplement in one PDF |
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

The rebuild is written to `manuscript/build/I41-complete.pdf`. The reference versions and exact build commands are in the [source README](manuscript/README.md). The checks cover 94 exact article calculations, the supplement's sign and bound calculations, the plot data, and the assembled PDF links. The existence and isolation of the limit cycles and the uniform local upper bound are proved analytically in the text; the scripts are not a formalization of the theorem.

## Cite

Haibo Lu, *The local cyclicity of the quadratic graphic I₄¹ is three*, manuscript, 12 December 2026. https://github.com/h-lu/i41-quadratic-cyclicity
