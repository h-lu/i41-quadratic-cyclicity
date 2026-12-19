# Sharp local cyclicity of three for a quadratic realization of I₄¹ on an invariant parabola

**Haibo Lu · Shanghai Institute of Technology · Preprint, 19 December 2026**

[Read the 40-page A4 paper](I41.pdf) · [Download the matching LaTeX and reproducibility package](I41-source.zip) · [Build and verification instructions](manuscript/README.md) · [Cite](CITATION.cff) · [All versions on Zenodo](https://doi.org/10.5281/zenodo.22768427)

## Results

- **Theorem 1.1:** Near the specified quadratic field, the full marked graphic I₄¹ has sharp local cyclicity three in the twelve-dimensional coefficient space of real quadratic vector fields. Three simultaneous hyperbolic cycles can approach the entire graphic in Hausdorff distance on the compactified upper hemisphere.
- **Proposition 3.1:** A uniform first-return displacement bound gives total zero multiplicity at most three near the full graphic and also applies to the specified class of nonlinear closing maps. The manuscript distinguishes this from the geometric bound on the number of distinct cycles and states its relation to concurrent work.
- **Theorem C.1:** In a separate explicit sequence of quadratic fields, at least four cycles coexist. Three are nested around the origin and approach the graphic, while a fourth surrounds a different equilibrium and tends to the antipodal point at infinity. This is not a whole-plane upper bound or a four-cycle nesting claim.

## Reproduce

Run `sha256sum -c SHA256SUMS` from this directory. The archive contains the same source and checks as [manuscript/](manuscript/). Follow its [build instructions](manuscript/README.md); the reference target is `make -j1 verify`. The scripts check formulas, data, and the generated document, not the full mathematical proof.
