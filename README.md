# Sharp local cyclicity of three for a quadratic realization of I₄¹ on an invariant parabola

[![Lean formal verification](https://github.com/h-lu/i41-quadratic-cyclicity/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/h-lu/i41-quadratic-cyclicity/actions/workflows/lean.yml?query=branch%3Amain)

**Haibo Lu · Shanghai Institute of Technology · Preprint, 19 December 2026**

[Read the 40-page A4 paper](I41.pdf) · [Download the matching LaTeX and reproducibility package](I41-source.zip) · [Build and verification instructions](manuscript/README.md) · [Cite](CITATION.cff) · [All versions on Zenodo](https://doi.org/10.5281/zenodo.22768427)

## Results

- **Theorem 1.1:** Near the specified quadratic field, the full marked graphic I₄¹ has sharp local cyclicity three in the twelve-dimensional coefficient space of real quadratic vector fields. Three simultaneous hyperbolic cycles can approach the entire graphic in Hausdorff distance on the compactified upper hemisphere.
- **Proposition 3.1:** A uniform first-return displacement bound gives total zero multiplicity at most three near the full graphic and also applies to the specified class of nonlinear closing maps. The manuscript distinguishes this from the geometric bound on the number of distinct cycles and states its relation to concurrent work.
- **Theorem C.1:** In a separate explicit sequence of quadratic fields, at least four cycles coexist. Three are nested around the origin and approach the graphic, while a fourth surrounds a different equilibrium and tends to the antipodal point at infinity. This is not a whole-plane upper bound or a four-cycle nesting claim.

## Lean formalization

**Palomar Registry:** [PALOMAR-2026-12-23-000106 (version 1)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-23-000106&version=1) independently registers the Lean formalization of Theorem 1.1, including exact geometric and multiplicity cyclicity three. The compared theorem has existential stability labels (two attracting and one repelling); the ordered shooting-window assignment is a separate Lean result.

[Theorem 1.1 and the first-return multiplicity bound](formal/I41/Result.lean) are formalized in Lean 4. The verified statement gives a uniform local bound of three, including multiplicities, and realizes three distinct hyperbolic limit cycles in one perturbed quadratic field. In the construction their stability alternates: attracting, repelling, attracting.

The [standalone Lean project](formal/README.md) documents the correspondence with the paper and how to reproduce the verification. CI builds the proof, checks that it uses only the three standard Lean axioms, and replays the theorem and four external statements in a fresh kernel. To run the same checks locally:

```sh
cd formal
lake exe cache get
./check.sh
./tools/check-contract.sh
```

## Reproduce the paper

Run `sha256sum -c SHA256SUMS` from this directory. The archive contains the same source and checks as [manuscript/](manuscript/). Follow its [build instructions](manuscript/README.md); the reference target is `make -j1 verify`. The manuscript scripts check formulas, data, and the generated document. The Lean proof is checked separately as described above.
