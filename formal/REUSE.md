# Source ledger

All paths are relative to this project. The ported, author-owned code is identified below. File hashes refer to the original source snapshots. No old I₄¹ development is a build or proof dependency.

## Linked proof sources

**Lean and Mathlib.** Lean 4.36.0 (release commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) and [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) (Apache-2.0) are fixed by `lean-toolchain` and `lake-manifest.json`. The local cache was copied into a new private `.lake/packages` tree. Only the pinned Lean dependencies were copied. The proof modules of the author were compiled from source. The actual uses include `ODE_solution_unique_univ`, `Metric.hausdorffDist`, its two pointwise inclusion theorems, `Convex.centerMass_mem`, `Set.encard`, and the implicit function and interval integral calculus.

**Cross B = 1/2 and Hamiltonian two-saddle pairs.** The snapshot of CrossBHalf had base `95b8bd26218acff94f5f5902bb0a7d0dd46de423`, Lean 4.36.0, and the Mathlib revision above. Its common flow code derives from the author's `TwoSaddlePairs` snapshot `a006a288277f768672139de2d58df51666369df2`. Compared the definitions and the parametric return-map theorem in that snapshot. The Euclidean twelve-coefficient norm is retained. The generic code in `I41/Common` was namespaced, given local imports and provenance headers, and in two cases shortened. No CrossBHalf target, hemicycle classification or B-specific bound enters the proof.

| Original file | Original SHA-256 | Source included |
| --- | --- | --- |
| Defs.lean | `9fe17de00f701d77302e70d1c9034c38132d3345dd1d23df7ddd0e541c22fe84` | All. Quadratic fields, geometric orbit images, isolation in a neighbourhood, prime periods, affine and time invariance |
| Flow.lean | `d03db0933b4a5264756a5e589245b95dba4318bd2a8bc44a97d8bf97485957d6` | All. Smooth finite-time parametric ODEs, scalar barriers, Liouville |
| Poincare.lean | `9af9ca6fa963f2397e15fd4e2640e71517d8d9bf731338423f36124af16391b7` | All. Local genuine first return, section independence of the multiplier and order, isolation for finite order |
| PoincareDisc.lean | `f4f74a9b840732595965abd0589ab212c3fa263ff9c2329485b4d2f3758c0498` | Lines 1–5, 21–370, 590–659 and 1262–1447. Round metric, compact upper hemisphere, normalization and affine action |
| PeriodicGlue.lean | `f36cff178b8544751df59b4381244bbc33dd598352680ba1e3ae567d245e74f4` | Lines 1–374. Periodization of a closed solution and two-arc concatenation |

The table gives input hashes, before namespacing and the Lean 4.36 module conversion. All five source files now use public imports. The coefficient-composition helper `QuadField.compPoly2` is exported for the affine action. The port updates deprecated notation, clarifies real types and coercions, and removes two unnecessary completeness arguments from Volterra lemmas. The integral-curve and first-return definitions are unchanged. The independent upper and lower bounds require no target theorem from these projects.

The separate single-nest argument in the development repository is excluded from this standalone proof.

## Actual reuse in the lower proof

The common source files above supply `clampIcc` for positive clocks and time extensions, `concat_within_two` and `periodicize_closed_curve` for admissible real-time trajectories, and `floquetMultiplier_eq_exp_integral_div` for the multiplier of a minimal traversal. The last use is in `I41/Lower/Physical.lean`. The action pairing, explicit family and forcing polynomial, singular and outer coordinate changes, tracking estimates, three brackets, divergence limits, and two-sided approximation are proved in this branch. The [proof roadmap](LOWER-PLAN.md) records the construction. No theorem from the public single-nest proof is used in the import closure of `I41.Sharp`.

The through-interval proof additionally uses the common `exists_parametricODESolution` and `liouville_formula` on the autonomous lift of the scalar chart, with its domain defined by positive height and speed. The sorted successive-root construction in `I41/Count/Rolle.lean` is adapted from the author's `exists_iteratedDeriv_eq_zero_aux` in the common Poincaré file identified above. Its exposed result now produces an entire second weighted list, on any order-connected set, and needs only continuity for the first Rolle step. This permits using derivative identities before the second differentiation.

## Direct local upper bound

The direct entry point is `I41.Independent`. It imports `I41.Reduction.Upper` and `I41.Sharp`. The projection of a hemisphere point into the affine plane uses `I41.ConvexCapture`, which has no dependency on the single-nest proof. The local proof uses the common section-conjugacy and affine positive-time invariance lemmas, including `returnMultiplicity_congr_conjugacy` and `cycleMultiplicityIn_pushforward`. The complete finite passage in nullcline coordinates, its two log-derivative bounds, spherical capture, three-zero argument, and the full twelve-variable implicit equation are local to this branch. The implicit solution uses Mathlib's `ContDiffAt.implicitFunction`. No external cyclicity or multiplicity theorem is required by this route.

## Marked geometry and simultaneous attainment

The [vertex orders](I41/Marked/Vertices.lean) use Mathlib's `AnalyticAt.analyticOrderAt_eq_natCast`. The [determinant certificate](I41/Reduction/Determinant.lean) uses `Matrix.det_mul`, the determinant of a triangular matrix and `RingHom.map_det`. The finite integer computations are reduced with `decide +kernel` inside Lean. The [Jacobian proof](I41/Reduction/Jacobian.lean) identifies this certificate with the derivative of the actual parameterization. The [stability calculation](I41/Lower/Stability.lean) uses the actual prime-period divergence integral from the common library. Its three sign estimates, the interlacing argument and the common-section realization are proved here. The complete independent entry point is `I41.Local`.

## Orders, metrics and physical time

The [equatorial contact proof](I41/Marked/Contact.lean) differentiates a normalized polynomial representative in original time. [Orders](I41/Count/Orders.lean) uses Mathlib's iterated derivatives and extended natural numbers. Its finite-sum equivalence is proved in this project. [Hausdorff](I41/Hausdorff.lean) uses compact maximum attainment for both point-to-set distances. [Periods](I41/Periods.lean) applies the common `exists_parametricODESolution` to the constant equilibrium solution, then uses `quadField_ode_unique` on a prescribed interval. [Sequence](I41/Sequence.lean) derives all three simultaneous limits from the explicit family.

## The isolation convention

[I41/Isolation.lean](I41/Isolation.lean) proves that for any real planar quadratic field, isolation by containment of whole periodic images is equivalent to an open neighborhood meeting no other periodic image. The comparison with [Gerko's CycleIsolation.lean](https://github.com/agerko1729/hilbert-16-quadratic/blob/01071278ca1967fa0933a0a9ba58d9a193069f71/FourCycles/CycleIsolation.lean) suggested the closest-section argument. Our implementation uses the common local flow and `isLimitCycle_iff_returnMap_isolated`, a separate strict-decrease lemma for either a forward or a backward section coordinate, and the derivative of the time–section map at each point of the cycle. The determinant of that derivative gives local openness via Mathlib's `HasStrictFDerivAt.map_nhds_eq_of_surj`. This theorem has no imported dependency on the public single-nest proof. [The external example](tools/Contract.lean) verifies both neighborhood conditions for the same three actual orbits.
