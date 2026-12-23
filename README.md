# I41: exact local cyclicity three

This package contains the Lean development for Theorem 1.1 of the public
[40-page I41 preprint](https://github.com/h-lu/i41-quadratic-cyclicity/blob/e5ceee401151ccfcbc94fd0497ff071776718529/I41.pdf).
The [Challenge](formal/Challenge.lean) states the real quadratic vector field,
compactified graphic, periodic orbit and first-return multiplicity definitions.
The [Solution](formal/Solution.lean) invokes the existing exact main result and
includes the multiplicity and simultaneous attainment by two attracting and one repelling cycle. The compared theorem uses existential labels and does not specify shooting-window order. The attraction–repulsion–attraction shooting-window assignment is a separate development result (`I41.signed_three_on_one_section`), not a Comparator target. See the
[pinned public coverage and audit guide](https://github.com/h-lu/i41-quadratic-cyclicity/blob/e5ceee401151ccfcbc94fd0497ff071776718529/formal/README.md).
Apache-2.0 applies to the first-party Lean source, not the paper.
