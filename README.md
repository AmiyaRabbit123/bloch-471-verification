# Bloch constant 57a: verification of the 0.471 claim

**P.Zeng** (AmiyaRabbit123). Work in progress with OpenAI Codex assistance.
The result under investigation is Junhui Choi's [Theorem 1.1](https://hexagonmath.org/2612.06418v1),
not a new bound. [Source deposit](https://doi.org/10.5281/zenodo.25551320) and
[database entry](https://github.com/teorth/optimizationproblems/blob/main/constants/57a.md).

**Status: partial Lean formalization and a successful numerical replay.**
There is no Lean theorem here asserting `471 / 1000 <= C57a.blochConst`
yet. Neither the replay nor this work constitutes independent human review.

## Lean results

The entry point is [Choi.lean](Choi.lean). In particular:

* [Landau](Choi/Landau.lean) reduces a violation of the proposed bound to
  a normalized counterexample analytic near the closed unit disk.
* [EmptyDisc](Choi/EmptyDisc.lean) proves existence of an extreme maximizing
  center and a directional contact condition. [Sheet](Choi/Sheet.lean)
  constructs the inverse sheet whose complement serves as the obstacle.
* [Contact](Choi/Contact.lean) combines the Bonk disk, critical-cluster and
  first-hit arguments. `Choi.contact_witness` supplies a point on the ray,
  its preimage, the lower bound `sqrt 3 / 4` on its modulus in the image,
  and the slack bounds for the same witness.
* [Isolation](Choi/Isolation.lean) proves bounded radial lifts isolate their
  critical value among nearby visible contacts. [Sweep](Choi/Sweep.lean)
  gives a planar contact alternative, and [TwoContacts](Choi/TwoContacts.lean)
  formally excludes two contacts both lacking a type B witness.
  `Choi.Obstacle.contact_barycentric` records the distinct contact points
  and nonnegative coefficients whose weighted sum is zero.
  The same module turns those coefficients into the kernel-checked statement
  `Choi.Obstacle.contact_convexHull`. [Selection](Choi/Selection.lean)
  packages the next alternative: exactly two contacts, with at least one type B
  witness, or three distinct contacts whose convex hull contains the origin.
  `Choi.Obstacle.contact_nonpos_projection` derives the corresponding
  no-strict-open-half-plane condition for every direction.
  [Angles](Choi/Angles.lean) records the antipodal pair's separation as π,
  the polar dot-product identity, and the corresponding outside-semicircle
  consequence for a contact hull. It also bridges `caseA` and `caseB` to
  nominal angles without claiming the numerical certificate bound.
  [Gaps](Choi/Gaps.lean) formalizes the complementary-arc estimate used in
  the B--B branch, with the type-A 5.5-degree deviation exposed as an explicit
  hypothesis.
  [CaseArithmetic](Choi/CaseArithmetic.lean) proves the exact `δ₀` margins
  for the AAB, ABB and BBB gap sums; it does not supply the missing analytic
  AA-separation or certificate bounds. It also closes the conditional two-point
  thresholds: `π - 5.5° > α_AB` and `π > α_BB`.
  [CaseI](Choi/CaseI.lean) assembles the two-contact branch into a `CaseI`
  proposition, retaining `TypeADeviation` as an explicit analytic premise;
  `choose_caseI_or_triple` combines it with the three-contact alternative.
  [CaseII](Choi/CaseII.lean) lifts the three nominal angles to a single turn,
  orders them and checks the cyclic gap ranges for every assignment of types.
  `choose_caseI_or_caseII` proves the Section 10 dichotomy conditional on
  `TypeADeviation` and `TypeASeparation`. The former is proved below;
  the latter remains open here.
* [Deviation](Choi/Deviation.lean) proves that complex rescaling and reflection
  preserve the Bloch class. They reduce the 5.5-degree estimate on the whole
  disk to a single one-sided inequality at the positive real point `R1`.
  [Constants](Choi/Constants.lean) derives that estimate from nonnegativity
  of a finite `constLower` expression, including the sample offsets, critical
  point multiplier and explicit series tail.
* [RationalCone](Choi/RationalCone.lean) uses reflection and a narrower
  cone with coefficient `(144 + 1508 i) / 1000` to avoid trigonometric
  entries in the dual. [DevData](Choi/DevData.lean) gives 108 rational
  samples adapted from Choi's `devA` and 59 residual budgets. Their
  admissibility and the [integer tests](Choi/DevChecks.lean) are checked
  by the kernel, without assuming anything about candidate generation.
  [ExactDual](Choi/ExactDual.lean) and [DevResidual](Choi/DevResidual.lean)
  identify the integer moments with the series residuals and bound their
  weighted sum by `2/1000`, against a base of at least `5/1000` after
  offsets. [DevTail](Choi/DevTail.lean) bounds the remaining tail by
  `5/2000`, so `Choi.ExactDual.cone_certificate` has margin at least
  `1/2000`. `Choi.typeADeviation` proves the 5.5-degree estimate for
  every map in `InBlochClass`. `Choi.cases_of_separation` now needs only
  AA separation in addition to the normalized counterexample assumptions.
* [GridDual](Choi/GridDual.lean), [GridSound](Choi/GridSound.lean) and
  [GridTail](Choi/GridTail.lean) check 80th-order rational certificates for
  derivatives of `f = G'`. [Slopes](Choi/Slopes.lean) uses three
  [slope witnesses](Choi/SlopeData.lean) and rescaling to prove strict
  negativity of the radial real derivative at critical points.
  [Curvature](Choi/Curvature.lean) turns [nine directions](Choi/CurvatureData.lean)
  and their reflections into `‖G'''‖ ≤ 70` throughout the closed `R1` disk.
  [CloseZeros](Choi/CloseZeros.lean) proves Lemma 8.4 using a quadratic
  Taylor remainder and three radial intervals, not the full 43-row table.
  In particular `Choi.close_zeros` gives separation strictly above 3640 ticks.
  [AAReduction](Choi/AAReduction.lean) reduces the stronger separation to
  `AAExclusion` on ordered radii and angles from 3640 to 29130 ticks.
  This last box exclusion is still a premise, not a verified fact.
* [Tangent](Choi/Tangent.lean) gives a tangent bound conditional on the
  metric estimate. [Leaf](Choi/Leaf.lean) derives a contradiction from
  exact row and margin inequalities, using [explicit tails](Choi/Tails.lean).

Open steps include the AA critical-point separation estimate, case normalization,
the Ahlfors metric estimate, box constraints and second disk, and a
kernel-checked proof of coverage and positivity for the concrete witnesses.
The C++ output is not an input to any of these Lean proofs.

With the pinned Lean 4.36.0 toolchain and Mathlib manifest, run:

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

[Audit.lean](Audit.lean) prints axiom dependencies for selected results.
The local check used Lean directly with cached Mathlib; every printed set
was a subset of `propext`, `Classical.choice`, `Quot.sound`.

## Numerical replay

Run `bash replay.sh` on Linux with a C++20 compiler, Python 3, curl,
unzip, tar and xz. The [replay run](https://github.com/AmiyaRabbit123/bloch-471-verification/actions/runs/51407325187)
checked 488 file hashes and accepted all 888,653 leaves with Choi's
original checker. The smallest reported margin was `5.545e-08`.
On AB root 0, it rejected a truncated file and a changed target of
`4712 / 10000`. These negative controls test the checker, not an upper
bound on Bloch's constant. See the [logs](replay-receipt/replay.log).

## Attribution

Junhui Choi is the author of the claimed bound, manuscript, certificates
and numerical checker. [Analysis](Choi/Analysis.lean) and [Bonk](Choi/Bonk.lean)
adapt G. Du's [2026 Lean development](https://github.com/math-optimization-problems/c57a-bloch-constant/tree/7a8ab628ac24e9163af2b1da3bd5ecbca03a5081/lower-bound-lean)
via P.Zeng's [0.458 project](https://github.com/AmiyaRabbit123/bloch-constant-458).
Changes include the closed-disk neighborhood, a supremum-based normalization
and a separately reusable distortion estimate. This adaptation retains
[CC BY-NC-SA 4.0](LICENSE). The separate source archive is not bundled;
the rational sample table is an adaptation of the `devA` witness, not a
copy of the original checker. OpenAI Codex assisted with the proofs,
tooling and documentation.
