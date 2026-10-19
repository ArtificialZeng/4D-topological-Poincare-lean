# CX-ORIGINAL-THREE-HANDLE-COMPARISON semantic milestone

**Verdict: PASS for the stated original index-three simplicial germ comparison.**
No missing geometric premise, hidden inverse/fibration input, object substitution,
or circular use of the new conclusion was found in this bounded assembly review.
Global S2, smoothing and the original Freedman/Poincare theorem are not accepted
by this result.

Proof: `3e13e14d0b888c5c68e1ee5f8e511f060c32ce43`.
Handoff: `5acf954ddb72b2dc2890de50706072cf0d2c55b2`.
Reviewer: Codex subagent `/root/claude_next_geometry`, 2026-10-19.
Scope: the three new assembly files, original geometry definitions, DS050's
new closed cover, the consumed second-half fibration interface, and necessary
original comparison-piece interfaces. Previously reviewed generic Kan and
index-two assembly proofs were reused, not re-reviewed.

The three assembly sources have no worktree diff against the proof commit.
The consumed DS050 source has no diff against `191bd19b88e9c8fc18dd40e73499eec98ccd8ed8`;
the two inspected second-equator coordinate/fibration sources have no diff
against `90fe730650941cd8c8fdec9b9e5b9ab3186424ea`.
No compilation, full-library hash, mathematical edit, task-state mutation,
or Git commit was performed by this review.

## 1. The original four-dimensional pair is retained

`LashofThreeHandleGeometry` fixes:

- `Side := EuclideanSpace ℝ (Fin 3)`;
- `Free := EuclideanSpace ℝ (Fin 1)`;
- `Space := Side × Free`, with its original ordinary product topology;
- `core := {x | ‖x.1‖ ≤ 1 ∧ ‖x.2‖ ≤ 1}`;
- `attaching := {x | ‖x.1‖ = 1 ∧ ‖x.2‖ ≤ 1}`.

Consequently the final attaching carrier is the entire `S² × D¹` of the
original `D³ × D¹` core. Each new theorem uses this `Space` both as source and
self-target, and explicitly retains the formal model `(E := Space)`. The
first equator imposes `x.1 0 = 0`; its two second halves impose the sign of
`x.1 1`; the subequator imposes both coordinate equations. None of these
carriers is replaced by an abstract homeomorphic set in the final statements.

## 2. The inner descent closes the original entire first equator

`ThreeEquatorDifferential.threeEquator_differential_homotopy_equivalence`
returns an actual inverse and both full simplicial interval homotopies for
the original differential on `threeEquator`, with no extra parameters.
Its concrete inputs are:

| Needed input | Supplied producer |
|---|---|
| Original second negative/positive half comparisons | `threeSecondNegative_differential_homotopy_equivalence`, `threeSecondPositive_differential_homotopy_equivalence` |
| Original subequator comparison | `threeSubEquator_differential_homotopy_equivalence` |
| Closed cover and exact union/intersection/inclusions | DS050 `ThreeEquatorCover.lean`, proof `191bd19b...` |
| Negative-half regular restriction fibration | `LashofThreeEquatorRestrictionFibration.negative_restriction_fibration Space`, proof `90fe7306...` |
| Same formal restriction fibration | Existing formal closed-subset theorem and DS050's `isClosed_threeSubEquator` |
| Literal named pullbacks and differential squares | Previously reviewed named-cover pullbacks, with actual differential restriction naturality |
| Six Kan instances and strict-pullback homotopy descent | Existing regular/formal Kan instances and previously reviewed generic comparison |

DS050 splits the original first equator by coordinate **one**, not the entire
attaching set again by coordinate zero. The union proof uses the real total
order; the intersection proof uses antisymmetry. Its closedness and compactness
are obtained from the original first equator and the continuous coordinate
projection. Thus its supplied identities match the exact consumer, including
the original subequator, and are noncircular.

The three piece comparisons also match the original ambient/model: the
second-half producer enforces the first-coordinate hyperplane under the
actual hemisphere chart, using poles ±e₁ orthogonal to coordinate zero; the
subequator producer identifies it exactly with the two disjoint compact convex
`{(0,0,±1)} × D¹` slices before applying the existing disjoint-cover comparison.
Neither comparison takes the desired whole-equator result as an input.

## 3. The new regular fibration is the required original one

The consumed interface concludes a genuine `Fibration` of the original
regular restriction for `threeSubEquator ⊆ threeSecondNegative`. It has only
an ordinary target `Q` with topology/Hausdorffness; at the consumer `Q=Space`
these are ordinary existing instances. It does not ask for a desired horn
lift, geometric certificate or comparison theorem.

The inspected coordinate producer is a full ambient homeomorphism
`Space ≃ₜ Plane × (ℝ × Free)` that records the original zero coordinate
separately. Its exact image lemmas send the original carriers to the thin
semicircle/equator pair; the tail norm agrees with the original side norm
on the actual zero-coordinate locus. This keeps the ambient dimension four.
The fibration producer uses an existing two-half horn lift and compact normal
thickening, with an actual ambient closed-unit-ball transport for the free
factor. It does not identify a thin disk with a full four-dimensional ball.
The lift is transported back using those proved image equalities, then turned
into the precise regular restriction fibration. Earlier cofinal/thickening
proofs are inherited inputs; no full fresh review of them is claimed here.

## 4. Outer descent covers the whole attaching sphere, then the core

`ThreeAttachingDifferential.threeAttaching_differential_homotopy_equivalence`
performs the outer descent on `threeNegative`, `threePositive`, and the now
proved **entire** `threeEquator`. DS049 supplies their literal closed-cover
identities with union equal to the original whole `attaching`. The original
negative larger-half restriction fibration, the formal closed restriction,
and the two original hemisphere comparisons supply the remaining inputs.
Only the required same side is used for both fibrations. The result is both
inverse homotopies for the actual differential on the full `S² × D¹` carrier.

`OriginalThreeHandleComparison.exists_original_relative_comparison` then uses:

- the existing original compact-convex three-core comparison;
- this actual whole-attaching comparison;
- `index_three_restriction_fibration Space` for the original regular
  core-to-attaching map;
- the formal restriction fibration using original attaching compactness;
- the original differential restriction square.

The only theorem inputs are `K : SSet`, the prescribed regular attaching map
`f₂`, formal core map `φ₁`, and their prescribed whole attaching homotopy `h₂`.
There is no assumption that `K` is finite or Kan, and no supplied inverse,
restriction lift, or geometric equivalence. The generalized comparison returns
`f₁` whose restriction is literally `f₂` and a homotopy `h₁` satisfying the
whole-map equality `h₁.h ≫ formal.restriction = h₂.h`.
This preserves all of the prescribed simplicial attaching homotopy rather
than merely its endpoints or its class. The dependency order is pieces →
whole equator → whole attaching → relative core comparison; no new terminal
is used to manufacture an earlier premise.

## 5. Verification and independence limits

The author's stage-three receipts record official Lean 4.35, exit 0 and zero
warnings for all three new modules. The four public terminal axiom queries
were read directly and list only `propext`, `Classical.choice`, `Quot.sound`.
This review relies on those actual build records; it does not claim to have
performed another kernel run.

The reviewer did not implement these three assembly modules or DeepSeek's
DS050 proofs. It did prepare DS050's precise task/type-smoke packet, and it
is the author of the small ambient-unit-ball transport leaf consumed by the
second-half fibration. Thus the assembled-path review is separate from its
author, but **not every transitive dependency has a wholly independent author
and reviewer**. The same model/team context is shared. The normed-ball leaf's
author gate is not converted here into independent peer certification.
This is not a human-expert semantic endorsement or a new independent audit
of all of Lashof's historical argument.

## 6. Accepted scope and next boundary

Accept this exact original index-three self-model simplicial-germ comparison
for development and milestone recording. Its statements do not change the
original definitions, and no residual hypothesis inside this local contract
was found. As in the reviewed index-two result, equality of whole homotopies
means equality of actual morphisms of the existing germ simplicial sets;
it does not by itself select one global open representative for an arbitrary
infinite simplicial parameter object.

Arbitrary target-manifold transport, global relative handle iteration,
open-immersion/S2 realization, smoothing, Casson/DET, and final Freedman
recognition remain separate consumers and obligations. This review neither
covers current target transport work nor any Claude design/longitude geometry,
and must not be counted as completion of those tasks.
