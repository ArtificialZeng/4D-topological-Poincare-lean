# Continuation 3 report — the exact side non-containment gap
Original theorem INCOMPLETE. Previously accepted source modules are unchanged.

## What the frozen definitions actually imply
1. `BandProvenance.above` (H1Band.lean:68) is the exact tail superlevel bound:
`∀ x ∈ T.tail m, R.inputs.level (T.provenance.lo m) < R.function x` for m>0.
The fresh theorem `tail_subset_superlevel` exposes it directly.
2. Three strict index gaps (`lo_lt`, `lt_hi`, `hi_lt`) imply `3*m ≤ lo m`.
Hence lo m≥3 on the first top stage, and lo m≥6 on the first bottom stage.
3. `sideSet U .bottom = range (bottom ↑U)` and the top analogue are exact ranges.
`R.bottom_baseline` gives f(bottom p)=f₀(p); `R.top_baseline` gives f(top u)=f₁(u).
4. The actual collar fields are `R.data.bottom_form` and `R.data.top_form`
in `CountableMorseSupplier.OriginalMorseData` (ActualMorseInputs.lean:48–50).
They say locally f(z)=f₀(z.1)+t and f(z)=f₁(z.1)+(1-t), respectively.
At the faces t=0 / t=1 these reduce to the baselines; they assert no side-value interval.
`CollarData.bflow_level/tflow_level` preserve the tail defining function ρ;
`fflow_level` is local near an existing frontier and is not a global f-range assertion.

## Compiled full-target supplier with a precisely named missing field
Namespace for all fresh theorems: `Poincare4D.H1.Handle.H1F`.
`SideSublevelAnchors R :=`
`  (∃ u : U, R.top_function u ≤ R.inputs.level 3) ∧`
`  (∃ p : P, R.bottom_function p ≤ R.inputs.level 6)`.
`sideNonContainment_of_sideSublevelAnchors (R) (hanchors : SideSublevelAnchors R)`
`  : SideNonContainment R`.
`stagesMeetFrontier_of_sideSublevelAnchors (R) (hanchors : SideSublevelAnchors R)`
`  : stagesMeetFrontier R`.
Only the usual frozen manifold assumptions are implicit; no other hypotheses.
Proof: use (2), the baseline identity, monotonicity of levels, and the strict bound (1).
Proposed missing field of `OriginalRealization`, immediately after `inputs`:
`side_sublevel_anchors : (∃ u : U, top_function u ≤ inputs.level 3) ∧`
`  (∃ p : P, bottom_function p ≤ inputs.level 6)`.
This is a proposed normalization, not an edit to the frozen structure or a new axiom.

## Alternative original-exhaustion supplier
`InitialExhaustionMeetsSides R` says `R.original_exhaustion 0` meets each side.
`sideNonContainment_of_initialExhaustionMeetsSides R hinit : SideNonContainment R`.
Uses exactly `R.original_exhaustion_inside 0`, `R.exhaustion_eq 0`, and both baselines.
The corresponding missing field would be `OriginalRealization.original_exhaustion_zero_meets_sides`.

## Two-line obstruction to deriving a low point from the listed collar/level fields
The collar equations prescribe only normal variation of arbitrary proper Morse baselines, so give no upper bound on either side minimum relative to an early level.
Cofinality allows finitely many empty initial sublevels (CompactExhaustion.shiftr explicitly prepends ∅); neither MorseInputs nor OriginalRealization records an initial side-sublevel anchor.

## Certified necessary conditions and the limits of this diagnosis
Applying the frozen canonical `stage0 R` at m=1 proves
`SideNonContainment R → ∃ u : U, R.top_function u < R.inputs.level 4`.
At m=2 it proves `SideNonContainment R → ∃ p : P, R.bottom_function p < R.inputs.level 7`.
In particular `R.inputs.level 4 ≤ -3 → ¬ SideNonContainment R`, by function_bounded_below.
These are proved conditional obstructions, not an exhibited full OriginalRealization countermodel.
No theorem constructing a realization satisfying the obstruction is claimed.
The necessary/sufficient thresholds differ (4/7 vs 3/6); no equivalence is claimed.

## What is obtained without any extra field
`eventual_sideNonContainment R` proves one uniform threshold N for all T and m≥N.
Choose one cap point, use both side baselines and R.inputs.cofinal on their maximum,
then N≤m≤lo m supplies the low-point criterion. The finite initial gap remains.
This diagnoses cofinality; it does not replace the requested full target with an eventual one.

## Evidence
H1FNonContainment-001: official exit=0, no warnings; successful unchanged probe 010 first.
H1FNonContainmentAudit-001: official exit=0; 15 exact types, 38 owned declarations, 56,702 constants, only std3.
All receipts and probes are preserved; finite caps and three-strike limits remain binding.
The unconditional sideNonContainment_holds and stagesMeetFrontier_holds are NOT claimed.
