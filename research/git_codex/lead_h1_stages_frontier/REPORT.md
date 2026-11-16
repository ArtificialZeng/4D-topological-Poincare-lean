# H1F report: positive-stage components meet the frontier
Status: conditional result; the original 4D theorem remains INCOMPLETE.
Scope: this directory only; no upstream source or environment was edited.

## Exact output and hypotheses
Namespace: `Poincare4D.H1.Handle.H1F`.
`stagesMeetFrontier_of_sides (R : OriginalRealization U)`
`  (hside_not_contained : SideNonContainment R) : stagesMeetFrontier R`.
`SideNonContainment R := ∀ T : ProtectedTails R, ∀ m : ℕ, 0 < m →`
`  ¬ sideSet U (minusSide m) ⊆ T.tail m`.
Ambient hypotheses: `[TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]`
and `[IsManifold 𝓘(ℝ,Euclidean4) ∞ P]`, with `U : Opens P`, exactly as frozen.
No extra connectedness, compactness, regularity, or local-tail-topology hypothesis.

## Mathlib-level decomposition, with exact statements and hints
Here Y is a topological space, F a set, x a point; component means connectedComponentIn.
1. `H1F.isClosed_componentIn (hF : IsClosed F) (hx : x ∈ F) :`
`     IsClosed (connectedComponentIn F x)`.
Hint: rewrite `connectedComponentIn_eq_image hx`; use the closed subtype embedding.
2. With `[PreconnectedSpace Y] [LocallyConnectedSpace Y]`, prove
`   H1F.component_meets_frontier (hF : IsClosed F) (hproper : ∃ y, y ∉ F)`
`     (hx : x ∈ F) : (connectedComponentIn F x ∩ frontier F).Nonempty`.
Hint: if the intersection is empty, every component point lies in interior F.
Use `connectedComponentIn_mem_nhds` and `connectedComponentIn_eq` to make it open.
It is also closed by (1); `IsClopen.eq_univ` contradicts hproper.
3. For topological Z, continuous f:Y→Z, and the same two Y instances, prove
`   H1F.image_component_meets_frontier (hf : Continuous f) (hX : IsClosed X)`
`     (hproper : ∃ y, f y ∉ X) (hx : x ∈ X ∩ range f) :`
`     (connectedComponentIn (X ∩ range f) x ∩ frontier X).Nonempty`.
Hint: apply (2) to f⁻¹'X, map its component with image_connectedComponentIn_subset,
and map its frontier using `hf.frontier_preimage_subset X`; injectivity is unnecessary.
4. `bottom_preconnected (R : OriginalRealization U) : PreconnectedSpace P`;
`   top_preconnected (R : OriginalRealization U) : PreconnectedSpace U`.
Hint: R.contractible supplies connected W; each continuous retraction is surjective
by R.bottom_retracts / R.top_retracts. Apply isPreconnected_range and range_eq.
Local connectedness of P and U comes from ChartedSpace.locallyPathConnectedSpace.
5. `componentsMeetFrontier_of_side R s (hX : IsClosed X)`
`     (hside_not_contained : ¬ sideSet U s ⊆ X) : ComponentsMeetFrontier U s X`.
Hint: split s; apply (3) with bottom or top. The final stage theorem uses T.closed m.
6. `levels_strictMono (R : OriginalRealization U) : StrictMono R.inputs.level`.
Hint: level n < buffer n < level(n+1), then strictMono_nat_of_lt_succ.
7. `not_mem_tail_of_le_lower R T (hm : 0 < m)`
`     (hw : R.function w ≤ R.inputs.level (T.provenance.lo m)) : w ∉ T.tail m`.
Hint: hw excludes the open band; provenance.outside transfers tail membership to
originalTail at src m, contradicting lo_lt and (6).
8. `SideLowPoints R := ∀ T m, 0 < m → ∃ w ∈ sideSet U (minusSide m),`
`     R.function w ≤ R.inputs.level (T.provenance.lo m)`.
Then sideNonContainment_of_lowPoints and stagesMeetFrontier_of_lowPoints apply (7).
The corollary stagesMeetFrontier_of_initialLowPoints only assumes
`∀ s : Side, ∃ w ∈ sideSet U s, R.function w ≤ R.inputs.level 0`.

## Precise upstream gap and integration point
OriginalRealization fields are in actual_original_countable_morse_decomposition/OriginalCountableMorseDecomposition.lean:22.
ProtectedTails and BandProvenance are in claude-q/lead_h1_exchanges/source/H1Target.lean:105 and :41.
MorseInputs has no initial-low-point/nonempty-initial-sublevel field; cofinality is only eventual.
R.original_exhaustion_inside would give low points if a suitable original compact stage
were proved to meet both ends early enough; no such early-stage supplier was found.
The earlier exists_capped_common_regular_controlled_levels theorem supplies K n⊆interior(D n).
An upstream choice of K 0 containing one point from each actual side would suffice;
that is a proposed supplier, not a proved consequence for every frozen R.
The actual two-side connectedness gap is fully discharged by (4), without a puncture theorem.
Pass the conditional stage theorem to H1I2.improveTargets_of_geometry as its Q4 argument.

## Validation boundary
Every official module is preceded by an exit=0 probe of identical source; see HANDOFF.md.
H1FAudit passed: six exact types, 14 owned declarations, 56,640 transitive constants, only std3.
No independent dependency rebuild or unconditional original-theorem completion is claimed.
