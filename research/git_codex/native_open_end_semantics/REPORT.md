# Native open-end cancellation assembly semantics review

Status: **PASS for the bounded assembly interfaces**, with the supplier-independence exclusion below. No concrete missing premise was found. This is not acceptance of the full Freedman theorem.

## Scope and independence

The reviewer is independent of the author of `NativeCancelEndNeighborhood` and `NativeOpenEndPair`, but authored the imported `Poincare4D.NativeCancelEndTubeNeighborhood` compact-time projection supplier. This review consumes that supplier's compiled contract; it does **not** independently re-certify its proof. The assembly, chosen-transit identities, unit integration, bad-set and actual consumer were reviewed at source level. No compiler rerun, whole-library rebuild, declaration census or repeated gate was performed.

`REVIEW.json` pins every reviewed source and the actual existing author receipts. Current target, assembly, raw-pair producer and exact consumer have source-matching exit-0 receipts. The current consumer is `NativeCancelEndNeighborhoodConsumer-002`; the historical `-001` import-name failure is preserved, not suppressed or mistaken for a remaining mathematical defect. The author's current audit receipt is also exit 0 and reports the standard axioms `propext`, `Classical.choice`, `Quot.sound`. This observation is not a new independent transitive gate.

## Interface results

| Interface | Result | Concrete evidence and meaning |
|---|---|---|
| Original native input binder | PASS | The quantified input prefix of `NativeCancelModificationTargets.nativeCancelModificationTarget` and `NativeCancelEndNeighborhoodTargets.nativeCancelEndNeighborhoodTarget`, through the given-flow integral-curve premise and before `∃ g'`, is byte-for-byte identical. The output is strengthened with an open neighborhood; no successful-end-collar input is added. |
| Same actual space/function/data/flow | PASS | `NativeCancelChosenTransit.nativeChosenTransitTarget_holds` constructs `SourceData` and `Transit` on the original `CappedCylinder U`; `T.cancellationField = k.field` and `T.cancellationFlow = Φ` are supplied by literal construction (`rfl`). D, F, g and the original canonical k remain unchanged. |
| Closed interior bad set | PASS | `NativeCancelInteriorBadSet.badSet k` is the actual `(k.carrier ∪ D.closedSmallBall p hp) ∪ D.closedSmallBall q hq`. Compactness, closedness, inclusion in the actual interior, disjointness from physical ends and unit derivative outside it are proved suppliers, not successful-trajectory hypotheses. Both full small balls are excluded. |
| Same supplied flow preserves ends | PASS | `NativeCancelPhysicalEnds.given_flow_physical_ends_iff` uses old-flow end invariance, field equality on actual physical ends and native uniqueness. The assembly derives `MapsTo (Φ t) S S`, rather than asking the raw caller for it. |
| A genuinely open neighborhood of the entire end union | PASS (assembly use) | Put `S = range(bottom U) ∪ range(top U)`, `A = badSet k`. The compact-time supplier returns `IsOpen O`, `S ⊆ O`, and avoidance for every `y ∈ O` and `t ∈ [-L,L]`. Thus the result is stronger than pointwise equality on S. S may be noncompact; no compactness of S or single global positive metric distance is assumed. The supplier's own proof is excluded from independent certification here. |
| Correct finite time radius | PASS | L is exactly `b-a`, nonnegative because actual `SourceData.lt` is derived from the original strip. `NativeAvoidingTransit.lower_hit_le_strip_width`/`upper_hit_le_strip_width` use actual first-hit strictness plus actual opposite-end trapping. If a chosen hit exceeds L, the trajectory stays in the strip for that L and unit integration gives respectively `g(Φ L x)=g x-L≤a` or `g(Φ(-L) x)=g x+L≥b`, contradicting strict pre-hit height. This does not assume the desired bounded hit as input. |
| Exact equality of calibrated cancellation | PASS | `chosen_times_of_finite_avoidance` obtains lower/upper times `g x-a` and `b-g x`. `calibrated_eq_of_finite_avoidance` then uses the existing inverse-profile definition of calibrated T, not an unjustified claim that endpoint values alone fix the function. Outside the open strip existing ModifiedWithin equality applies. The same hflow transports neighborhood avoidance to T. |
| High-level raw-pair producer | PASS | `NativeOpenEndPair.nativeOpenEndPairTarget_holds` derives the canonical cone, NativeGood constants and a canonical field flow from the existing `RawCancelPair` and smoothness, then invokes the new assembly. These output objects are not new raw success certificates. Existing raw pair geometry (`data.good`, chart/gap, D/F) remains an honest input. |
| Exact existing OriginalMorseData supplier request | PASS | `NativeCancelEndNeighborhoodConsumers.exact_original_morse_single_pair_request` has precisely `CancelOriginalMorse.singlePairOpenEndTarget (U:=U) (g:=g)` and is proved directly by `NativeOpenEndPair.nativeOpenEndPairTarget_holds`. This consumer is a namespace definition, not a structure member named `OriginalMorseData.singlePairOpenEndTarget`. |

## Exact public declarations consumed

All native declarations below are under `Poincare4D.NativeRelativeCriticalSwap` unless a full namespace is written:

- `NativeCancelEndNeighborhoodTargets.nativeCancelEndNeighborhoodTarget`
- `NativeCancelEndNeighborhood.nativeCancelEndNeighborhoodTarget_holds`
- `NativeOpenEndPair.nativeOpenEndPairTarget`
- `NativeOpenEndPair.nativeOpenEndPairTarget_holds`
- `NativeCancelChosenTransit.nativeChosenTransitTarget_holds`
- `NativeCancelInteriorBadSet.isClosed_badSet`, `.badSet_disjoint_ends`, `.dfV_eq_neg_one_of_notMem_badSet`
- `NativeCancelPhysicalEnds.given_flow_physical_ends_iff`
- `Poincare4D.NativeCancelEndTubeNeighborhood.compact_time_orbit_avoidance` (supplier independence exclusion)
- `Poincare4D.NativeAvoidingTransit.lower_hit_le_strip_width`, `.upper_hit_le_strip_width`, `.chosen_times_of_finite_avoidance`, `.calibrated_eq_of_finite_avoidance`
- `NativeCancelEndNeighborhoodConsumers.exact_original_morse_single_pair_request`
- `CancelOriginalMorse.singlePairOpenEndTarget`

Exact files and SHA-256 pins are in `REVIEW.json`; no upstream mathematical file was changed.

## OriginalMorseData meaning and honest limits

The actual `Poincare4D.CountableMorseSupplier.OriginalMorseData` in `ActualMorseInputs.lean` includes open bottom/top neighborhoods and equality with the old product formulas on them. The new open `EqOn` cancellation permits intersection with these **existing** product neighborhoods. It neither assumes a new collar nor constructs a new product on W. `CancelOriginalMorse.cancelOriginalMorseCoreTarget` explicitly asks for this single-pair supplier; the current exact consumer discharges that request.

This review does not construct the RawCancelPair family, establish global N/handle-selection obligations, Casson standardness, DET, Whitney disks/moves, W11 or the final product/recognition theorem. It does not independently certify all transitive supplier proofs or substitute for human expert semantic confirmation of the original topological Poincare theorem. No overall project completion percentage is changed by this review.
