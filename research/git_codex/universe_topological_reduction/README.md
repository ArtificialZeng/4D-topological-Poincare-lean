# Topological universe reduction for the exact original theorem

Contributor **Codex**. No old source, architecture, frozen receipt or percentage was changed.

`CompactChartedSmall.compactChartedSpace_small` proves the reusable general fact:

```lean
(H : Type v) (M : Type u)
[TopologicalSpace H] [TopologicalSpace M]
[ChartedSpace H M] [CompactSpace M] : Small.{v} M
```

Each genuine chart source injects into H. A finite open subcover of the original compact M yields a finite union of model-small chart sources covering M. This does not assume Hausdorffness, second countability, or dimension bounds. It is a potential independent Mathlib upstream lemma; no second manifold/Morse structure is introduced.

`ShrinkChartedTransfer` reuses Mathlib's real `Shrink.homeomorph`, `Homeomorph.chartedSpace` and `Homeomorph.toHomotopyEquiv` for the actual topology/atlas/homotopy transfer. Compactness and Hausdorffness are transported by that same homeomorphism.

`PoincareUniverseLift.poincare4d_of_type0` takes precisely an explicit function proving the original benchmark for `N : Type`, and yields the exact original statement for `M : Type u`. There is **no additional CompactSpace or Small hypothesis in its output**. Compactness is derived internally from the existing universe-polymorphic `Poincare4D.compactSpace_of_homotopyEquiv_sphere4` (canonical BasicTopology.lean:33). Full printed universe signatures are in the accepted Audit log. The Type0 proof is a function parameter, not an axiom or an assertion that it already exists.

`UniverseResidents` supplies a genuine high-universe ULift of the original standard 4-sphere with its transported E4 atlas, true Hausdorffness and sphere homotopy equivalence; its Type0 Shrink has a genuine homeomorphism from the original resident. Thus the interface is inhabited by original-hypothesis data, not a contradictory certificate.

## Verification and boundary

All four mathematical sources plus Audit were actually built using official Lean 4.35.0 with zero warnings in the reduced environment containing only this scope plus pinned Mathlib/reference/canonical build paths. All **13 owned declarations**, including the generated helper, use only propext, Classical.choice and Quot.sound. The gate also rejects owned axioms, unsafe, partial and implementedBy declarations. Accepted source hashes/receipts are in verification.json; failed intermediate attempts remain diagnostics only. Existing predecessor libraries were reused without a whole-repository rebuild.

This closes the universe-specification bridge. It does not itself supply the Type0 four-dimensional Poincare proof, smooth the original puncture, prove DET, construct Whitney disks/moves, or establish cancellation/product structure. It does not generalize every actual W/Morse realization record; the final exact theorem can instead apply the Type0 proof to the homeomorphic Shrink model and compose back. No public push.
