# Handoff — controlled original end pairs fixing g ≤ c − A.b

Task: CONTROLLED-DEEP-PAIR-SCALE. Owner: Codex. Status: SUBMITTED, author compiled; root may consume immediately under the fast-lane policy.

Proof commit: `bf7b597f2db6b4f04d95b4841b375d5b8e395cf7`. Branch: `agent/codex`.

## Actual achievement

`ControlledCompactScales` constructs the original three-stratum collar scales with `depth := min old.depth A.b` and unchanged L. Original support, original chart/base and original physical extent bounds are proved, not supplied as new hypotheses.

`ControlledEndModelPair`, `ControlledNativeEndPair` and `ControlledGlobalDeepPair` instantiate actual original bottom/top model, physical and native range transports at these new scales. These are new maps. No theorem about an old map was silently strengthened and no old source was edited.

Import `ControlledGlobalDeepPair`; namespace `Poincare4D.ControlledDeepPairScale`.

Exact end consumers:

* `controlledBottomGlobalPairHomeomorph A p` and `controlledTopGlobalPairHomeomorph A p`: original lower quarter-cut union the entire original cut half-cell, to the actual global normalized H₀ sublevel in the same native region.
* `controlledBottomGlobalPair_deep_fixed` / top: for every source point, `g x ≤ c − A.b` implies output equals x.
* `controlledBottomGlobalPair_symm_deep_fixed` / top: same literal original g threshold on arbitrary target points.
* `controlledBottomGlobalPair_end_iff`, `controlledBottomGlobalPair_top_iff` and top analogues: both original physical ends preserved. The four `*_symm_*_iff` give inverse statements.
* `controlledBottomGlobalPair_outer_fixed` / top: exact identity at the old physical R₂ seam.

The genuine numerical proof uses α=3b/4, clipped depth≤b, r²+δ=3b/10 and original cut δ=b/4. `bottom_native_original_value` / top transport the estimate to the original g. Whole original cell/source/target sets are unchanged independently of auxiliary depth.

## Validation

Official Lean: Lean (version 4.35.0, arm64-apple-darwin24.6.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release).

Four mathematical modules and Audit compile exit 0, zero warnings. All **82 owned declarations**, including private/generated, pass transitive std3 audit; no owned axiom, unsafe, partial or implementedBy declaration. Exact types and key `#print axioms` are in `build/Audit-001.log` and `all-owned-axioms.txt`; final source hashes and successful command receipts in `verification.json`.

## Next real consumer / unproved scope

Rebuild an actual controlled interior zero-face pair from `controlledCompactCollarScales A`, then a genuinely new finite three-stratum pasting. Only after replacing each local map may one prove the pasted map fixes g≤c−b; this result says nothing new about the old `allStrataPastingHomeomorph` definition. Compose the new pasted map with the existing actual deep-relative ambient transport (`63d5905a8f2d58f30cc6ab85fa1dd4fcdc991d70`) for a relative one-critical-value attachment.

This is not an iterated proper handle decomposition, handle cancellation, product theorem, DET, smoothing or complete topological Poincaré proof. No percentage of total mathematical work is inferred from these local proofs.
