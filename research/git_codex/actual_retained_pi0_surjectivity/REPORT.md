# Actual retained physical component-map surjectivity — reuse adapter

Task CX-ACTUAL-RETAINED-PI0-SURJECTIVITY. Author Codex. Status author compiled, frozen for root Git. No Git/Engine or old-source changes.

## Preflight: the geometric statement was ALREADY proved

`Poincare4D.ActualClosedCompactComponentDeletion.retained_component_meets_both_ends`, at `research/git_codex/actual_closed_compact_component_deletion/ActualClosedCompactComponentDeletion.lean:69`, takes ONLY original R,n and an actual retained point x and returns:

(∃p:P, bottom p ∈ connectedComponentIn (retainedSet R n) x) ∧
(∃q:U, top q ∈ connectedComponentIn (retainedSet R n) x).

This is the complete same-stage BOTH-END geometric producer needed for surjectivity. Its actual proof rewrites by `retained_component_eq`, consumes `original_noncompact_closed_tail_meets_both_ends`, and goes through the original instant-push closed/open component correspondence and the SAME original compact filled hull. Surviving filled-hull components and the actual proper-control trajectories supply actual both-end points. Compact holes are not ignored and no ends-surjectivity certificate is assumed.

Thus this packet is ONLY a quotient/API adapter to already-proved geometry. It must NOT be counted as a new deep geometric construction, new end-control proof, or evidence of a further percentage of the original theorem being completed. Root was notified of this reuse before writing the adapter.

## Exact new public API

Namespace `Poincare4D.ActualRetainedPi0Surjectivity`:

* `original_bottom_component_map_surjective (R) (n)`: Function.Surjective (ActualPhysicalForestConnectivity.physicalComponentToW R (bottom U) n).
* `original_top_component_map_surjective (R) (n)`: the exact U-valued top counterpart.

The source of each map is ConnectedComponents of the actual physicalTrace R physicalEnd n, and the target is ConnectedComponents of the SAME actual retainedSet R n. No finite-components, local path topology, deep-stage or new ends hypothesis is added.

For an arbitrary target class, take an actual representative x; apply the existing actual both-end producer; get an actual physical retained point from connectedComponentIn_subset; then connectedComponentIn_eq_image and ConnectedComponents.coe_eq_coe' give the exact quotient-map equality. The top proof never changes U to P.

## Validation / source boundary

Official Lean 4.35.0 ActualRetainedPi0Surjectivity-001: exit 0, empty log. ONE Audit-001 covers ALL2 owned declarations, both transitive axiom sets contained in propext/Classical.choice/Quot.sound, and rejects owned axioms/unsafe/partial/implementedBy; two additional actual #print axioms outputs. No unchanged dependency was recompiled.

The exact natural-map predecessor is 0ac3f3b9691bdc94baa3f5ab13b61e0741d3ee1a. Existing geometric producer remains untouched at its existing source path and dependency chain.

Freedman (1982), §10 printed p.441, second improvement states surjectivity after removing compact components. This packet only exposes the corresponding ALREADY-proved project mathematics as the precise natural component-map API. It does not construct a finite augmentation, repeat endpoint/forest selection, or prove reverse/global pi0, cofinal back-and-forth exchange, DET/product/Poincare. Root owns the new actual A_n/pro-kernel construction; DS150 owns the same-G finite-family adaptation.
