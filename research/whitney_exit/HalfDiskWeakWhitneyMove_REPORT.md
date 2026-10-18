# Actual half-disk clearing to a whole-source weak Whitney move

FINAL AUTHOR PASS. The single theorem `exists_halfDisk_weak_whitney_move` in `HalfDiskWeakWhitneyMove.lean` is a genuine constructor chain, starting from the original continuous filling and raw boundary bands. It does not take a clean disk, capture, Position, StartData, ExitData, BoundaryData or a desired next move as input.

The original input includes a Euclidean stationary map `f : ℂ → ℂ²`, smooth/proper/immersed/self-transverse with its explicit original normal data; a globally smooth σ agreeing with the original continuous δ on the actual half boundary; σ's boundary immersion/injectivity; and `PreClearingBandData` for f/σ. The extra moving-side inputs are precisely a continuous `m : X → ℂ²`, an actual open partial homeomorphism `b : X ⇄ ℂ`, the entire χ source formula, and a genuine shared open real interval. The moving source X is an arbitrary Hausdorff topological space; no smoothness or regularity of its resulting weak homotopy is asserted.

The proof actually invokes `exists_halfDisk_actual_clearing`. It retains the same close smooth auxiliary filling g, finite E, boundary parameter q, and cleared stationary map k. The compact proper regular chain of f to k preserves the entire inverse image of σ's full half-boundary image, every fiber over that image, and actual source germs there. Position of k in particular provides its properness/normal data.

The actual Unit family of parameterized disks has FamilyPosition: its no-triples condition is derived from the already proved absence of any interior k-intersection, not added as an assumption. The two formerly explicit source-shape inputs to `exists_boundaryData_and_move_of_family_clearing` are discharged by the actual whole unit-disk image equalities. Thus the existing transfer theorem really constructs the restricted stationary chart and BoundaryData, retaining

`D.disk z = g z.val` for every `z : Base D.η`, and `range D.patch ⊆ b.source`.

It then produces a continuous whole-X homotopy G with compact support inside that actual patch, initial map m, and stable final time, with the exact full-source intersection statement

`G (1,x) ∈ range k ↔ x ∉ range D.patch ∧ m x ∈ range k`.

The output explicitly retains g's global smoothness, closed-half-disk immersion and arbitrary C0 closeness, its prescribed open boundary germ, finite E, full interior/boundary image formulas, and k's actual Position, clearing, HomotopyRel, regular-step chain and complete boundary-fiber/germ agreement. It does not assert a full arbitrary-manifold Whitney theorem, an ambient isotopy, or the original Poincaré endpoint.

## Verification

- Official Lean 4.35.0 direct whole-source compile session 93830: zero diagnostics.
- Final isolated fresh whole-source/all1 gate session 57891: FINAL PASS; zero source diagnostics, only standard three axioms.
- Frozen SHA `32bcd6b0c0f90eb11b783e2f87bdeb1d9e235753499b5f81b2dce4442422d3ed`.
- 44 explicit source/object/config hashes unchanged. The new source has no normal-object fallback; compiled sibling prerequisites, independently checked clearing transfer and the frozen six-source filling caches are explicitly reused. This is author verification, not independent review or a recursive dependency-object rebuild.
- Final evidence: `half-disk-weak-move-evidence/verification.json`; freeze: `HalfDiskWeakWhitneyMove-source-freeze.json`.
- An initial checker template imported the old Position module at the query stage. That query correctly failed. The whole source had already compiled without diagnostics. The failed evidence and old checker are preserved in `half-disk-weak-move-evidence_initial_wrong_import`; the corrected final gate was rerun from empty output. No Lean proof was changed during this correction.

Independent five-source semantic/fresh review is assigned to supported_avoidance. Earlier frozen, canonical and reference sources remain unchanged.
