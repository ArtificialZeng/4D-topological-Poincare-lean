# CX-CONNELLY-SINGLE-PATCH-EXTENSION — author verified

## Actual proved single-patch theorem

`singlePatchHomeomorph` is a genuine homeomorphism

`expandedRegion e a ≃ₜ expandedRegion e (fun b => ConnellyFiberPush.lowered (a b) (l b))`.

Inputs are the actual local data: closed embedding `e : C(B,X)`, closed K, actual closed collar embedding `h : C(K×I,X)` with `h(k,0)=e k` and `h q∈range e ↔q.time=0`; an open U⊆K whose actual `h(U×[0,1))` image is open in X; continuous height/cutoff functions a∈[-1,0], l∈[0,1] with l=0 outside U. No local replacement homeomorphism, desired image formula, seam fixation or outside-agreement certificate is an input.

The map uses the same literal H already constructed in the existing MappingCylinder: on `range H` it conjugates the proved affine fibre stretch via actual epigraph coordinates; outside `range H` it is the literal ambient identity. Its inverse identities and continuity are inherited from the existing **single-region** `ClosedRegionPairPasting`, after supplying both actual gluing conditions by proof. No new quotient or duplicate pasting machinery was introduced.

`singlePatchHomeomorph_graphPoint` proves the essential identity over **every same original base b**: the original `graphPoint e a ha b` is sent to `graphPoint e lowered ... b`. It is not merely a homeomorphism onto a region with an unrelated boundary parametrization.

`singlePatchHomeomorph_marked_iff` proves preservation of every actual retract-marked subset when the original h-fibres have the true physical setwise law. The marker is the existing `mappingCylinderRetract e` preimage. `singlePatchHomeomorph_outside` gives exact fixation outside `range H`; the stronger `_outside_interior` also fixes the whole actual seam.

## Actual construction and obligations discharged

1. `signedCoordinates` derives the signed [-1,1] bound internally from the genuine epigraph inequality and original a bounds. Its map to `K×SignedInterval` is an embedding.
2. `epigraphMap` is the actual H composed with that signed inclusion. The independently proved actual `adjoined_mem_expandedRegion_iff` computes its exact range as `expandedRegion e a ∩ range H`. Thus `epigraphRegionHomeomorph` is a true range homeomorphism; there is no desired image premise.
3. `localRegionHomeomorph` is old coordinate inverse → the existing explicit `epigraphHomeomorph` → new actual coordinate map. Base coordinates are unchanged and both inverse/continuity properties are genuine.
4. The original open h-patch gives an actual open H-patch inside `interior (range H)`. Therefore a seam point must have cutoff0 or top clock1; the actual affine stretch is the identity in both cases. This proves seam fixation internally.
5. Lowering is monotone. A point newly in the expanded region has a genuinely changed cylinder base; cutoff support puts that base in U, and its negative H-coordinate lies in the actual open H-patch. Thus new/old region membership agrees outside the interior of `range H`. This is a proved fact, not an input.
6. The supplied closed H range, actual local homeomorphism, proved seam fixation and proved outside agreement instantiate the old single-region pasting theorem.
7. At an actual graph point over K, the old height is sent by the explicit affine formula to the lowered height, and the actual H graph law identifies both with the original graph points. Outside K the cutoff is zero and both graphs agree. Physical markers follow from the same base-preserving H fibres on the local range and identity outside it.

## API and files

Namespace `Poincare4D.ConnellySinglePatchExtension`; final import `ConnellyPatchGraphAndMarkers`.

- `ConnellyPatchCoordinates`: actual signed inclusion and actual H epigraph embedding.
- `ConnellyPatchSeam`: genuine open-patch/interior relation, seam dichotomy and fixed stretch, actual outside region agreement.
- `ConnellyPatchLocalHomeomorph`: exact epigraph range, actual coordinate homeomorphism and literal local affine replacement.
- `ConnellySinglePatchExtension`: internally discharged seam, actual global single-patch homeomorphism, on-range and exact outside laws.
- `ConnellyPatchGraphAndMarkers`: local/global actual marker equivalence and essential same-base boundary graph identity.

The main homeomorphism and its on/outside laws take U/hU/hUK/hopen **before** a/l/continuities/bounds/support. The final graph/marker theorems follow their source section order: a/l/continuities/bounds **before** U/hU/hUK/hopen/support, then the base or marker arguments. Preserve these explicit argument orders or use named arguments in consumers.

## Validation, provenance and bounded compiler repair

Official Lean4.35.0 final primary receipts: 001/003/003/001/003. The first four logs are empty; the last has one unused simp-argument lint. Exactly one final `Audit-001` verifies every owned declaration and transitive axiom set: ALL28, module counts 5/4/9/6/4, all within `propext/Classical.choice/Quot.sound`, and no owned axiom, unsafe, partial or implementedBy. Fourteen explicit critical `#print axioms` queries pass. One compiler-generated on-demand `graphPoint.eq_1` belongs to the final module; it is not counted as a newly proved mathematical theorem.

Dependencies and original definitions were never edited or recompiled. The early final-module attempt was stopped at the exact owned compiler PID after excessive unfolding; a bounded diagnostic located a calc argument `_` at the source graph point. Replacing it with the explicitly typed **same** old graph point made the unchanged mathematical claim compile within the smaller 400000-heartbeat source bound. Failed receipts are preserved locally; only the final successful receipts are in the host allowlist. This was an elaboration repair, not a premise or theorem change.

Fixed dependencies: fibre formula502e8356; actual h supplier5f42f977; literal H1c92651d; actual expanded regions/H-region/graph APIa0c0c996. Existing closed-region pair-pasting objects were reused directly and their source hash is recorded in environment metadata.

## Scope

This closes one actual Connelly patch extension, including the original-boundary graph and marker laws. Finite dependent composition and support helper belong to `connelly_finite_push_assembly`; this packet does not duplicate them. No global finite-cover collar theorem, `IsBicollared`, smooth rounding, relative handle exchange, global π₀ isomorphism, DET, product structure or original Poincaré theorem is claimed. No Git/index/Engine or other-scope mutation was performed.
