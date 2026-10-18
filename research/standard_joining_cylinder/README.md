# Actual standard two-foot joining cylinder

Frozen source: `StandardJoiningCylinder.lean`; namespace `Poincare4D.StandardJoiningCylinder`. The complete official Lean 4.35.0 author gate is **PASS**, one source / **29** public declarations. Independent review is still required.

For any topological space `D`, the actual spaces and attachment maps are

```text
Cylinder D = I × D,
Feet D     = Bool × (I × D),
Ends D     = Bool × D,
endInclusion (b,w)   = (if b then 1 else 0,w),
footAttachment (b,w) = (b,(1,w)).
```

The two feet attach at their original **time-one** faces. Define `LongCylinder D = Icc (0:ℝ) 3 × D`. The representative maps are literal:

```text
tubeMap (t,w)          = (1+t,w),
feetMap (false,(s,w))  = (s,w),
feetMap (true,(s,w))   = (3-s,w).
```

Thus the right foot is reversed only in the interval direction; the full transverse parameter `w` is unchanged. Tube endpoints land at long coordinates `1` and `2`, with the same `w` on both gluing faces.

The source proves continuity of both attachments and both representative maps. `injective_tubeMap` recovers the interval coordinate and `w`; `injective_feetMap` recovers both the foot label and the complete foot parameter. Its cross-label cases use the separation between long intervals `[0,1]` and `[2,3]`. The exact theorem `tube_eq_feet_iff` proves **both directions**:

```text
tubeMap x = feetMap y
  ↔ ∃ a : Ends D, endInclusion a = x ∧ footAttachment a = y.
```

This classifies all representative coincidences, including every endpoint and every transverse parameter. `surjective_representative` covers the whole target explicitly by its three interval parts. No inverse, desired quotient model, or gluing theorem is supplied as an assumption.

For `[CompactSpace D] [T2Space D]`, the actual continuous surjection from the compact sum of representatives to the Hausdorff long cylinder is proved to be a quotient map. The already verified reference `adjunctionHomeomorphOfFibers` then constructs

```lean
homeomorph D :
  AdjunctionSpace (endInclusion D) (footAttachment D) ≃ₜ
    Icc (0:ℝ) 3 × D
```

`homeomorph_tube`, `homeomorph_feet`, `homeomorph_leftFoot`, `homeomorph_rightFoot`, and their two full inverse branch statements preserve the literal original parameters. `D` need not be nonempty: the definitions, proofs, and final equivalence also cover the empty transverse space. No PL, ball-gluing, local-flatness, orientation, framing, or ambient-standardness assumption is used.

This batch proves exactly the long-cylinder model. It does not yet choose a normal disk `D`, identify the long cylinder with a Euclidean ball, compare the **actual** cut co-core endpoint markings with these standard upper faces, or prove that the actual dumbbell union is a ball. Those are separate consumers of these parameter-preserving formulas.

## Evidence and reproduction

```text
python3 research/standard_joining_cylinder/verify.py
```

The final author gate freshly compiled the whole source to `objects/StandardJoiningCylinder.olean` with empty diagnostics, then queried all **29** public declarations. Only `propext`, `Classical.choice`, and `Quot.sound` occur. There are no warnings, forbidden tokens, or unresolved imports. The actual header closure has **4,050** sources and **4,087** total source/configuration/manifest/checker hashes; all remained unchanged. Detailed commands, environment, logs, declarations, axiom audit, source hashes, and object hash are retained in `evidence/`, with the final PASS in `evidence/verification.json`.

Frozen source SHA-256: `5cdef717ffedaa3a9a3a9a7a610bcef20ef484658caa2383c864ba997fc2144e`. The reference helper source is unchanged, SHA-256 `ba019f36e15536f72e678a8ca8729fbe40ec1922e1bef508b532dfcf94a5c978`. The official compiler is Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. No canonical, reference, or configuration source was modified.
