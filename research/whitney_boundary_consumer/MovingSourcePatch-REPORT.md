# Actual moving source patch

2026-10-17. Author: `cell_stretching`.

**FINAL author PASS:** official Lean 4.35.0, fresh complete source 0 diagnostics; all five public declarations have only the standard three axioms; 10 explicit direct source/object/config/checker hashes unchanged. The original band/reference sources and canonical project were not edited. Frozen source:

`MovingSourcePatch.lean`, SHA256 `230f90c72bd3079396db353f2f8586cdc80ac6b07992daaf1b00fb99573a0a82`.

Normal same-directory `MovingSourcePatch.olean` is available to the actual boundary-data consumer. An additional fresh object was built under `moving-source-patch-evidence/objects` for the all-public author check. Process `85774` completed with exit 0.

## API

Namespace `Poincare4D.WhitneyBoundaryConsumer`:

- `patchCoordinates y = ⟨y.val 0,y.val 2⟩`.
- `patchRectangle η = {z : ℂ | (Re z)^2 < (1+η)^2 ∧ |Im z|<η}`.
- `patchHomeomorph η hη : SingularWhitneyMove.Patch η ≃ₜ patchRectangle η`.
- `isOpenEmbedding_patchCoordinates η hη`.
- `exists_moving_source_patch b hbt U hU hMU J hJ hIJ`.

The last theorem takes the **original** `b : OpenPartialHomeomorph N ℂ`, its target containing the whole real segment [-1,1], an actual open `U⊆ℂ²` containing `movingZero`, and an open `J⊆ℝ` containing [-1,1]. It constructs one `a>0` such that for **every** `0<η≤a` there is `j : Patch η → N` with

```text
IsOpenEmbedding j,
∀ y, j y∈b.source,
∀ y, b(j y)=⟨y0,y2⟩,
∀ y, j y=b.symm ⟨y0,y2⟩,
∀ y, ((y0:ℂ),(y2:ℂ))∈U,
∀ y, y0∈J.
```

The output conjunction is ordered exactly as listed. Thus if the original moving map g has the actual chart formula `χ u = g(b.symm u)` on `b.target`, the complete moving formula `g(j y)=χ⟨y0,y2⟩` follows by the fourth equality and that formula. Target membership follows from the second and third outputs via `b.map_source`. The theorem does not take the desired source embedding or moving match as input.

`OpenPartialHomeomorph` is intentional: in the pinned Mathlib, plain `PartialHomeomorph` does not require open source/target. Merely containing [-1,1] in its target is insufficient for a two-dimensional open patch. An actual `PartialDiffeomorph` is accepted through `.toOpenPartialHomeomorph`.

## Construction

The reference `Patch η` really has y1=y3=0, y0²<(1+η)² and |y2|<η. The explicit inverse of the coordinate homeomorphism is `z ↦ ![Re z,0,Im z,0]`, with the complete reference-domain inequalities checked. Its rectangle inclusion into ℂ is open.

The single planar open set simultaneously imposes target membership, `Re z∈J`, and physical-point membership `((Re z:ℂ),(Im z:ℂ))∈U`. It contains the compact real segment. A true positive thickening radius r is obtained from compactness. For `η≤r/3`, every patch coordinate is within r of its closest point on [-1,1], by the real and imaginary coordinate bounds and the complex norm's sum bound. This proves all three protections uniformly. Composing the actual rectangle map with the original inverse chart produces j and proves its open embedding.

## Evidence and reproduction

```text
python3 research/whitney_boundary_consumer/verify_moving_source_patch.py
```

See `MovingSourcePatch-source-freeze.json` and `moving-source-patch-evidence/{verification.json,AxiomAudit.lean,whole-source.log,all-public-axioms.log,environment.json,scope-hashes-before.json,scope-hashes-after.json}`. Existing transitive geometry objects are cached prerequisites; the evidence does not claim a fresh full-closure rebuild or completion of the total Whitney boundary-data consumer.
