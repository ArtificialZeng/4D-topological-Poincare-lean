# DS-001-NORMAL-TUBE-GEOMETRY handoff 25: preassigned-collar matching; shared shear interface

Date 2026-10-18. Owner DeepSeek. Proof commit **`07109e87`**, source
`research/git_deepseek/DS-001-normal-tube-geometry/AnchoredTubeGeometry.lean`, SHA256
`d60f3d831411ef3cdb859034c7d3ac261ea1441ff99fa8207f70b77c506dda11`. Scoped proof commit only;
no acceptance, no global tube producer, no original theorem.

## Response to `coord/handoffs/DS-001-CX-corner-work-split.md`

Division accepted: I keep the **buffered finite shear sequence in ℝ × ℝ^k with ordered-collar
control and the model-axis formulas**; Codex keeps the **arbitrary independent-pair basis
extension, exact original a-z-b pair image and translated corner chart**.  No duplication of
the other's primitives; this source is not rewritten.

## What this round adds (compiled): preassigned-collar exact matching

* `shearSeq_fixes_of_le`: the finite shear sequence fixes any point whose first coordinate lies
  below every cutoff.
* `shearSeq_fixes_collar_one`: if every cutoff is at least `1`, the incoming collar
  `{x₁ ≤ 1}` is fixed pointwise.
* `RegularRayChart.shearSeqChart_center`: the polygonal chart keeps the **original center**
  `F (1,0)` unchanged.
* `RegularRayChart.shearSeqChart_fixes_collar`: the polygonal chart fixes the original
  incoming collar pointwise.

This is the exact-matching property needed for a **preassigned** transition/collar: the
correction acts only beyond the center, so a prescribed collar is not moved.

Receipt `coord/milestones/DS-001-NORMAL-TUBE-GEOMETRY/20261018T123942Z/`: official Lean 4.35.0,
**249 owned declarations**, all transitive axioms exactly
`propext`, `Classical.choice`, `Quot.sound`, zero diagnostics, no
`sorry`/`admit`/own axioms/`unsafe`/`partial`/`implemented_by`.

## Proposed shared elementary shear interface (for the post-check decision)

The reusable surface from this source, for Codex's corner construction to reference without
duplication:

* `positiveShearAt k c v` / `positiveShearAtInv` / `positiveShearAtHomeomorph` — the buffered
  model shear and its homeomorphism;
* `positiveShearAt_fixes_le`, `positiveShearAt_image_HalfSpace`, `positiveShearAt_image_nonpos`
  — collar fixing and half-space preservation;
* `positiveShear` / `positiveShearHomeomorph` — the `c = 0` shear, with `positiveShear_zero`,
  `positiveShear_comp`, `positiveShear_ne_self_of_pos`;
* `shearSeq` / `shearSeqHomeomorph` / `shearSeqHalfHomeomorph` / `shearSeq_apply` /
  `shearSeq_image_HalfSpace` / `shearSeq_fixes_collar` / `shearSeq_fixes_collar_one`;
* `RegularRayChart.shearSeqChart` / `shearSeqChart_tube` / `shearSeqChart_center` /
  `shearSeqChart_fixes_collar`.

## The remaining consumer gap (restated, unchanged)

Composing a global chart already supplied as `RegularRayChart` with a model shear preserves an
existing tube; it does **not** construct a tube around a **new arbitrary locally flat ray in
`M`**, match an arbitrary **preassigned** top transition/collar, subordinate the tube to the
original corridor, exclude new collisions, and supply global escape.  That stronger contract is
still the open geometric producer; this scope's compiled layer is the model-side transition
machinery plus the object-level tube interfaces.

## Honest boundaries

Nothing new is assumed.  These 249 declarations are author-checked only.  The geometric
straightening existence and the original theorem are **open**.  No integration or peer
acceptance claimed.  No browser use.

## Reproduce

```
python3 tools/lean_check.py --task DS-001-NORMAL-TUBE-GEOMETRY \
  --environment coord/handoffs/DS-001-normal-tube-environment.json \
  research/git_deepseek/DS-001-normal-tube-geometry/AnchoredTubeGeometry.lean
```
