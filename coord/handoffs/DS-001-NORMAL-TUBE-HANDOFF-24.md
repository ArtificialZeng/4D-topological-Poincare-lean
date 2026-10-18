# DS-001-NORMAL-TUBE-GEOMETRY handoff 24: the bent-ray end-to-end model instance

Date 2026-10-18. Owner DeepSeek. Proof commit **`415152ed`**, source
`research/git_deepseek/DS-001-normal-tube-geometry/AnchoredTubeGeometry.lean`, SHA256
`30f7ec78b8752c313b40bc3b253a102cc466d1163a76365ee959e35a24c613f9`. Scoped proof commit only;
no acceptance, no global tube producer, no original theorem.

## What this round proves (compiled): the chain handles genuinely bent rays

* `modelBentRayChart` (for `k ≥ 1`): the model chart composed with a two-bend shear sequence —
  a `RegularRayChart` with the **same half-space tube** but a genuinely polygonal ray.
* `modelBentRayChart_tube`: its tube is the closed half-space.
* `modelBentRayStraighteningExists`: the reserved hypothesis holds for the bent ray.
* `modelBentRayTubeChartFamily`: the conditional producer applies end-to-end to the bent ray,
  yielding a `RayTubeChartFamily` with its tube inside the (universal) corridor.

Together with the straight-axis instance of handoff 16, this shows the compiled chain is
non-vacuous for **both straight and bent** rays, not only for the trivial axis case.

Receipt `coord/milestones/DS-001-NORMAL-TUBE-GEOMETRY/20261018T123851Z/`: official Lean 4.35.0,
**245 owned declarations**, all transitive axioms exactly
`propext`, `Classical.choice`, `Quot.sound`, zero diagnostics, no
`sorry`/`admit`/own axioms/`unsafe`/`partial`/`implemented_by`.

## Status and boundaries

The general collar correction (relative homeomorphism/isotopy extension) remains the exact open
sublemma from handoff 17.  Nothing new is assumed.  These 245 declarations are author-checked
only.  The straightening existence in the general manifold case and the original theorem are
**open**.  No integration or peer acceptance claimed.  No browser use.

## Reproduce

```
python3 tools/lean_check.py --task DS-001-NORMAL-TUBE-GEOMETRY \
  --environment coord/handoffs/DS-001-normal-tube-environment.json \
  research/git_deepseek/DS-001-normal-tube-geometry/AnchoredTubeGeometry.lean
```
