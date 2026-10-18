# DS-001-NORMAL-TUBE-GEOMETRY handoff 20: the elbow transition (shear preserves the tube)

Date 2026-10-18. Owner DeepSeek. Proof commit **`ec92d203`**, source
`research/git_deepseek/DS-001-normal-tube-geometry/AnchoredTubeGeometry.lean`, SHA256
`fe75a336601f357c859d0fd11ebcaf191c91639010d984da9aad17e1d8509436`. Scoped proof commit only;
no acceptance, no global tube producer, no original theorem.

## What this round proves (compiled): the model-side elbow transition

`positiveShearAt_preserves_tube`: for an ambient chart `r : RegularRayChart M k` and the
buffered shear `positiveShearAt k c v`,

* the precomposed map `r.F ∘ positiveShearAt k c v` is still an **open embedding**, and
* it has the **same tube** `r.tube` (the shear permutes the closed half-space),

while the axis is sheared: the collar `{x₁ ≤ c}` is fixed pointwise and the outgoing axis is
tilted by `-v`.  This is the concrete **transition mechanism**: two charts along the same tube
whose axes differ by a shear, with a pointwise-fixed collar before the bend.  It is the
model-side counterpart of Codex's ambient elbow straightening (their scope owns the two-ray
corner), and it is a real geometric construction, not another consumer wrapper.

Receipt `coord/milestones/DS-001-NORMAL-TUBE-GEOMETRY/20261018T123316Z/`: official Lean 4.35.0,
**209 owned declarations**, all transitive axioms exactly
`propext`, `Classical.choice`, `Quot.sound`, zero diagnostics, no
`sorry`/`admit`/own axioms/`unsafe`/`partial`/`implemented_by`.

## Status and boundaries

The general collar correction (relative homeomorphism/isotopy extension) remains the exact open
sublemma from handoff 17; the shear family now supplies the model-side transition map, the
buffered collar, and the tube-preservation property.  Nothing new is assumed.  These 209
declarations are author-checked only.  The straightening existence and the original theorem are
**open**.  No integration or peer acceptance claimed.  No browser use.

## Reproduce

```
python3 tools/lean_check.py --task DS-001-NORMAL-TUBE-GEOMETRY \
  --environment coord/handoffs/DS-001-normal-tube-environment.json \
  research/git_deepseek/DS-001-normal-tube-geometry/AnchoredTubeGeometry.lean
```
