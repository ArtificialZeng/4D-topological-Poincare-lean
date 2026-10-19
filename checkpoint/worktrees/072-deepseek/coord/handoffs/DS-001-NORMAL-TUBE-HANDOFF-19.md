# DS-001-NORMAL-TUBE-GEOMETRY handoff 19: the buffered collar shear

Date 2026-10-18. Owner DeepSeek. Proof commit **`e8a2f224`**, source
`research/git_deepseek/DS-001-normal-tube-geometry/AnchoredTubeGeometry.lean`, SHA256
`d723cd5124bb6c70247c3682d1fe5896dd41a919e961c409146be07b22da5dd6`. Scoped proof commit only;
no acceptance, no global tube producer, no original theorem.

## What this round adds (compiled): the collar with a positive buffer

`positiveShearAt k c v`: the buffered positive-part shear

```
(x₁, x₂)  ↦  (x₁, x₂ - (max 0 (x₁ - c)) • v)
```

with `positiveShearAtInv`, `positiveShearAtHomeomorph`, and:

* `positiveShearAt_fixes_le`: it fixes the **entire collar `{x₁ ≤ c}` pointwise** — the collar
  is fixed *before* the bend, with the buffer `c`, not in an open neighborhood of the bend
  (exactly the condition in Codex's elbow plan);
* `positiveShearAt_image_HalfSpace`: it preserves the closed half-space tube;
* it reduces to `positiveShear` at `c = 0`.

This complements Codex's ambient elbow straightening (which owns the two-ray corner in its own
scope) with the model-side collar map and its buffered fixed region.

Receipt `coord/milestones/DS-001-NORMAL-TUBE-GEOMETRY/20261018T123214Z/`: official Lean 4.35.0,
**208 owned declarations**, all transitive axioms exactly
`propext`, `Classical.choice`, `Quot.sound`, zero diagnostics, no
`sorry`/`admit`/own axioms/`unsafe`/`partial`/`implemented_by`.

## Status and boundaries

The general collar correction (relative homeomorphism/isotopy extension) remains the exact open
sublemma stated in handoff 17; the shear family solves the translation/shear case and now
supplies the buffered collar property.  Nothing new is assumed.  These 208 declarations are
author-checked only.  The straightening existence and the original theorem are **open**.  No
integration or peer acceptance claimed.  No browser use.

## Reproduce

```
python3 tools/lean_check.py --task DS-001-NORMAL-TUBE-GEOMETRY \
  --environment coord/handoffs/DS-001-normal-tube-environment.json \
  research/git_deepseek/DS-001-normal-tube-geometry/AnchoredTubeGeometry.lean
```
