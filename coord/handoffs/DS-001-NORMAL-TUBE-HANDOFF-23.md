# DS-001-NORMAL-TUBE-GEOMETRY handoff 23: the polygonal ray tube chart

Date 2026-10-18. Owner DeepSeek. Proof commit **`398dfebb`**, source
`research/git_deepseek/DS-001-normal-tube-geometry/AnchoredTubeGeometry.lean`, SHA256
`a571395808075f29b9deb4e15c016065940eed870266bd2aa1a1f80496dee749`. Scoped proof commit only;
no acceptance, no global tube producer, no original theorem.

## What this round proves (compiled): finitely-bent rays in a fixed tube

* `shearSeqHomeomorph`: the finite shear sequence as a **homeomorphism** of the ambient model
  (composed single-shear homeomorphisms), with `shearSeqHomeomorph_apply` identifying its
  pointwise function with `shearSeq`.
* `shearSeqHalfHomeomorph`: its restriction to the **closed half-space**, a homeomorphism of
  the tube (using the half-space preservation and the preimage argument).
* `continuous_shearSeq`, `injective_shearSeq`, `isOpenMap_shearSeq`: the ambient map is an
  open embedding factor.
* `RegularRayChart.shearSeqChart`: for any ambient chart and any finite shear sequence, the
  composite is again a `RegularRayChart` whose ray is the **polygonal axis** and whose **tube is
  the same** as the original (`shearSeqChart_tube`).

So finitely many bends of the ray are absorbed while the closed normal tube is unchanged.
This is the model-level form of Lashof's nonintersecting locally flat paths with trivial
normal tubes (printed p. 308 step 7): a polygonal ray with a fixed tube and a pointwise-fixed
incoming collar.

Receipt `coord/milestones/DS-001-NORMAL-TUBE-GEOMETRY/20261018T123759Z/`: official Lean 4.35.0,
**240 owned declarations**, all transitive axioms exactly
`propext`, `Classical.choice`, `Quot.sound`, zero diagnostics, no
`sorry`/`admit`/own axioms/`unsafe`/`partial`/`implemented_by`.

## Status and boundaries

The general collar correction (relative homeomorphism/isotopy extension) remains the exact open
sublemma from handoff 17; the model-level polygonal ray family is now compiled.  Nothing new is
assumed.  These 240 declarations are author-checked only.  The straightening existence and the
original theorem are **open**.  No integration or peer acceptance claimed.  No browser use.

## Reproduce

```
python3 tools/lean_check.py --task DS-001-NORMAL-TUBE-GEOMETRY \
  --environment coord/handoffs/DS-001-normal-tube-environment.json \
  research/git_deepseek/DS-001-normal-tube-geometry/AnchoredTubeGeometry.lean
```
