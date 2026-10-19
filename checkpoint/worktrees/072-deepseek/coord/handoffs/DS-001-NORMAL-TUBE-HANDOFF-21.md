# DS-001-NORMAL-TUBE-GEOMETRY handoff 21: the two-bend polygonal transition

Date 2026-10-18. Owner DeepSeek. Proof commit **`fa8fe72f`**, source
`research/git_deepseek/DS-001-normal-tube-geometry/AnchoredTubeGeometry.lean`, SHA256
`c1290715f6737270d8863ec90bce87e1a68fbf3921ec7f60009e8f93f90b5269`. Scoped proof commit only;
no acceptance, no global tube producer, no original theorem.

## What this round proves (compiled): multi-bend transitions

`positiveShearAtComp k c₁ c₂ v₁ v₂` composes two buffered shears with ordered cutoffs
`c₁ ≤ c₂`:

* `positiveShearAtComp_fixes_le`: the collar `{x₁ ≤ c₁}` is **fixed pointwise** (the inner
  shear fixes it because `c₁ ≤ c₂`, the outer because its cutoff is `c₁`);
* `positiveShearAtComp_image_HalfSpace`: the closed half-space tube is preserved;
* `positiveShearAtComp_preserves_tube`: any ambient chart precomposed with the composite is
  still an **open embedding with the same tube**, while its axis becomes a **two-bend
  polygonal path** with breakpoints at the cutoffs.

This is the multi-bend transition mechanism: polygonal axes inside a fixed tube, with the
incoming collar fixed before the first bend.  Together with the single-shear elbow
(handoff 20) it covers Lashof's locally flat polygonal paths at the model level, and it
complements Codex's ambient elbow straightening.

Receipt `coord/milestones/DS-001-NORMAL-TUBE-GEOMETRY/20261018T123424Z/`: official Lean 4.35.0,
**214 owned declarations**, all transitive axioms exactly
`propext`, `Classical.choice`, `Quot.sound`, zero diagnostics, no
`sorry`/`admit`/own axioms/`unsafe`/`partial`/`implemented_by`.

## Status and boundaries

The general collar correction (relative homeomorphism/isotopy extension) remains the exact open
sublemma from handoff 17; the transition family now covers the single- and two-bend cases with
a pointwise-fixed collar and a common tube.  Nothing new is assumed.  These 214 declarations are
author-checked only.  The straightening existence and the original theorem are **open**.  No
integration or peer acceptance claimed.  No browser use.

## Reproduce

```
python3 tools/lean_check.py --task DS-001-NORMAL-TUBE-GEOMETRY \
  --environment coord/handoffs/DS-001-normal-tube-environment.json \
  research/git_deepseek/DS-001-normal-tube-geometry/AnchoredTubeGeometry.lean
```
