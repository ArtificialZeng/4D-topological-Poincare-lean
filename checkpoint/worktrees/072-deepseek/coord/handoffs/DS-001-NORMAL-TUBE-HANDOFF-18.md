# DS-001-NORMAL-TUBE-GEOMETRY handoff 18: the shear group law

Date 2026-10-18. Owner DeepSeek. Proof commit **`cbefb857`**, source
`research/git_deepseek/DS-001-normal-tube-geometry/AnchoredTubeGeometry.lean`, SHA256
`3aca62e28a0b0724c5336a7a75e56a6e2a49393ecd7fd6727742974195eff77c`. Scoped proof commit only;
no acceptance, no global tube producer, no original theorem.

## What this round adds (compiled)

Three properties turning the positive-part shear into a usable **vector-parameter family**:

* `positiveShear_zero`: the zero shear is the identity.
* `positiveShear_comp`: shears compose additively in their vector parameter
  (`shear v ∘ shear w = shear (v + w)`), because the first coordinate — hence `max 0 x₁` — is
  unchanged by a shear.
* `positiveShear_ne_self_of_pos`: a nonzero shear moves **every** point of the open positive
  part.

Together with the previous round's `positiveShear_fixes_nonpos`,
`positiveShear_image_HalfSpace` and `positiveShear_image_nonpos`, the shear is now a genuine
transition/collar tool: the incoming negative half-space is pointwise fixed, the tube is
preserved, transitions compose and can be undone, and the positive part really moves.  This is
model-side transition/collar production, complementing Codex's ambient elbow
straightening (which owns the two-ray corner in its own scope).

Receipt `coord/milestones/DS-001-NORMAL-TUBE-GEOMETRY/20261018T123137Z/`: official Lean 4.35.0,
**197 owned declarations**, all transitive axioms exactly
`propext`, `Classical.choice`, `Quot.sound`, zero diagnostics, no
`sorry`/`admit`/own axioms/`unsafe`/`partial`/`implemented_by`.

## Status and boundaries

The general collar correction (relative homeomorphism/isotopy extension) remains the exact
open sublemma stated in handoff 17; the shear solves the translation/shear case.  Nothing new is
assumed.  These 197 declarations are author-checked only.  The straightening existence and the
original theorem are **open**.  No integration or peer acceptance claimed.  No browser use.

## Reproduce

```
python3 tools/lean_check.py --task DS-001-NORMAL-TUBE-GEOMETRY \
  --environment coord/handoffs/DS-001-normal-tube-environment.json \
  research/git_deepseek/DS-001-normal-tube-geometry/AnchoredTubeGeometry.lean
```
