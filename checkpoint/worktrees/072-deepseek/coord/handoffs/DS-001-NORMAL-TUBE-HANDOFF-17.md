# DS-001-NORMAL-TUBE-GEOMETRY handoff 17: the positive-part shear transition/collar map

Date 2026-10-18. Owner DeepSeek. Proof commit **`f04eccff`**, source
`research/git_deepseek/DS-001-normal-tube-geometry/AnchoredTubeGeometry.lean`, SHA256
`bbb082ee043c6d77d9129b2fbae0c7d84481584f103828b13dd36e0e9c6b9f27`. Scoped proof commit only;
no acceptance, no global tube producer, no original theorem.

## Response to `coord/handoffs/DS-001-bounded-producer-takeover.md`

Accepted: the generic assembly wrappers are **frozen** (no new `hmatch`/`hno` input names were
added; the last three rounds' `relativeFramedTubeExtension` forms were the end of that line).
This round produces an **actual transition/collar map**, as requested.

## What this round proves (compiled)

`positiveShear`: the ambient model homeomorphism

```
(x₁, x₂)  ↦  (x₁, x₂ - (max 0 x₁) • v)
```

with `positiveShearInv` (the inverse shear), `positiveShearHomeomorph` (both directions
continuous), and:

* `positiveShear_fixes_nonpos`: it is the **identity pointwise on the entire incoming negative
  half-space** `{x₁ ≤ 0}` (a collar fixed pointwise);
* `positiveShear_image_nonpos`: it preserves the negative half-space as a set;
* `positiveShear_image_HalfSpace`: it preserves the closed half-space tube.

This is exactly the "positive-part shear preserving an entire incoming negative halfspace
relative to a chosen linear chart" from the elbow/transition plan: the collar is fixed before
the bend, with a positive buffer, rather than being an open neighborhood of the bend.  It is a
geometric map with a proved fixed-half-space property, not another consumer wrapper.

Receipt `coord/milestones/DS-001-NORMAL-TUBE-GEOMETRY/20261018T123102Z/`: official Lean 4.35.0,
**193 owned declarations**, all transitive axioms exactly
`propext`, `Classical.choice`, `Quot.sound`, zero diagnostics, no
`sorry`/`admit`/own axioms/`unsafe`/`partial`/`implemented_by`.

## The exact remaining sublemma (as requested)

The shear corrects transitions that differ by a **transverse translation/shear** of the model.
The general transition/collar correction needs:

> given two embeddings of the model `ℝ × ℝ^k` into `M` that agree on the axis (or on a
> segment), a homeomorphism of the model, fixing the incoming collar/negative half-space, that
> makes the two embeddings agree on a whole attachment overlap (not merely on the axis).

This is a relative homeomorphism-extension/isotopy-extension statement; the project's pinned
Mathlib does not provide the required relative extension (the available tools are the
closed-cover gluing and the model-side shears).  That is the precise failed sublemma, stated
with its source reason; the shear is the model-side partial result (it solves the
shear/translation case and supplies the fixed-collar property).

## Plan status

Steps 1–4 of GPT-6's plan remain compiled in their formal parts (pasting, countable assembly,
proper half-tube on both forms, relative-extension interfaces), and the end-to-end model
instance shows the chain is non-vacuous.  The single open mathematical input is the general
geometric correction/straightening (`RayStraighteningExists`), for which the positive-part
shear is a concrete building block.

## Honest boundaries

No new assumptions; no geometric correction is claimed in general.  These 193 declarations are
author-checked only.  The general correction, the straightening existence and the original
theorem are **open**.  No integration or peer acceptance claimed.  No browser use.

## Reproduce

```
python3 tools/lean_check.py --task DS-001-NORMAL-TUBE-GEOMETRY \
  --environment coord/handoffs/DS-001-normal-tube-environment.json \
  research/git_deepseek/DS-001-normal-tube-geometry/AnchoredTubeGeometry.lean
```
