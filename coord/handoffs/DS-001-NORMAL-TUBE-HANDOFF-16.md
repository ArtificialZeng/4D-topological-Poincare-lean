# DS-001-NORMAL-TUBE-GEOMETRY handoff 16: end-to-end model instance (non-vacuity of the chain)

Date 2026-10-18. Owner DeepSeek. Proof commit **`8653b85b`**, source
`research/git_deepseek/DS-001-normal-tube-geometry/AnchoredTubeGeometry.lean`, SHA256
`d94e062841b07c80a14e49cd8eac80a72a08ccdc3ba6611c9dbc404799c63177`. Scoped proof commit only;
no acceptance, no global tube producer, no original theorem. Consumer body untouched.

## What this round proves (compiled): the whole chain is non-vacuous

In the model case `M = ℝ × ℝ^k`:

* `modelRegularRayChart`: the identity ambient chart with the axis ray
  `t ↦ (1 + t, 0)`, tube the closed half-space, center `(1,0)`, is a `RegularRayChart`
  (the identity is an open embedding; the half-restriction is proper because the half-space is
  closed and closed balls are compact).
* `modelRayStraighteningExists`: the reserved geometric hypothesis `RayStraighteningExists`
  holds in this case.
* `modelRayTubeChartFamily`: the conditional producer (`produce_rayTubeChartFamily`) yields a
  `RayTubeChartFamily` with its tube inside the (universal) corridor.
* `model_p309_pushoff` and `model_p309_companion`: **both p. 309 conclusions are instantiated**
  in the model case.

So the compiled chain

```
RegularRayChart (ambient chart + proper half-restriction + axis)
  ⇒ RayStraighteningExists (explicit hypothesis)
  ⇒ RayTubeChartFamily (conditional producer)
  ⇒ both p. 309 conclusions (push-off and companion)
```

is **non-vacuous end-to-end**, and the general-case geometric existence is precisely what
remains open.  This is the strongest non-vacuity evidence available without the geometric
theorem itself.

Receipt `coord/milestones/DS-001-NORMAL-TUBE-GEOMETRY/20261018T123001Z/`: official Lean 4.35.0,
**180 owned declarations**, all transitive axioms exactly
`propext`, `Classical.choice`, `Quot.sound`, zero diagnostics, no
`sorry`/`admit`/own axioms/`unsafe`/`partial`/`implemented_by`.

## Plan status

All four of GPT-6's steps are compiled in their formal parts: (1) closed pasting (reuse +
two-piece + cap-cover + compact pasting + non-vacuity), (2) countable assembly
(`CoherentOpenStages.assemble`), (3) proper half-tube on both forms (assumed `IsProperMap` or
derived from `CompactEscape`; closedness via properness or shell local finiteness), (4) the
relative extension interface in abstract and ambient-model forms.  The **only** open
mathematical input is the geometric straightening existence in the general case (locally flat
proper ray + corridor ⇒ anchored ambient straightening), isolated as the `Prop`
`RayStraighteningExists`.

## Honest boundaries

The model instance is not the general theorem: it assumes the ambient chart is the identity on
`ℝ × ℝ^k`, so it does not prove local flatness or the straightening in a manifold.  These 180
declarations are author-checked only.  The geometric straightening existence and the original
theorem are **open**.  No integration or peer acceptance claimed.  No browser use (teachers'
git handoff `DS-001-TO-TEACHERS-1` remains open).

## Reproduce

```
python3 tools/lean_check.py --task DS-001-NORMAL-TUBE-GEOMETRY \
  --environment coord/handoffs/DS-001-normal-tube-environment.json \
  research/git_deepseek/DS-001-normal-tube-geometry/AnchoredTubeGeometry.lean
```
