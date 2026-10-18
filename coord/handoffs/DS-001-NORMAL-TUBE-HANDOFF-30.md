# DS-001-NORMAL-TUBE-GEOMETRY handoff 30: target-side gauge fixing the tube

Date 2026-10-18. Owner DeepSeek. Proof commit **`2a85e577`**, source
`research/git_deepseek/DS-001-normal-tube-geometry/AnchoredTubeGeometry.lean`, SHA256
`52c6ac38154757672973008961a951b0f37d8d487a3340875638d4d4f9895f55`. Scoped proof commit only;
no acceptance, no global tube producer, no original theorem.

## What this round adds (compiled)

`RegularRayChart.targetHom`: for a `RegularRayChart` and an **ambient** homeomorphism `H` that
fixes the tube pointwise, there is another `RegularRayChart` with

* the **same tube** (`r'.tube = r.tube`),
* the **same model coordinates on the whole half-space** (`r'.F x = r.F x` for every model
  point in the closed half-space, since `r.F x` lies in the tube and `H` fixes it),
* the transformed ray (`r'.ray t = H (r.ray t)`).

This is the **dual of `compHom`** (which acts on the model side): it gives the ambient gauge
freedom for collar/transition adjustments that do not change the tube chart data.  Together the
two transfers cover both sides of a chart: model reparametrization (`compHom`) and ambient
gauge fixing the tube (`targetHom`).

Receipt `coord/milestones/DS-001-NORMAL-TUBE-GEOMETRY/20261018T124727Z/`: official Lean 4.35.0,
**267 owned declarations**, all transitive axioms exactly
`propext`, `Classical.choice`, `Quot.sound`, zero diagnostics, no
`sorry`/`admit`/own axioms/`unsafe`/`partial`/`implemented_by`.

## Status and boundaries

Nothing new is assumed.  These 267 declarations are author-checked only.  The general tube
producer (a tube around a new arbitrary locally flat ray), the engulfing build, and the original
theorem remain **open**.  No integration or peer acceptance claimed.  No browser use.
