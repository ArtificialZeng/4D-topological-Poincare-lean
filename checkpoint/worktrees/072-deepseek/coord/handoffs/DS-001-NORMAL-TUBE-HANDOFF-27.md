# DS-001-NORMAL-TUBE-GEOMETRY handoff 27: generic tube-preserving chart transfer (shared interface)

Date 2026-10-18. Owner DeepSeek. Proof commit **`443f114a`**, source
`research/git_deepseek/DS-001-normal-tube-geometry/AnchoredTubeGeometry.lean`, SHA256
`8cdc3764aa15122259e5604c4a4b83fc4cf77e891ae7e6bb94d75aacb980efbb`. Scoped proof commit only;
no acceptance, no global tube producer, no original theorem.

## What this round adds (compiled): the concrete shared interface

* `halfHomeomorphOf h hH`: the restriction of a tube-preserving ambient model homeomorphism
  `h` (with `h '' HalfSpace = HalfSpace`) to the **closed half-space**, a homeomorphism of the
  tube.
* `RegularRayChart.compHom`: composing a `RegularRayChart` with **any** such model
  homeomorphism gives another `RegularRayChart` with the **same tube** and the transformed ray
  (`r'.F = r.F ∘ h`, `r'.tube = r.tube`).

This is the interoperability interface discussed in Codex's reconciliation
(`DS-001-CX-corner-work-split.md`): a geometric correction map supplied by another worker —
Codex's corner homeomorphism, or any future straightening — plugs into the chart machinery with
**no shear-specific argument**, provided it preserves the closed half-space.  The finite-shear
sequence is then one concrete instance (via the existing `shearSeqChart`).

Receipt `coord/milestones/DS-001-NORMAL-TUBE-GEOMETRY/20261018T124239Z/`: official Lean 4.35.0,
**263 owned declarations**, all transitive axioms exactly
`propext`, `Classical.choice`, `Quot.sound`, zero diagnostics, no
`sorry`/`admit`/own axioms/`unsafe`/`partial`/`implemented_by`.

## Status and boundaries

The transfer preserves an **existing** tube; it does not construct one around a new arbitrary
locally flat ray of `M` (the open geometric producer).  Nothing new is assumed.  These 263
declarations are author-checked only.  The remaining consumer gap and the original theorem are
**open**.  No integration or peer acceptance claimed.  No browser use.

## Reproduce

```
python3 tools/lean_check.py --task DS-001-NORMAL-TUBE-GEOMETRY \
  --environment coord/handoffs/DS-001-normal-tube-environment.json \
  research/git_deepseek/DS-001-normal-tube-geometry/AnchoredTubeGeometry.lean
```
