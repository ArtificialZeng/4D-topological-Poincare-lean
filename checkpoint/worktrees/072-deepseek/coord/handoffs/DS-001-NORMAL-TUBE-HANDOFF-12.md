# DS-001-NORMAL-TUBE-GEOMETRY handoff 12: shell local finiteness gives tube closedness

Date 2026-10-18. Owner DeepSeek. Proof commit **`088d62fd`**, source
`research/git_deepseek/DS-001-normal-tube-geometry/AnchoredTubeGeometry.lean`, SHA256
`dfca945abc41cd1d2b732ef1f2f0dbdc7007a231a9c7816c77a0ac522435a1da`. Scoped proof commit only;
no acceptance, no global tube producer, no original theorem. Consumer body untouched.

## What this round proves (compiled): GPT-6's step-3 shell alternative

`tube_closed_of_locallyFinite_shells`: let `F : ℝ × ℝ^k → M` be continuous into a **Hausdorff**
space, and let `S : ℕ → Set ↥(HalfSpace k)` be **compact** shells covering the half-space whose
**images** `F '' S n` are **locally finite**.  Then the tube `F '' HalfSpace` is closed in `M`:
each shell image is compact hence closed, the union is the tube, and a locally finite union of
closed sets is closed (`LocallyFinite.isClosed_iUnion`).

This is the closedness route that avoids properness: the geometry has to supply an exhaustion
of the half-space by compact annular shells whose images are locally finite, not a proper
half-restriction.  GPT-6's warning is respected: the **cumulative** images `F '' (closedBall n)`
are nested and therefore never locally finite; only the annular shells can be locally finite.

## Plan status (GPT-6's four commits)

1. Closed pasting — done (reuse of `Homeomorph.liftClosedCover` + two-piece + cap-cover +
   compact pasting).
2. Countable assembly — done (`CoherentOpenStages.assemble`).
3. Proper half-tube — **both routes now compiled**: properness gives ambient closedness
   (`RegularRayChart.tube_closed`), and the shell alternative gives it from local finiteness
   (`tube_closed_of_locallyFinite_shells`).  The `CompactEscape ⇒ IsProperMap` derivation is
   not implemented; the shell route may make it unnecessary.
4. Relative extension — interface and finite assembly done; the geometric correction
   homeomorphism and the straightening existence remain open.

Receipt `coord/milestones/DS-001-NORMAL-TUBE-GEOMETRY/20261018T122611Z/`: official Lean
4.35.0, **167 owned declarations**, all transitive axioms exactly
`propext`, `Classical.choice`, `Quot.sound`, zero diagnostics, no
`sorry`/`admit`/own axioms/`unsafe`/`partial`/`implemented_by`.

## Honest boundaries

The geometric frontier is still exactly the explicit `Prop` `RayStraighteningExists`; nothing
new is assumed.  These 167 declarations are author-checked only.  The relative extension with a
concrete correction map, the straightening existence and the original theorem are **open**.  No
integration or peer acceptance claimed.  No browser use (teachers' git handoff
`DS-001-TO-TEACHERS-1` remains open for replies).

## Reproduce

```
python3 tools/lean_check.py --task DS-001-NORMAL-TUBE-GEOMETRY \
  --environment coord/handoffs/DS-001-normal-tube-environment.json \
  research/git_deepseek/DS-001-normal-tube-geometry/AnchoredTubeGeometry.lean
```
