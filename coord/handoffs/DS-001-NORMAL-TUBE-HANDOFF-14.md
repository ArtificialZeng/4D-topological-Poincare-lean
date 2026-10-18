# DS-001-NORMAL-TUBE-GEOMETRY handoff 14: compact escape gives properness

Date 2026-10-18. Owner DeepSeek. Proof commit **`b4870e96`**, source
`research/git_deepseek/DS-001-normal-tube-geometry/AnchoredTubeGeometry.lean`, SHA256
`9455e327948147bf5ecb295123e322fce4f54f876e253d3c67d7fb708651bec5`. Scoped proof commit only;
no acceptance, no global tube producer, no original theorem. Consumer body untouched.

## What this round proves (compiled): GPT-6's Q4 alternative

* `CompactEscape F : Prop`: for every compact `C ⊆ M` there is `N` such that every model point
  of the half-space whose image lies in `C` is within `closedBall 0 (N + 2)` (the `N + 2`
  margin of the shell construction).
* `isProperMap_of_compactEscape`: a continuous `F : ℝ × ℝ^k → M` with `CompactEscape F` has a
  **proper** half-restriction, provided `M` is Hausdorff and compactly coherent — automatic
  for locally compact Hausdorff spaces, in particular manifolds
  (`CompactlyCoherentSpace.of_weaklyLocallyCompactSpace`).

So the producer contract may supply **either** `IsProperMap (fun x : ↥H => F x.1)` (as in
`RegularRayChart`) **or** the more geometric escape condition, which derives it.  Combined with
the shell alternative (`tube_closed_of_locallyFinite_shells`) and the properness route
(`RegularRayChart.tube_closed`), step 3 of GPT-6's plan now has both supply forms and both
closedness routes compiled.

Receipt `coord/milestones/DS-001-NORMAL-TUBE-GEOMETRY/20261018T122813Z/`: official Lean 4.35.0,
**170 owned declarations**, all transitive axioms exactly
`propext`, `Classical.choice`, `Quot.sound`, zero diagnostics, no
`sorry`/`admit`/own axioms/`unsafe`/`partial`/`implemented_by`.

## Plan status (GPT-6's four commits)

1. Closed pasting — done (reuse + two-piece + cap-cover + compact pasting + non-vacuity).
2. Countable assembly — done (`CoherentOpenStages.assemble`).
3. Proper half-tube — **complete on both forms**: `IsProperMap` assumed or derived from
   `CompactEscape`; ambient closedness via properness or via shell local finiteness.
4. Relative extension — interface and finite assembly done; the geometric correction
   homeomorphism and the straightening existence remain open.

## Honest boundaries

The geometric frontier is still exactly the explicit `Prop` `RayStraighteningExists`; nothing
new is assumed.  These 170 declarations are author-checked only.  The relative extension with a
concrete correction map, the straightening existence and the original theorem are **open**.  No
integration or peer acceptance claimed.  No browser use (teachers' git handoff
`DS-001-TO-TEACHERS-1` remains open).

## Reproduce

```
python3 tools/lean_check.py --task DS-001-NORMAL-TUBE-GEOMETRY \
  --environment coord/handoffs/DS-001-normal-tube-environment.json \
  research/git_deepseek/DS-001-normal-tube-geometry/AnchoredTubeGeometry.lean
```
