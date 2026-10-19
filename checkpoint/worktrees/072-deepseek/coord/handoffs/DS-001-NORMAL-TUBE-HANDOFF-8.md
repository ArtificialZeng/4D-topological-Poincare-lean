# DS-001-NORMAL-TUBE-GEOMETRY handoff 8: the countable assembly

Date 2026-10-18. Owner DeepSeek. Proof commit **`ce3234a8`**, source
`research/git_deepseek/DS-001-normal-tube-geometry/AnchoredTubeGeometry.lean`, SHA256
`833cbe2557e074dc23bd8abf4f98fe7f7a07bfa8b0abc4e5ab42d5c7182bdeb6`. Scoped proof commit only;
no acceptance, no global tube producer, no original theorem. Consumer body untouched.

## What this round proves (compiled): GPT-6's step 2

`CoherentOpenStages M k`: open model stages `O : ℕ → Set (ℝ × ℝ^k)`, open ambient stages
`V : ℕ → Set M`, `Monotone O`, `⋃ O n = univ`, homeomorphisms `e n : O n ≃ₜ V n`, and
**exact** compatibility `e n = e (n+1)` on `O n` (as maps into `M`).

* `stage_mono`: the parametrizations agree on any pair of stages that both contain the point
  (induction on the stage index).
* `assembleFun` + `assembleFun_eq`: the assembled map agrees with every stage.
* `continuous_assembleFun`: continuity on the open cover via
  `continuous_of_continuousOn_iUnion_of_isOpen`.
* `injective_assembleFun`: any two source points lie in a common larger stage, so the stage
  homeomorphism separates them.
* `isOpenMap_assembleFun`: the image of an open set is a union of open-in-`M` pieces
  (each `e n '' (U ∩ O n)`, coerced through the open `V n`).
* `assemble`: one **open embedding** `F : ℝ × ℝ^k → M` agreeing with every stage.

This is the countable-assembly half of the producer: it produces the single ambient
parametrization from compatible open stages, without geometric manifold machinery.

Receipt `coord/milestones/DS-001-NORMAL-TUBE-GEOMETRY/20261018T122027Z/`: official Lean
4.35.0, **160 owned declarations**, all transitive axioms exactly
`propext`, `Classical.choice`, `Quot.sound`, zero diagnostics, no
`sorry`/`admit`/own axioms/`unsafe`/`partial`/`implemented_by`.

## Plan status (GPT-6's four commits)

1. Closed pasting — covered by the reuse of `Homeomorph.liftClosedCover` plus the two-piece
   specialization and the cap-cover extension.
2. Countable assembly — **done this round** (`CoherentOpenStages.assemble`).
3. Proper half-tube — partially done: `RegularRayChart` + `tube_closed` (properness gives
   ambient closedness); the compact-escape/shell variants are not yet implemented.
4. Relative extension — **pending**: the exact interface `relativeFramedTubeExtension` with the
   correction homeomorphism and the no-extra-intersections condition, then
   `regularRayChart_exists` reserved as the unproved geometric frontier.

The questions handoff `coord/handoffs/DS-001-TO-TEACHERS-1.md` is filed; the implementation
above answers Q1–Q3 in code, and the teachers can still correct the choices.

## Honest boundaries

No consumer additions. The imported snapshot is author-checked pending independent review;
these 160 declarations are author-checked only. The relative extension, the geometric ray
existence and the original theorem are **open**. No integration or peer acceptance is claimed.
No browser use.

## Reproduce

```
python3 tools/lean_check.py --task DS-001-NORMAL-TUBE-GEOMETRY \
  --environment coord/handoffs/DS-001-normal-tube-environment.json \
  research/git_deepseek/DS-001-normal-tube-geometry/AnchoredTubeGeometry.lean
```
