# DS-043 — Compact convex carriers in the original one-handle

Status DISPATCHED; sole author reservation DS-043-DESKTOP, start now.
Owner DeepSeek Desktop, agent/deepseek, /Users/zeng/Lean4D-worktrees/deepseek.
Consumer confirmed directly by Codex actual_boundary_rlp: its new compact_convex_regular_compression uses IsCompact K, Convex ℝ K, and a specified center in K. Its three immediate original carriers are handleCore, DS042 negativeTrace, DS042 positiveTrace. Codex is not proving this geometry. Do not modify or reproduce its general compression/germ proof.

## Scope

Only research/git_deepseek/DS-043-one-handle-convex/{OneHandleConvex.lean,environment.json,compile.py,build/**,objects/**}, DS043 ACK/handoff. Preserve DS042 and all other authors' files. No subagents required. No project-wide reading.

## Exact contracts

```lean
import OneHandleTraces
import PhysicalCoreCompression
import Mathlib.Analysis.Normed.Module.Convex
noncomputable section
set_option autoImplicit false
open Set Poincare4D LashofHandleContract DS042OneHandleTrace
namespace DS043OneHandleConvex

theorem core_compact : IsCompact handleCore

theorem core_convex : Convex ℝ handleCore

theorem negative_compact : IsCompact negativeTrace

theorem negative_convex : Convex ℝ negativeTrace

theorem positive_compact : IsCompact positiveTrace

theorem positive_convex : Convex ℝ positiveTrace

theorem negative_center_mem :
    -EuclideanSpace.single (0 : Fin 4) (1 : ℝ) ∈ negativeTrace

theorem positive_center_mem :
    EuclideanSpace.single (0 : Fin 4) (1 : ℝ) ∈ positiveTrace

end DS043OneHandleConvex
```

These are the ORIGINAL sets, no new model, no assumptions. The endpoints are thin affine three-disks, not full four-balls. Do not use a nonlinear homeomorphism to infer convexity. The whole handleCore is `{x | |x 0| ≤ 1 ∧ ‖transverse x‖ ≤ 1}` with Euclidean transverse norm. Do not replace it by the Euclidean unit four-ball.

## Reuse — do not claim already proved mathematics as new

Core compactness ALREADY has private proofs at C/research/git_codex/lashof_chart_handle_assembly/ProtectedHandleAdjoining.lean:94 and open_chart_handle_transfer/ChartProtectedHornAdjoining.lean:83. Here C=/Users/zeng/Lean4D-worktrees/codex. Expose only a public API using the same existing `LashofPhysicalCoreCompression.one_core` and `oneCoordinates.isCompact_preimage`; do not research boundedness again. This is reuse, not a new mathematical result.

`LashofHandleContract.zero_mem_core` already proves the core center; do not restate/reprove it. DS042 already proves `negative_closed`, `positive_closed`, disjointness and the full attaching union; consume those. Its nonempty proofs contain the exact two center witnesses, but the needed explicit center membership theorems are not yet public. Extract this small API without editing DS042.

The five new compact/convex properties besides the reused core compactness were not found in the current scoped source search. For compactness of the endpoint disks, reuse closedness and compact-core containment. Convexity must be proved with actual linear coordinates/transverse map and norms, not topological transport. Helpers within this owned file are allowed.

## Provenance and references

DS042 source commit 13c1b8af63b27316bf763b3ad9dcb4b19fcbbf16; exact paths, source hashes and PhysicalCoreCompression producer commit are in dependencies.json. Source definitions are the existing `LashofHandleContract`, original Euclidean4, and DS042 literal coordinate subsets. Mathematical input is standard convexity/compactness of `[-1,1] × closedBall(0,1)` and its two affine ends; the geometric consumer is Lashof relative comparison (project C/research/git_codex/relative_handle_comparison/CONTRACT.md). This packet establishes carrier geometry only, not relative comparison, smoothing, or final Poincaré.

## Actually tested environment

Copy this packet's environment.json and compile.py to your new DS043 directory. Only DS043 objects/build are writable; inherited banks remain read only. The imports and exact APIs were checked with official Lean 4.35.0, exit 0, import-check-02.json/log. Import-check 01 had an incorrectly named Mathlib module in the coordinator probe, corrected in 02; no dependency rebuild is needed.

```sh
python3 /Users/zeng/Lean4D-worktrees/deepseek/research/git_deepseek/DS-043-one-handle-convex/compile.py /Users/zeng/Lean4D-worktrees/deepseek/research/git_deepseek/DS-043-one-handle-convex/OneHandleConvex.lean OneHandleConvex
```

Print axioms for all eight terminals, allowing only propext/Classical.choice/Quot.sound. No sorry/admit/sorryAx/unproved axioms. Do not recompile inherited modules.

## Execution and completion

ACK, then immediately implement actual proofs. First source/compile within ten minutes; at most twelve targeted compile repairs before precise blocked handoff. No status-only rounds, DS011 diversion, or reading whole project. Commit scoped successful proof, environment, receipts; handoff full SHA, exact terminals, exit code and axiom output. Root's consumer owns general compression and will import this output. No public push or account changes.
