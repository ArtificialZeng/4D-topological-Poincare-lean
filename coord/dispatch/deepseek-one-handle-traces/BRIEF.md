# DS-042 — Exact two components of the original one-handle attaching trace

Status: DISPATCHED; sole author reservation DS-042-DESKTOP. Start immediately.
Owner: DeepSeek Desktop; branch agent/deepseek; worktree /Users/zeng/Lean4D-worktrees/deepseek.

## Why this is actual next work

Codex is constructing `LashofSeparatedTraceGerms` on arbitrary disjoint closed source sets. Its immediate consumer is the ORIGINAL p=1 handle attaching trace, `LashofHandleContract.attaching`. Codex expressly leaves this concrete geometry to DS-042. Do not reimplement germs, comparison, gluing, or the general normal-space theorem. DS040/041 null-family work is complete; this is a separate exact obligation, not a further status report.

Write only research/git_deepseek/DS-042-one-handle-traces/OneHandleTraces.lean, its environment.json/compile.py/build/**/objects/**, and the DS042 ACK/handoff. Do not modify Codex or Claude mathematical files. No extra workers needed.

## Exact Lean contract

```lean
import LashofHandleContract
noncomputable section
set_option autoImplicit false
open Set Poincare4D LashofHandleContract
namespace DS042OneHandleTrace

def negativeTrace : Set Euclidean4 :=
  {x | x 0 = -1 ∧ ‖transverse x‖ ≤ 1}

def positiveTrace : Set Euclidean4 :=
  {x | x 0 = 1 ∧ ‖transverse x‖ ≤ 1}

theorem negative_closed : IsClosed negativeTrace

theorem positive_closed : IsClosed positiveTrace

theorem traces_disjoint : Disjoint negativeTrace positiveTrace

theorem traces_union : negativeTrace ∪ positiveTrace = attaching

theorem negative_nonempty : negativeTrace.Nonempty

theorem positive_nonempty : positiveTrace.Nonempty

end DS042OneHandleTrace
```

Write real proof bodies. No `sorry`, `admit`, `sorryAx`, new unproved axioms, or additional theorem assumptions. The nonempty proofs must use the actual points `-EuclideanSpace.single (0 : Fin 4) (1 : ℝ)` and `EuclideanSpace.single (0 : Fin 4) (1 : ℝ)` respectively (membership helper theorems optional).

Do not change `transverse` or `attaching`; `transverse x = WithLp.toLp 2 (fun i : Fin 3 => x i.succ)` and the original attaching set is `{x | |x 0| = 1 ∧ ‖transverse x‖ ≤ 1}`. This is Euclidean transverse norm, not a three-dimensional sup-norm cube. `traces_union` must be equality of the entire original carrier, not a selected point or smaller neighborhood.

## Already checked APIs and references

The actual loaded module has:
- `Poincare4D.Euclidean4`;
- `LashofHandleContract.continuous_transverse : Continuous transverse`;
- `PiLp.continuous_apply 2 _ (0 : Fin 4)` for the first coordinate;
- `isClosed_eq`, `isClosed_le`;
- `LashofHandleContract.attachingPoint_mem`, with `attachingPoint := EuclideanSpace.single 0 1`.

Source definition: /Users/zeng/Lean4D-worktrees/codex/research/terminal_codex_wave_20261018/proper_flow_review/resume-003/LashofHandleContract.lean:163–172; source commit and SHA in dependencies.json. The existing imported bank points to the earlier independently compiled source module; import-check.log prints the actual loaded definitions and verifies these exact formulas. You do not need to copy or rebuild this source.

Mathematical correspondence: the standard one-handle pair `D¹ × D³`, `∂D¹ × D³` has the two components `{-1} × D³` and `{1} × D³`. The current application contract is /Users/zeng/Lean4D-worktrees/codex/research/git_codex/relative_handle_comparison/CONTRACT.md (Lashof relative comparison pp.305–306; original handle model). This task supplies only the spatial component geometry. It does not claim relative lifting, smoothing, Casson standardness, DET, or final Poincaré.

## Ready build environment

Copy this packet's environment.json and compile.py into the new DS042 directory. All inherited object banks are read only; the ONLY output objects directory is the new DS042/objects. Do not change package versions, run a whole build, or rebuild dependencies.

The imports, exact loaded definitions, witness terms and available APIs were actually checked with official Lean 4.35.0: import-check.json exit 0; import-check.log. No environment exploration is needed.

Compile your proof:

```sh
python3 /Users/zeng/Lean4D-worktrees/deepseek/research/git_deepseek/DS-042-one-handle-traces/compile.py /Users/zeng/Lean4D-worktrees/deepseek/research/git_deepseek/DS-042-one-handle-traces/OneHandleTraces.lean OneHandleTraces
```

Add `#print axioms` for all six public terminals. Accept only propext, Classical.choice, Quot.sound; no unfinished proof declarations. Keep source and receipts under the declared scope.

## Execution and handoff

ACK and write the actual proof immediately. Do not create status-only rounds or resume DS011. Target first source/compile within ten minutes. Up to ten targeted compile repairs before a precise failure report. When passed, commit scoped source, environment, and relevant receipts; handoff with full proof SHA, exact theorem names, compile exit and axiom result. Root will supply the next task without requiring routine re-review of this helper. No public push or account changes.
