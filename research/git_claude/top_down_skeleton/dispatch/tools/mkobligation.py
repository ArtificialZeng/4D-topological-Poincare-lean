#!/usr/bin/env python3
"""Lead tool: scope + brief for one obligation of the frozen handle model (lead_ideal_handle_model)."""
import json, pathlib, subprocess, sys
worktree, name, task, targets, hint = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4], sys.argv[5]
here = pathlib.Path(__file__).resolve().parent
HM = '/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_ideal_handle_model'
sub = 'research/git_deepseek' if 'deepseek' in worktree else 'research/git_codex'
scope = pathlib.Path(worktree) / sub / name
subprocess.run(['python3', str(here / 'mkscope.py'), str(scope), task + ': ' + targets], check=True, capture_output=True)
hm = json.loads(pathlib.Path(HM + '/environment/environment.json').read_text())
e = json.loads((scope / 'environment/environment.json').read_text())
extra = ['/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_ideal_whole_model_proofs/objects',
         '/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_ideal_hole_c/objects',
         '/Users/zeng/Lean4D-worktrees/deepseek-2/research/git_deepseek/DS-LEAD-001-compact-injective-chart/objects']
rest = [p for p in hm['LEAN_PATH'].split(':') if p not in extra]
e['LEAN_PATH'] = ':'.join([str(scope / 'objects')] + rest + extra)
(scope / 'environment/environment.json').write_text(json.dumps(e, indent=1) + '\n')
(scope / 'dev/probe/Imp.lean').write_text('import IdealHandleTargets\nimport IdealAmbientLocalization\n#check @Poincare4D.IdealHandleModel.idealTheorem81Target\n')
tl = [t.strip() for t in targets.split(',')]
brief = f'''# {task} (2026-11-11): prove {', '.join('`' + t + '`' for t in tl)}

You are Codex, a proof engineer under the lead (Claude). Authority: `/Users/zeng/Lean4D-worktrees/integration/coord/LEADERSHIP.json`.
Non-interactive run, NO sandbox; the boundaries are binding. Nobody answers questions; when blocked, write
`HANDOFF.md` and stop.

## Boundaries
- Write ONLY inside `{scope}`. Everything else is read-only. No Git state changes, no installs, no config or
  environment edits, no sub-agents.
- Lean 4.35.0: `python3 environment/build.py <Module>` (official; receipt in `build/`) and
  `python3 dev/probe/run.py dev/probe/X.lean [X.olean]` (probe; iterate there). Environment prepared: the frozen handle
  model, the proved Ambient statements (`IdealAmbientLocalization`, `IdealAmbientRelation`, `IdealCompactAssembly`),
  the proved (C′) and the lemma `Poincare4D.CompactInjectiveChart.exists_chart_of_injOn_compact` are on the path;
  first run `python3 dev/probe/run.py dev/probe/Imp.lean`. Caps 240 s / 8 GiB: split modules, never raise caps.
- No `sorry`, `admit`, `sorryAx`, `unsafe`, `partial`, `implemented_by`, `native_decide`, no new axioms; only
  `propext`, `Classical.choice`, `Quot.sound`. The frozen statements must not be changed: they live in
  `{HM}/source/IdealHandleTargets.lean` (namespace `Poincare4D.IdealHandleModel`).
- Three strikes: at most three failed OFFICIAL builds and fifteen failed probe compiles per module; then stop that
  module and record the last error and your diagnosis in `HANDOFF.md`.
- The original theorem stays INCOMPLETE. These are obligations of the reduction to Theorem 8.1 for the ideal design;
  proving one of them is not Theorem 8.1.

## Read first
- `{HM}/SPEC.md`, `source/IdealHandleModel.lean`, `IdealHandleDecomposition.lean`, `IdealHandleTargets.lean`, the two
  sanity modules, `PROOF_DAG.md`.
- The independent review `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_review_handle_model/REVIEW.md`:
  its sections on your statement(s) and the table of section (d) (truth, proof sketch, what to reuse, size).
- The proved Ambient statements: `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_ideal_whole_model_proofs/REPORT.md`.

## Task
{hint}

Deliver: for each target `X` a theorem `X_holds : X`-style proof with EXACTLY the frozen type (name it by dropping
`Target` and adding `_holds`, in namespace `Poincare4D.IdealHandleModel`); one audit module that THROWS unless each
proof has type exactly `mkConst` of its frozen target, the targets come from module `IdealHandleTargets`, and every
constant of your modules is safe and on the three standard axioms; `REPORT.md` (what is proved, receipts with exit
codes, failures) and `HANDOFF.md` (status DONE/PARTIAL/BLOCKED, sha256 of every file, failed-build counts).
Work module by module, each officially compiled before the next, `HANDOFF.md` updated after each. Do not end the run
before the audit passes, unless a three-strikes rule applies or you find a concrete mathematical obstruction to a
frozen statement (then record it precisely, with a counterexample or the exact missing lemma, and finish every
target that does not depend on it). If you need a lemma that is plainly Mathlib-level and long, state it exactly
in `HANDOFF.md` under "leaf lemmas for a weak prover" and continue with it as an explicit hypothesis of your
intermediate lemmas only if you cannot prove it yourself. Final message: status, exit codes, `HANDOFF.md` path.
'''
(scope / 'TASK.md').write_text(brief)
d = pathlib.Path('/Users/zeng/Lean4D-worktrees/claude/research/git_claude/top_down_skeleton/dispatch') / task
d.mkdir(parents=True, exist_ok=True)
(d / 'PROMPT.md').write_text(brief)
print(scope)
