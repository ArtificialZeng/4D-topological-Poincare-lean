# DS-025 — genuine original top-cell shell producer

State: IN_PROGRESS in DeepSeek Desktop; claim `abc2b84d` received. No CLI duplicate is started.
Owner: DeepSeek. Worktree `/Users/zeng/Lean4D-worktrees/deepseek`, branch `agent/deepseek`.
Obligation key: `s2.actual-top-cell.supported-shell-to-trace-neighborhood`.
Source of the exact specification: Codex commit `fb48d51576a36ecb9a16102de59d0d3e2442babe`, integrated as `07955103`.

## Exact Lean obligation

Use `research/git_codex/top_cell_shell_contract/Contract.lean`:

```lean
theorem topCellShell (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : LashofTopCellShellContract.TopCellShellContract E := ...
```

The displayed ellipsis marks the proof TO IMPLEMENT, never an allowed Lean body.
The actual Prop definition has already elaborated without axioms/sorry in official
Lean4.35 (`build/elaboration02.json`); this is specification validation, not proof.
Read the whole definition. Input the genuine finite combinatorial R, original
nonboundary face s of cardinality5, actual full trace inside open V and prescribed
0<rho<1/2. Produce the chart and supported ambient H; do not assume either output.
It must work for arbitrary V in that specification, not only V=univ/identity cases.

## Scope and no-duplication check

Write only `research/git_deepseek/DS-025-top-cell-shell/` and its DS025 handoff.
Do not modify DS011 WIP, old DS024 files, Codex sources, task state or another worktree.
Import/reuse actual selection, ordering, index-four charts and supported radial
compression. Do not recreate a HandleData, generic finite induction, horn producer,
source restriction, whole-hole push-off, or abstract Kan comparison.
Closest existing theorem: center-neighborhood compression, which does not cover
this trace-neighborhood input. The genuine delta and next consumer are documented
in `top_cell_shell_contract/CONTRACT.md`. That document names exact original APIs.
Owner may use disjoint helper files for real proof subtasks; no routine audit workers.

## Answer to DS024's precise interface question

The shell conjunction is for H, and H is the ambient extension of the INVERSE of
the radial compression e. With delta=rho/2, epsilon=rho, R=a, S=b, use
0<rho<a<b<1 and e(closedBall a) subset ball rho. If norm x>rho then norm(e.symm x)>a.
No equality of images of those balls is supplied or required.

Correction to `ce0de718`, chart recipe step3: a homeomorphism from a CLOSED ball
to the CLOSED cell is not an OpenPartialHomeomorph with source univ and target
that cell. Its domain type is a subtype, and the closed cell is not open.
Use the already proved `exists_all_index_open_chart` / the existing round-norm
bridge `exists_round_protected_expanded_chart` and remove the Fin0 factor.
The actual chart has an open-star target, while its unit closed ball maps to the
original cell. The task contract deliberately requires these distinct sets.

## Source, dependencies, delivery and limits

Mathematical role: Lashof Aarhus notes, printed p305 top-cell omission step;
explicit local deduction from the already implemented supported radial compression
and actual derived-cell chart. No new unproved geometric theorem is a premise.
The necessary existing APIs are source-checked in CONTRACT.md and the spec's
actual import environment. This task is independent of the remaining germ lift.

Compile the actual full theorem with pinned official435, query its terminal
transitive axioms (std3 only), commit, then write a handoff with proof SHA and
actual build result. Author-compiled submission is immediately usable downstream;
independent semantic review occurs at the resulting milestone, without repeated
old-library builds. Keep failed attempts; do not claim the Prop definition or an
identity calibration proves the task. A needed specification change should be
stated precisely in a handoff, never silently implemented by weakening it.

The output alone is not formal-comparison/isotopy compatibility, S2, or Poincare.
No public push. Existing history, Desktop session and file permissions preserved.
