# LEAD-CX-COMPACT-CARRIER (lead: Claude, 2026-11-13): a compact carrier lies in one original finite source stage (size S, point-set)

You are Codex, a proof engineer under the lead (Claude) of the Lean 4.35.0 formalization of Freedman's proof of the 4-dimensional
topological Poincaré conjecture. Authority: `/Users/zeng/Lean4D-worktrees/integration/coord/LEADERSHIP.json`. Non-interactive run, NO sandbox; boundaries binding.
Nobody answers questions; when blocked, write `HANDOFF.md` and stop. Keep messages and tool outputs short.

## Boundaries (no sandbox; binding)
- Write ONLY inside the scope named below. Everything else on this machine is read-only. No Git commands that change
  state (add, commit, push, reset, clean, checkout, switch, stash, rebase, merge, worktree). No installs, no
  toolchain, environment or configuration edits, no sub-agents, no network.
- Lean 4.35.0 only through `python3 environment/build.py <Module>` (official, receipt in `build/`) and
  `python3 dev/probe/run.py dev/probe/X.lean [X.olean]` (probe, no receipt; iterate there first). The environment of the
  scope is prepared and tested by the lead: `dev/probe/Imp.lean` imports `OriginalRealizationTerminal` (run 002, exit 0). Do not edit
  `environment/`. Caps 240 s / 8 GiB per module: split modules, never raise caps.
- No `sorry`, `admit`, `sorryAx`, `unsafe`, `partial`, `implemented_by`, `native_decide`, no new axioms. Accepted axioms:
  `propext`, `Classical.choice`, `Quot.sound`. Never change a frozen file of another scope.
- Three strikes: at most three failed OFFICIAL builds and fifteen failed probes per module; then stop, write the last error and
  your diagnosis into `HANDOFF.md`.
- The original theorem `poincare_4d_topological` is INCOMPLETE and stays so. Report exactly what is proved.
- Keep `HANDOFF.md` current after every finished item (status, sha256 of every file you created, receipts with exit codes).

Scope: `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_compact_carrier_stage`.

## Context
The rows survey (`/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_rows_survey/ROWS_STATE.md`, section "Work suitable for a
weaker prover") proposes this bounded adapter, missing since the revision-2 review: given an `OriginalRealization` R and a compact
carrier Z ⊆ W, embed Z into ONE original finite source stage, with the exact original point formula. Proposed text (names NOT yet
checked; verify every name with `#check` in a probe first and adjust only the spelling, never the meaning):

```lean
-- P and instances as in OriginalRealization; U : Opens P.
-- open Poincare4D.OriginalCountableMorseDecomposition
-- open Poincare4D.CountableBufferedAttachments
-- R : OriginalRealization U, Z : Set (CappedCylinder (U : Set P)), hZ : IsCompact Z
∃ n, ∃ j : Z → (stages R.inputs R.data.smooth R.data.sublevels
    R.bottom_baseline R.top_baseline n).carrier,
  Topology.IsClosedEmbedding j ∧
  ∀ z, R.realization
    (colimitInclusion R.inputs R.data.smooth R.data.sublevels
      R.bottom_baseline R.top_baseline n (j z)) = z.val
```
Plan from the survey: choose n with Z inside the n-th exhaustion piece (`R.exhaustion.exists_superset_of_isCompact`, `R.exhaustion_eq`);
map Z into `{g ≤ level n}` by the subtype inclusion; compose with the inverse of the existing stage homeomorphism; get a closed
embedding from compact Z into the Hausdorff sublevel and transport it; finish the point law with `R.point`.

## Items
1. `CompactCarrierTarget.lean`: the statement above as `compactCarrierStageTarget : Prop` (quantified over the SAME binders as
   `OriginalRealization`'s context; no extra hypotheses beyond `IsCompact Z`). Official compile; sha256 in `TARGET_FREEZE.sha256`.
2. `CompactCarrierProof.lean`: `compactCarrierStageTarget_holds : compactCarrierStageTarget`. If a name in the plan does not exist,
   find the real one (`grep` the sources next to the objects of this environment) before changing the plan.
3. Throwing audit (exact type; owned constants safe and std3; explicit constant-closure walk throwing on unknown constants),
   `REPORT.md`, `HANDOFF.md`.
Final message: status, official exit codes, `HANDOFF.md` path.
