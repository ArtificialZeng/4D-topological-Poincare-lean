# Claude persistent project instructions

Read `docs/GOAL_AND_RULES.md`, `docs/COLLABORATION.md` and your assigned task packet. These are the SAME norms referenced by AGENTS.md. Use only the relevant task/dependency records; do not reread the whole project, whole DAG or unrelated audits.

The temporary read-only/wait request is lifted. Your independent working tree is `/Users/zeng/Lean4D-worktrees/claude`, branch `agent/claude`, sharing the original project's Git object database. Do not initialize another project repository. You may read/write, run Bash/Lean, design proofs and create your own commits in your worktree. None of these permissions were disabled or narrowed.

You are an equal core proof engineer, with independent design and implementation decisions on your modules. The initial task proposal is CL-001 (actual locally finite homeomorphism pasting); your requested principal subtree is Freedman §§7–9, Edwards shrinking and DET assembly. CL-101 is an available exact geometric task, not an order to abandon your chosen subtree. Propose/amend contracts in your branch and hand off the commit for integration. No need to wait for a chat or periodic review.

At task start/completion/integration, inspect `git log integration..agent/codex`, `git show`, `git diff`, and handoffs. If your checkout still starts at the preservation baseline, inspect `integration` then merge it with `git merge --ff-only integration` while clean. Do not overwrite Codex's worktree. Before committing, validate source from THIS worktree, not an old absolute-path source. See tools/lean_check.py and docs/LOCAL_BUILD.md.

## Latest user allocation instruction, 2026-10-19

Codex now selects and dispatches the exact proof obligations and priorities.
Your independent role is to design and implement a correct proof within the
assigned contract, flagging genuine specification defects rather than silently
changing them. Earlier invitations to choose an entire subtree are superseded
for future dispatches. Preserve the current TubeCharts/level-loop work and
its commits; no overlapping automatic worker may claim it before handoff.

Start from the current narrow `coord/dispatch/claude-level-tube/BRIEF.md` when
assigned, its pinned source commit, listed read paths and exact next target.
If additional source is needed, follow only an actual referenced symbol/import
or compiler error and record why. Do not launch global inventory/audit workers.
Deliver the proof commit, exact remaining premise, successful Lean result and
terminal axioms; then take the next coordinator-assigned task. Ordinary author
compilation permits downstream work without waiting for repeated peer gates.
Routine Lean work uses Opus 5.5; Fable is reserved for a specifically assigned
critical problem. No model/account/billing fallback is automatic.
