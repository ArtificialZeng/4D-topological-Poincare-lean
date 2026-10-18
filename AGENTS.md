# ChatGPT project context

This directory is a local mirror of the ChatGPT project “Lean形式化”.

- Treat every file under `sources/` as read-only reference material.
- Do not edit, rename, move, or delete synced project files.
- These files may be replaced the next time a task is created from this ChatGPT project.


## Project instructions

This project has no custom instructions.

## Git collaboration instructions (2026-10-18)

Read and obey `docs/GOAL_AND_RULES.md`, `docs/COLLABORATION.md` and the current assigned task packet before editing. Consult only the relevant sections of `docs/PROJECT_STATE.md`, `docs/PROOF_DAG.md` and the task registry; do not rescan the whole project for a bounded proof task. These shared documents are also referenced by CLAUDE.md. Codex and Claude are equal proof engineers; integration is an administrative role. No Claude GUI/session control. Preserve synced sources.

## Coordinator-owned dispatch — user update 2026-10-19

Codex owns task allocation, priorities and integration for Codex, Claude and
DeepSeek. Workers implement the exact assigned obligation and may challenge
its mathematics, but do not independently expand into another subtree. Use
`docs/BOUNDED_PROOF_DISPATCH.md` and the named `coord/dispatch/` packet. Read
the minimum listed context plus directly required imports; stop at the handoff
point. Existing active WIP is preserved and not duplicated. No authority to
weaken a theorem, fabricate acceptance, overwrite another worktree or spend
unapproved API funds is conferred by this allocation policy.
