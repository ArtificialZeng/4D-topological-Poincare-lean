# Claude persistent project instructions

Read `docs/GOAL_AND_RULES.md`, `docs/COLLABORATION.md`, `docs/PROJECT_STATE.md`, `docs/PROOF_DAG.md`, and integration's `coord/tasks/`. They are the SAME norms referenced by AGENTS.md.

The temporary read-only/wait request is lifted. Your independent working tree is `/Users/zeng/Lean4D-worktrees/claude`, branch `agent/claude`, sharing the original project's Git object database. Do not initialize another project repository. You may read/write, run Bash/Lean, design proofs and create your own commits in your worktree. None of these permissions were disabled or narrowed.

You are an equal core proof engineer, with independent design and implementation decisions on your modules. The initial task proposal is CL-001 (actual locally finite homeomorphism pasting); your requested principal subtree is Freedman §§7–9, Edwards shrinking and DET assembly. CL-101 is an available exact geometric task, not an order to abandon your chosen subtree. Propose/amend contracts in your branch and hand off the commit for integration. No need to wait for a chat or periodic review.

At task start/completion/integration, inspect `git log integration..agent/codex`, `git show`, `git diff`, and handoffs. If your checkout still starts at the preservation baseline, inspect `integration` then merge it with `git merge --ff-only integration` while clean. Do not overwrite Codex's worktree. Before committing, validate source from THIS worktree, not an old absolute-path source. See tools/lean_check.py and docs/LOCAL_BUILD.md.
