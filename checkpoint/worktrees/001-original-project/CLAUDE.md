# Git migration is complete: temporary wait lifted

Preservation baseline: 611ef5cffea2c42b666ac9d690cf3b0d47e70126.
Open `/Users/zeng/Lean4D-worktrees/claude`, branch `agent/claude`. The common integration worktree is `/Users/zeng/Lean4D-worktrees/integration`; its shared docs and task contracts are authoritative. This original directory stays as the preserved main checkout.

Claude is an equal independent core proof engineer and may immediately design, write, compile and commit in its own worktree. The temporary read-only/wait coordination request is explicitly lifted. No file, Bash, Lean or Git permissions were disabled. No recurring review and no Codex control of Claude Desktop/session.

Read the integration version of CLAUDE.md/AGENTS.md and docs/GOAL_AND_RULES.md, docs/COLLABORATION.md; they share one proof objective. Inspect `git show integration:CLAUDE.md` from any worktree, then merge integration when your own working tree is clean. First proposal CL-001 and substantial shrinking/DET ownership are in coord/tasks; Claude can propose changes by its own Git commit.
