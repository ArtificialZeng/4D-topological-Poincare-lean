# LEAD-R17-H1-I4R24 — packet SENT BACK by the lead's gate: one fix, nothing else (time box 30 minutes)

Your packet was NOT accepted. The gate (AcceptR17I4R24OneLeaf) passed every exact-type and closure check but rejected the
packet for one constant, as rule 2 of
`/Users/zeng/Lean4D-worktrees/claude/research/git_claude/top_down_skeleton/dispatch/COMMON_R17.md` says it must:

    Unsafe/partial/implementedBy: _private.I4UDisk1Straighten.0.Poincare4D.H1.Handle.I4U.scanU1._unsafe_rec

`scanU1` in `source/I4UDisk1Straighten.lean` is defined by well-founded recursion (`termination_by` / a non-structural
recursive call), which leaves an `_unsafe_rec` constant. Your own audit reported "zero forbidden tokens": a token search does
not see this — an audit must walk the constants of every owned module and reject any name ending in `_unsafe_rec`, any
`unsafe`/`partial` constant and any `implemented_by`.

Scope (unchanged, the only place you write): `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_r17_h1_i4_r24`.

Do exactly this:
1. Rewrite `scanU1` (and any other definition of your 13 modules with the same defect — check all of them, not only this
   one) by STRUCTURAL recursion or explicit fuel. Do not change any statement of a theorem that other modules or the gate
   roots use; the gate roots and their exact types stay as they are.
2. Rebuild officially `I4UDisk1Straighten` and then, in dependency order, EVERY module of the scope that imports it directly
   or transitively — their objects were compiled against the old module and are stale. One probe before each official build.
3. Re-run an audit that walks all constants of all 13 modules (names ending in `_unsafe_rec`, `isUnsafe`, `isPartial`,
   `implemented_by`, axioms outside the standard three) and keep its probe output under `dev/`.
4. Append to `PROGRESS.md` and correct the audit sentence in `HANDOFF.md`.

Nothing else in this run: no new theorem, no new statement, no work on the last leaf. Final message (≤ 8 lines), first line
`FIXED` or `NOT FIXED`, then the list of modules rebuilt with their new receipts.
