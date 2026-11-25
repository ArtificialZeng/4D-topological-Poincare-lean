# LEAD-R18-C — CONTINUATION 1 (same brief, same scope, same rules)

You are continuing your own run of `LEAD-R18-C` in the same conversation. Everything in your brief
(`PROMPT.md` of this task) and in
`/Users/zeng/Lean4D-worktrees/claude/research/git_claude/top_down_skeleton/dispatch/COMMON_R18.md` stays binding.

- Scope (the only place you write): `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/lead_r18_h3_pkg_n`
- Time box of this continuation: 180 minutes, hard, measured from your first command now. If you close everything
  earlier, stop and report at once.
- Targets: unchanged — T1 `Poincare4D.H3Y.activePackageR5F_inhabited`, T2 the closed scene and package with
  `bActiveModel_is_active`, T3 `Poincare4D.H3Y.bActiveModel_obstruction_free`, with exactly the types of the brief.

## What to do

1. Start from your own `HANDOFF.md` and `PROGRESS.md`. Do NOT rebuild, edit or re-probe a module that already has an
   official exit-0 receipt.
2. Continue the build chain in dependency order: probe, then official build, module by module, until T1–T3 are built.
3. If a contract clause turns out to be unsatisfiable by any B-active scene, the compiled refutation is a full result
   (`REFUTED`), as the brief says.

## Rules restated (they were strained in the first leg of this round)

- The machine is still slow: an import alone costs several minutes, and the cap is still 900 s per probe or build. A probe
  that the cap killed is NOT rerun unchanged: split it (fewer modules or fewer declarations per probe) so that it finishes.
  Only an OFFICIAL BUILD that timed out under load may be retried once unchanged (COMMON §4).
- Honest classes (COMMON §3.6, §6). The first line of your final message is `CLOSED` only if T1, T2 and T3 are official
  exit-0 results with exactly the types of the brief. `REDUCED` means a COMPILED conditional theorem whose every remaining
  hypothesis is named; modules that are built while the targets are not make the first line `NOT DONE` (then say how many
  modules of the chain are officially built). Drafts and passing probes are NOT BUILT.
- At 80% of the box start nothing new: finish the module in hand, update `HANDOFF.md`, send the final message.

## Final message

As in COMMON §6, for the state reached in both legs together: each of T1–T3 with its class, the officially built modules
with receipts, the unbuilt ones, the honesty label of the brief (a MODEL; closes no leaf of H3), and the path of
`HANDOFF.md`.
