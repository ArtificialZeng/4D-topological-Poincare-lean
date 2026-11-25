# LEAD-R18-B — CONTINUATION 1 (same brief, same scope, same rules)

You are continuing your own run of `LEAD-R18-B` in the same conversation. Everything in your brief (`PROMPT.md` of this
task) and in `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/top_down_skeleton/dispatch/COMMON_R18.md` stays
binding — including the paired-run rule: every directory named `lead_r18_*` other than your own scope is OFF LIMITS.

- Scope (the only place you write): `/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_r18_h2_a3_c`
- Time box of this continuation: 60 minutes, hard, measured from your first command now. If you close everything
  earlier, stop and report at once: the time is measured.
- Targets: unchanged — T1 `Poincare4D.H2N.yChamber_collarData_exists`, T2 `Poincare4D.H2N.qChamber_collarData_exists`,
  T3 `Poincare4D.H2N.a3_on_jointR2`, with exactly the types of the brief.

## What to do

Start from your own `HANDOFF.md` and `PROGRESS.md`. Do NOT rebuild, edit or re-probe a module that already has an official
exit-0 receipt. Finish the chain: probe and officially build your remaining modules until T1–T3 are built, then run your
audit probe.

## Rules restated

- The machine is still slow (cap 900 s per probe or build). A probe that the cap killed is split, not rerun unchanged;
  only an OFFICIAL BUILD that timed out under load may be retried once unchanged (COMMON §4).
- Honest classes (COMMON §3.6, §6). First line `CLOSED` only if T1, T2 and T3 are official exit-0 theorems with exactly
  the types of the brief. `REDUCED` means a COMPILED conditional theorem of yours whose every remaining hypothesis is
  named; built modules without the targets make the first line `NOT DONE`. Drafts and passing probes are NOT BUILT.
- At 80% of the box start nothing new: update `HANDOFF.md`, send the final message.

## Final message

As in COMMON §6, for the state reached in both legs together.
