# LEAD-R16-CX-XREVIEW (time box: 50 minutes) — independent review of the other model's two refreezes

Read `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/top_down_skeleton/dispatch/COMMON_R16.md` first; it is binding.
Scope (write only here): `/Users/zeng/Lean4D-worktrees/claude-q/research/git_codex/lead_xreview_r16_cx` (plain files; small probes only,
in a scope created with the lead's tool if you need to compile a check).
You wrote Row 4 revision 2 (`codex-2/…/lead_row4_refreeze_r16_cx`) and retained geometry R4 (`codex-4/…/lead_retained_geometry_r4_cx`).
The other model wrote the same two independently: `/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_row4_refreeze_r16_agy`
and `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/lead_retained_geometry_r4_agy`. One version of each becomes canonical.
Review THEIR versions as a frozen-statement reviewer (frozen targets must be reviewed independently before proofs build on them):
1. `REVIEW_ROW4.md`: every changed declaration of `R4AStatements.lean` against the frozen `R4DStatements.lean` and the lead's
   decisions D1/D2: faithful? minimal? vacuous or unsatisfiable anywhere? Their `Graft` keeps an EQUALITY with collar maps
   (embedding, range, spine agreement, boundary avoidance); yours has CONTAINMENT. Which do the open consumers
   `graftPi1Target` and `addendumSevenTarget` need to be TRUE and PROVABLE? Is their `Graft` inhabited by the actual placement
   as far as proved? Verdict: ACCEPT / ACCEPT WITH CHANGES (list) / REJECT (reason), and which version should be canonical.
2. `REVIEW_RETAINED.md`: the same for `RGAStatements.lean` against R3 and decision D7, including whether the extra frozen
   statements (`SourcePlacementR4`, `CollarLiftR4`, `ControlledSBPlacementR4`) are verbatim ports; their residual
   `ActualCertifiedStageCompat` versus your `CertifiedOffLimitCompatibility`; which version should be canonical.
3. `MERGE.md` (≤ 30 lines): for each of the two, the canonical choice and the exact list of theorems of the other version worth
   porting onto it. Be critical and concrete (file:line); do not defend your own version by default.
