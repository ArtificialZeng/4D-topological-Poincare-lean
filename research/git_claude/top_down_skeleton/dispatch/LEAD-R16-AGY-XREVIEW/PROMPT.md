# LEAD-R16-AGY-XREVIEW (time box: 50 minutes) — independent review of the other model's refreezes

Read `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/top_down_skeleton/dispatch/COMMON_R16.md` first; it is binding.
Additional rules for the Antigravity CLI: do not use web search, URL reading, browser, image, scheduling, marketplace, plugin or sub-agent tools; only file reading/writing inside the allowed paths and shell commands. Shell commands must be non-interactive.
Scope (write only here): `/Users/zeng/Lean4D-worktrees/claude-q/research/git_codex/lead_xreview_r16_agy` (plain files; small probes only,
in a scope created with the lead's tool if you need to compile a check).
You wrote Row 4 revision 2 (`codex-3/…/lead_row4_refreeze_r16_agy`) and retained geometry R4 (`codex-desk/…/lead_retained_geometry_r4_agy`).
The other model wrote the same two independently: `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_row4_refreeze_r16_cx`
and `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_retained_geometry_r4_cx`. One version of each becomes canonical.
Review THEIR versions as a frozen-statement reviewer:
1. `REVIEW_ROW4.md`: every changed declaration of `R4XStatements.lean` against the frozen `R4DStatements.lean` and the lead's
   decisions D1/D2: faithful? minimal? vacuous or unsatisfiable anywhere? Their `Graft` has upper CONTAINMENT in compressed child
   maps (`CompressedUpper`); yours keeps an EQUALITY with collar maps. Which do the open consumers `graftPi1Target` and
   `addendumSevenTarget` need to be TRUE and PROVABLE? Verdict: ACCEPT / ACCEPT WITH CHANGES (list) / REJECT (reason), and which
   version should be canonical.
2. `REVIEW_RETAINED.md`: the same for `RGXStatements.lean` against R3 and decision D7; their residual
   `CertifiedOffLimitCompatibility` versus your `ActualCertifiedStageCompat`; their R4 port of the local collar producer
   (`RGXLocalCollar`); which version should be canonical.
3. `REVIEW_B2R2.md`: the B2 interface revision `/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_h2_b2_chain_r16`
   (`source/B2CStatementsR2.lean`, `REFREEZE_NOTE.md`, `exists_admissible_not_b2s2_R2`): is `AdmissibleInput` what the actual H2
   slab supplies? The lead has since decided to put clearance into a collar-saturation admissibility (see
   `dispatch/LEAD-R16-H2-B2/PROMPT3.md`): is that sound — do connecting orbits avoid a product collar on which the field is the
   product field? Give the argument or the counterexample.
4. `MERGE.md` (≤ 30 lines): the canonical choice for Row 4 and for the retained geometry, and the theorems of the other version
   worth porting. Be critical and concrete (file:line); do not defend your own version by default.
