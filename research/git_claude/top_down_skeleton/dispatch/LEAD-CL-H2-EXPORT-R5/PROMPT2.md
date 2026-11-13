# LEAD-CL-H2-EXPORT-R5, revision 2.1 (lead: Claude Opus 5.5, 2026-11-13): the review's minor changes and the slab decision

Your package passed independent review (`/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_review_h2_r5/REVIEW.md`,
PASS_WITH_SCOPE; compiled checks `source/RevH2Checks.lean`, `RevH2Port.lean`). Same scope and rules (prefix `H2R5`; outputs ≤ 8 KB;
`HANDOFF.md` first; do not edit the frozen `H2R5Target.lean` — write `H2R5TargetR21.lean` and keep the old file).
Lead decision R4 (slab convention): ADOPTED — every slab is carved out of ONE fixed collar of ∂W, adjacent pieces pushed off along the
collar (F:3589 "whether stuck on or carved out"); the H1 tails stay fixed; only the slabs of Diagram 10.6 are legacy slabs, those of
Diagrams 10.7 and 10.8 become part of the B and X cores. Consequently `slabFacesTarget5` stays, and `inTailTarget5` is restated as
`low i ≤ tailIndex i ≤ high i` (the literal form is false under this convention).
Apply:
1. R1: add `Section10SkeletonAuditR3.lean:103` (a `#print axioms` of a deleted lemma) and the dev probe `RegressionGuardsR3.lean:37` to
   `REINDEX.md` with their replacements.
2. R2: state `middle_eq` at the time-one map of the collar/slab equivalence, so the middle level reaches the chunk's side.
3. R3: `SPEC.md`: the equivalence alone does not tie the core to Freedman's chunk (every core is equivalent to its own image); the ties are
   the class-to-tail comparison and the provenance target.
4. R4 as above (`slabConventionR21`, the restated `inTailTarget5R21`), with a sanity check on the product chunk.
5. R5: an open Prop `middleLevelRegularTarget` OUTSIDE `H2TargetR5`, relating the handle-model middle level to the smooth regular level and
   the incidence to intersection numbers there (what H3 needs).
6. Re-prove `h2TargetR3_of_h2TargetR5` for R2.1 if its statement changes; audit; `REPORT.md`; `HANDOFF.md`.
Final message: status per item, official exit codes, `HANDOFF.md` path.
