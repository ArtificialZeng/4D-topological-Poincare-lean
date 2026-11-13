# HANDOFF — LEAD-CL-REVIEW-S10R4

Status: DONE. The original theorem `poincare_4d_topological` is INCOMPLETE.

Overall verdict: **BLOCKER** for adopting `S10R4ExportTarget` as the H2 port. Leaving the old export is justified.
- Q1 MAJOR: the ambient smoothness of `final` is dropped without mention, and R4 does not force the drop. Side support is removed.
- Q2 BLOCKER: on F:3568–3570, 3637–3639 and 3611–3613, Freedman's B/X chunks have sides/corners. Side-free R4 cannot export them
  (COMPILED: an export forces disjoint faces and an empty side). So `H2ExportTargetR4` is unsatisfiable by honest data (ARGUED). Further:
  `classToTailTarget`'s literal map of pairs is brittle, `in_tail` and `slab_faces` are at risk, and `in_stage` is automatic (COMPILED).
- Q3 PASS_WITH_SCOPE: `CornerGerm` is honest (ARGUED) and the obstruction is broader than cancelling pairs.
- Q4 PASS_WITH_SCOPE: the claim is confirmed. The missed files and lines are listed in REVIEW.md F6.

Evidence: `build/RevS10Checks-001.json` (exit 0), `source/RevS10Checks.lean`, probe runs 002–007 (006 failed on a namespace typo).
Next owner: the triad supplier, for a side-boundary extension of R4. Then the §10 author restates the export and the H2 target on it.
