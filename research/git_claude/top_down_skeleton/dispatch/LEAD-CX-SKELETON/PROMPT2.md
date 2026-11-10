# LEAD-CX-SKELETON, revision 2 (follow-up from the lead, 2026-11-11)

Your skeleton was committed (`agent/codex-4 a43a6b24f`) and independently reviewed:
`/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_review_skeleton/REVIEW.md` (read it completely first). Verdicts: H7–H9 FAITHFUL; H1, H2, H4, H5, H6 DESIGN_GAP; H3 TOO_STRONG.
Boundaries (no sandbox, binding): write ONLY inside the scope named below; everything else is read-only; no Git state changes; no installs, config or environment edits, no sub-agents; Lean 4.35.0 through `python3 environment/build.py <Module>` (official) and `python3 dev/probe/run.py dev/probe/X.lean [X.olean]` (probe), caps 240 s / 8 GiB; no `sorry`/`admit`/new axioms; three strikes per module (three failed official builds or fifteen failed probes, then stop and record). The original theorem stays INCOMPLETE; these are statements and small conditional lemmas, not existence theorems.
Scope: `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_section10_skeleton` (yours). Keep every
revision 1 file byte-identical; add revision 2 as NEW modules (suffix `R2`) and new documents.

Task: revision 2 of the skeleton, applying the review's table "Findings by severity and concrete fixes":
1. H3: the augmented pairing interface exactly as in the review's design package 2 ("Correct the augmented X pairing
   interface": honest X ascending spheres plus the actual K⁺/K⁻ component indices, the integral intersection map on
   that index set, nonsingularity of the augmented map; no `Xthree = Xtwo`; the identification with the exchanged
   chunk's boundary map as a separate OPEN statement).
2. "Lost chosen witnesses": returned handles as a Type-level indexed record; H5 indexed by that record, H6 by the
   actual isotopy and traces (or explicit compatibility equalities about those very maps).
3. The vacuous raw action (the identity `GrandIsotopy` must no longer satisfy the fields), the control endpoint
   (closed tails), the stale description of `candidate_cassonHandle_standard` (quote the actual definition), the LOW
   scope note on H8.
4. Leave to OTHER sessions, and only reference by name: the compact triad interface (review package 1) and the
   framed threading/return contract (review package 3). Mark those fields as supplied by the scopes
   `lead_triad_interface` and `lead_threading_contract`.
5. `SKELETON_R2.md` (table: node, what changed against revision 1 and why, remaining DESIGN-OPEN items), the audit
   for the new modules, `REPORT.md`/`HANDOFF.md` updated. Statements only; prove only links that are provable.
Final message: status, exit codes, `HANDOFF.md` path.
