# LEAD-CL-ROW4-DESIGN (lead: Claude Opus 5.5, 2026-11-13): Theorem 5.1 row 4 — Freedman Theorems 4.1–4.4 on the corrected carrier (design, statement freeze, bounded proofs)

You are Claude (Fable 5.2), a design author and prover under the lead of the Lean 4.35.0 formalization of Freedman's proof of the
4-dimensional topological Poincaré conjecture. Non-interactive run: nobody answers questions; when blocked, write `HANDOFF.md` and stop.
Row 4 of the Theorem 5.1 chain (3-stage reembedding, Theorems 4.1–4.4, F:1223–1420) is the last DESIGN-OPEN row before rows 5–8. Its
statement package (revision 2) is frozen and reviewed; the PROOF route below it is not designed: the B-chain `A9 → B4 → B5 → B6 → … → B12`.

## Boundaries (binding)
- Write ONLY inside `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_row4_design`. Everything else is read-only. No Git commands
  that change state, no installs, no network, no environment edits, no sub-agents, no other sessions.
- Lean only through `python3 environment/build.py <Module>` (official) and `python3 dev/probe/run.py dev/probe/X.lean` (probe). Environment
  prepared by the lead (the row-3 revision-2 environment): `dev/probe/Imp.lean` imports `R34IntersectionDefs`, `R34Row3R2`, `R34Row4R2`,
  `R3v2Transfer`, `R3v2GeometryTopology` and resolves `theorem41Target`, `cleanCollarTarget` (run 002 exit 0). Caps 240 s / 8 GiB. Prefix
  modules with `R4D`. Only receipts in `build/`. Tool outputs ≤ 8 KB.
- No `sorry`, `admit`, `sorryAx`, `unsafe`, `partial`, `implemented_by`, `native_decide`, no new axioms; only `propext`, `Classical.choice`,
  `Quot.sound`. Audits walk the constant closure and throw on unknown constants. `HANDOFF.md` FIRST and after every deliverable (API errors
  ended earlier sessions before they wrote anything). Three strikes per module. Never edit a frozen file of another scope.
- Freedman text: `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/sources/freedman1982.txt` (`grep -n`;
  Lemma 3.1 at F:1059–1130 and its Addendum; Theorem 4.1 at F:1223, proof F:1321–1327; Theorems 4.2–4.4 and the collar F:1328–1420).
- The original theorem is INCOMPLETE. Report exactly what is proved; a conditional result is reported with its hypotheses.

## Where it stands (read in this order; only what you need)
1. Revision-1 design `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_thm51_rows34`: `SPEC.md` (§ rows 4.1–4.9 of the paper map,
   l. ~59–110) and `PROOF_DAG.md` (rows A9, B2–B12; "Not ready for any prover: A9, B5, B8–B10 need further design; I did not find the
   intersection-number layer they require").
2. Frozen revision 2 `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_thm51_rows34_r2`: `source/R34Row4R2.lean`
   (`theorem41Target` … `theorem44Target`, `embeddedShadowTarget`, `cleanCollarTarget`, `CorrectedAnnulus`, `ImmersedCleanCollar`,
   `rootNormalizationTarget`, `connectedExteriorNormalizationTarget`), `source/R34IntersectionDefs.lean` (the intersection-number layer that
   revision 1 lacked: honest transverse planes, group-ring pairing), `REPORT.md` (incl. the prose-only `TerminalRow4Reduction`).
3. Its review `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_review_rows34_r2/REVIEW.md` (PASS_WITH_SCOPE; B0 consumer pin; item-5
   obligations OPEN).
4. Row 3 revision 2 (proved, author-verified) `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/lead_rows34_row3_r2` (`R3v2Transfer`,
   `R3v2GeometryTopology`, `R3v2GeometryCharts`): what row 4 receives.
5. Existing machinery to search before designing anything new: `GeometricDualMeridian.loop_nullhomotopic`, `tubeMeridian_last_kills`,
   `core_reembedding`, `ActualNormalCassonMove`, `RelativeCoreMove`, `ConnectedWhitneyMove`, `PlacementSuppliersR3.correctedCalibration`,
   `InternalTower`, `GeometricTower`, `complementStageMap`.

## Deliverables (in order; `HANDOFF.md` after each)
1. `SPEC.md`: Theorems 4.1–4.4 on the corrected carrier, step by step in Freedman (page/line): the algebraic dual (3.11), Lemma 3.1 (Casson
   moves turning an algebraic dual into a geometric one, π₁-negligibility) and its Addendum, "a regular neighbourhood of `C₁ − C₃¹` is a
   tower" (B5), the clean collar and its iteration, the terminal reduction. For each step: which frozen revision-2 target it serves, what
   exists in the libraries (exact names), what is missing, and what would be a conclusion in disguise.
2. Freeze the missing intermediate statements (`R4DStatements.lean`, official compile, `STATEMENT_FREEZE.sha256`): A9 (the algebraic-dual
   statement on `R34IntersectionDefs`), B4 (Lemma 3.1 on the corrected carrier), B5, B8–B10, and the terminal reduction as a Lean `Prop`
   (currently prose). Phrase each for a Codex worker: explicit domains, ≤ 400-line proofs, no arbitrary input class where Freedman uses a
   specific object. Sanity (`R4DSanity.lean`): a trivial honest instance where possible and one false variant rejected (COMPILED).
3. Prove the assembly reductions to the frozen revision-2 targets (`theorem41Target` … `theorem44Target`, `cleanCollarTarget`) from your
   intermediate statements if each is ≤ ~500 lines, then whatever leaf is bounded (≤ ~800 lines in total), starting with the one that
   removes the most risk.
4. `PROOF_DAG.md` to leaves with sizes and weaker-prover suitability (Codex: frozen statement + route; DeepSeek: Mathlib-level only), throwing
   audit `R4DAudit`, `REPORT.md`, `HANDOFF.md`. Final message: status per deliverable, official exit codes, `HANDOFF.md` path.
