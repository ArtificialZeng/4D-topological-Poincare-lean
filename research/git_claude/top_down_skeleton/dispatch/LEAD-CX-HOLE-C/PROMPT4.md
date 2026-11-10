# LEAD-CX-H10B (follow-up from the lead, 2026-11-11): the ideal design inside the standard open 2-handle

Your phase 1 is committed (`agent/codex-2 54367ae20`); a separate session reviews (a), (c1), (c2) now. Your fallback
judgement on (b) is accepted as the starting point: the definitions are missing. This task is to SUPPLY them.
Boundaries as before (no sandbox, binding): write ONLY inside the NEW scope
`/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_ideal_handle_model` (prepared: same environment, your
phase 1 objects on the path); everything else read-only (the review scope `lead_review_whole_model` included: do
not read it); no Git state changes; no `sorry`/`admit`/axioms; three strikes per module. Definitions and
statements only; no proofs of the frozen statements.

Read first:
- Freedman 1982 §6 (the design in the standard handle: the Cantor set of radii, the gaps, the three types of
  decomposition elements, the "central" element and the collar of the attaching region), §8 Theorem 8.1 and its
  proof outline, and Theorem 1.1 with Addendum A (p. 361):
  `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/sources/freedman1982.txt`.
- What the consumer of the α and β sides needs (being written now by another session; read it if it exists when
  you start, otherwise use the review it comes from):
  `/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_threading_contract/CONSUMER_OF_ROWS_8_10.md`,
  `/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_review_skeleton/REVIEW.md` ("Exact entry point for Casson
  standardness").
- The existing standard-handle objects: `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/core_casson_target/CandidateTargets.lean`
  (`StandardOpenHandle`, `CandidatePairStandard`, `CandidateMarkedStandard`), the root family of
  `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/actual_design_decomposition/source/`, and the adapter with its
  review: `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_ideal_adapter/SPEC.md`,
  `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_review_adapter/REVIEW.md` (finding 1 and (e) 2: the
  heightwise branch comparison is the substantive gap after the adapter).

Deliver:
1. `SPEC.md`: (i) Freedman's picture in coordinates: the standard open handle, where the design sits, what the
   radial (Cantor) coordinate, the angle and the normal plane are; the precise map from the relevant part of
   `Ambient = Real.Angle × ℝ × ℂ` into the handle; which heights and norms of `Ambient` are inside the handle and what
   lies outside the image (the central region, the collar of the attaching region). (ii) The type III element:
   Freedman's definition, sentence and page; its description in these coordinates. (iii) The full decomposition
   `D(α)` and Theorem 8.1 in words, and how it follows from: the Ambient statements (c1), (c2) of your phase 1, plus
   exactly which NEW facts (name each: for example "the type III element is cellular/has a star-like chart",
   "the collar is untouched"). (iv) The branch question: your ideal path design repeats one tree over Cantor cells;
   say what Freedman's design needs (which tree at which gap) and what the comparison leaf "heightwise branch
   comparison" must state.
2. Lean definition and statement modules, officially compiled, hashes in `TARGET_FREEZE.sha256`: the handle model
   and the chart of item (i) as explicit definitions (no structure field that is a conclusion in disguise); the type
   III element as an explicit set; the decomposition relation of `D(α)` on the handle; the statement of Theorem 8.1
   for the ideal design (`idealTheorem81Target`), relative to the collar; and the conditional reduction statement
   "Ambient statements + named new facts ⟹ `idealTheorem81Target`" as a target (not proved).
3. A non-vacuity sanity module (proved): the chart is injective and open on the stated domain, the type III set is
   nonempty and disjoint from the images of the tubes; whatever small facts make the definitions trustworthy.
4. `PROOF_DAG.md` with honest size estimates, and `HANDOFF.md` (status, hashes, three points for the reviewer).
If a definition cannot be fixed without a mathematical decision that Freedman's text leaves open, state the
alternatives and choose one, with the reason. STOP after item 4. Final message: status, exit codes, path.
