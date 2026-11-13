# LEAD-CL-REVIEW-H2-R5 (lead: Claude Opus 5.5, 2026-11-13): independent review of the §10 H2 export on triad R5.1

You are Claude (Opus 5.5), an independent REVIEWER under the lead of the Lean 4.35.0 formalization of Freedman's proof of the
4-dimensional topological Poincaré conjecture (Freedman 1982, §10). Non-interactive run: nobody answers questions; when blocked, write
`HANDOFF.md` and stop. You did not write the reviewed package; judge it, do not repair it.

## Boundaries (binding)
- Write ONLY inside `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_review_h2_r5`. Everything else is read-only. No Git
  commands that change state, no installs, no network, no environment edits, no sub-agents, no other sessions.
- Lean only through `python3 dev/probe/run.py dev/probe/X.lean` and `python3 environment/build.py <Module>`. Environment tested:
  `dev/probe/Imp.lean` imports `H2R5Target`, `H2R5Lemmas`, `H2R5Sanity`, `H2R5Reindex` (run 001 exit 0). Caps 240 s / 8 GiB. Prefix `RevH2`.
  Small tool outputs (≤ 8 KB). No `sorry` in compiled checks. Label claims **COMPILED** or **ARGUED**. Write `HANDOFF.md` early.
- Freedman text: `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/sources/freedman1982.txt` (`grep -n`).

## Reviewed package
`/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_h2_export_r5` (author Fable 5.2; committed `da455c941`; accepted by the lead's
gate `AcceptH2ExportR5` for `h2TargetR3_of_h2TargetR5` only; frozen `source/H2R5Target.lean`, sha256 prefix `a247ee73e7718909`):
`SPEC.md`, `REINDEX.md`, `PROOF_DAG.md`, `REPORT.md`, `HANDOFF.md`, `H2R5Target.lean` (`CanonicalPresentationR5`, `CollarSlabEquivalence`,
`SmoothRealizationR5`, `PresentationExportR5`, `classToTailTarget5`, `chunkMorseProvenanceTarget`, `inTailTarget5`, `slabFacesTarget5`,
`BlueprintR5`, `Bexport5`/`Xexport5`, `H2TargetR5`), `H2R5Lemmas.lean`, `H2R5Sanity.lean`, the port copies `H2R5Port*` and `H2R5Reindex.lean`.
Prior reviews it answers: `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_review_s10_export_r4/REVIEW.md` (R4 export,
BLOCKER) and `…/lead_review_triad_r5/REVIEW.md` (R5, S1: chunk identity up to collar/slab equivalence).

## Questions (verdict PASS / PASS_WITH_SCOPE / MAJOR / BLOCKER each)
1. Can an honest §10 chunk with handles inhabit `PresentationExportR5` (core + `CollarSlabEquivalence` + `SmoothRealizationR5`)? Any field
   no honest chunk satisfies (COMPILED derivation of `False` if so)? Is "the export forces legacy chunks to have disjoint faces" harmless?
2. `classToTailTarget5` (homology comparison through an enlarged pair with an H₃-bijective inclusion): faithful to Freedman's
   class-to-tail comparison (page/line), and genuinely weaker than the R4 form (the author compiled R4 ⇒ R5)?
3. `chunkMorseProvenanceTarget`: a real tie to the SAME `R` (a sandwich between two levels of `R.function`), not vacuous, not a disguised
   conclusion? Is it enough for H3 (which needs the chunk's own handle structure, not R's)?
4. The slab convention the author left undecided (Diagram 10.7 is missing from the text): read the surrounding text (F:3640–3740) and
   recommend one convention with reasons.
5. `REINDEX.md`: is the `BlueprintR3 E` → `BlueprintCore E` re-indexing sound for all twelve consumer files (spot-check by COMPILING one
   port against its original), and is deleting the two named lemmas justified?
Deliverables: `REVIEW.md` (verdict table first; findings with file:line and labels; required changes), `HANDOFF.md`.
Final message: overall verdict, `HANDOFF.md` path.
