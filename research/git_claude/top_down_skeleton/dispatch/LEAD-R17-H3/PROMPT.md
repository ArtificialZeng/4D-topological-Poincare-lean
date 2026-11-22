# LEAD-R17-H3 — H3: settle the three open design points, freeze the final statements R5F, exhibit a B-active inhabitant

Read first, completely, and obey: `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/top_down_skeleton/dispatch/COMMON_R17.md`.

- Scope (the only place you write): `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/lead_h3_chain_r16/agy4`
  (created by the lead on the accepted H3 environment; import probe `dev/probe/LeadImport.lean`, run 001, passed).
- Module prefix `H3Y`; namespace `Poincare4D.H3Y`. HARD TIME BOX: 120 minutes; final message by minute 115.

## Direction

H3 (the third frame of Freedman's §10: the middle level, the B and X systems, the towers, the pass) is where most of the
remaining proof lives — today's audit showed that ledger rows 5–7 reach the theorem only through H3/H4 leaves. But H3's
statements are NOT final, and nothing may be proved on statements that are not final. This lane makes them final.

Read, in this order (all read-only):
- `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/lead_h3_chain_r16/HANDOFF.md`, `LEAVES_H3.md` (11 open groups),
  `CHANGES_H3_R5.md`, `source/H3XStatementsR5Final.lean` (compiled, pinned, NOT frozen as final: no anchored B-active
  inhabitant of `CanonicalPackageR5`);
- the independent audit of the same design: `/Users/zeng/Lean4D-worktrees/claude-q/research/git_codex/lead_h3_chain_r16_agy/H3_AUDIT.md`
  (four H3d obstructions, a slab-count case, the `minActive4` model);
- the master frame's view: `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_h7_first_seam_r16/MASTER_R4.md` and the
  module `H345SanityR4` in its `r4/source` (`live_empty_at_nonconstant_characteristic`);
- what the neighbours need from H3 (accepted today): row 10's `FOR_MASTER.md` in
  `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_row10_frame_r16/continuation8` (the adapter must supply
  `frame_in_tower` and the closed frame), row 11's `FOR_ROW10.md` in
  `/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_row11_frame_r16/continuation5`, and the rows 5–7 tables of
  `/Users/zeng/Lean4D-worktrees/claude-q/research/git_codex/lead_r17_residual_audit/RESIDUALS.md`.
Freedman's text, cited by line: `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/sources/freedman1982.txt`.

## The three design points — yours to settle with compiled evidence and the text

1. **Heights.** The B-active certificate of the master frame is EMPTY whenever two canonical heights at fixed H2
   characteristic marks differ (`live_empty_at_nonconstant_characteristic`), because H3d asks a constant N7 height; the audit
   has `h3d_empty_of_nonconstant_{N7,M1,M2}_height`. Decide from Freedman §10 (cite the lines): is the constant-height law
   right — then say which H2 field must normalise the marks to one height — or is H3d over-strong — then state the law per
   handle or per level. Repair it in the final statement.
2. **Whitney framing.** Row 11 proved that the H4 output does not determine the framing winding. THE LEAD DECIDES (a decision
   taken at the pause and confirmed now): the framing comparison — the prescribed parallel of the attaching circle, linking
   number zero, Freedman l. 3372–3379 — is a DATUM OF THE SELECTED TOWERS in H3d. Add it to the towers of the final statement
   in the form that `H345.R4.H4WhitneyFramingLeaf` and row 10's `H4WhitneyFramingCert` can consume, and say in
   `FOR_MASTER.md` exactly which field each of them reads.
3. **Inhabitance.** A statement family with no inhabitant of its package type is not final. Exhibit a B-ACTIVE package as a
   compiled term: a connected middle, at least five slabs, one B1 tower with two physical hits, heights as decided in 1, the
   framing datum of 2. The ACTUAL anchored package has no producer yet (H2 is open), so this inhabitant is necessarily a
   MODEL — say so in every sentence about it; it rules out a contradictory contract, it is not progress on the actual object.

## Targets, in order

**T1 (at most 45 minutes).** Points 1 and 2 decided, each with its line citation and its compiled obstruction or check;
`source/H3YStatementsR5F.lean` built officially; `CHANGES_R5F.md` with one line per known obstruction — the audit's four H3d
obstructions, the slab-count case, the master frame's `live_empty_at_nonconstant_characteristic`, the IDENT sign obstruction
of the previous worker — each mapped to the field of R5F that blocks it.

**T2.** The B-active MODEL inhabitant of the R5F package (gate root `Poincare4D.H3Y.bActiveModelPackageR5F` or the name you
choose and report), and a compiled check that none of the obstructions listed in `CHANGES_R5F.md` applies to it.

**T3.** The reduction re-proved on R5F (rule 3.5): the R5F analogue of `H3X.h3Target_of_named_leaves` to the SAME frozen H3
target that the master frame consumes — or, if the master frame's H3 input itself must change because of points 1–2, the
exact change, stated as a proposal for the lead with the list of master-frame modules it touches (do not edit them).

**T4.** `LEAVES_H3_R5F.md`: the open groups before and after (a consolidation is not a closure — count them separately), each
with its exact type, its owner, and its attack status (SURVIVES with what was tried / UNREVIEWED). `FOR_MASTER.md` (≤ 15
lines): what the master frame, row 10 and row 11 switch to.

## Boundary conditions of this lane

- Frozen, never edited: `H3XStatementsR5Final` and every accepted H3 module, the H2 frame statements, the master frame R4,
  the row 10 and row 11 frames. R5F is new modules under `H3Y`.
- No proof of any geometric H3 leaf in this run: statements, the model inhabitant, the reduction, the ledgers. A leaf proved
  on statements that later change is wasted work.
- The model inhabitant is one coherent package (one middle, one pass, one tower family) — not separate witnesses for separate
  fields. It lives in its own ambient space and is labelled MODEL everywhere.
- If a design point cannot be settled from the text within the time, say exactly what is undecided and what evidence would
  decide it; do not freeze a guess.
- Final message, first line: "R5F: FINAL + B-active model inhabitant" or "R5F: NOT FINAL — <what is missing>"; then the
  decisions on points 1–2 with their line citations, the count of open groups before/after, and what the lead must decide.
