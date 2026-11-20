# LEAD-R16-AGY-H2Q Handoff

Scope: `/Users/zeng/Lean4D-worktrees/claude-q/research/git_codex/lead_h2_design_answers_r16_agy` (plain files only, no Lean edits/builds, sibling `_cx` unread).

## Deliverables
- `ANSWERS.md` — text-grounded answers to all 7 questions of `lead_h2_frame_r16/DESIGN_QUESTIONS.md` with parts (a)–(d), exact `F:` citations, downstream consumer analysis, exact `H2FStatements.lean` edits (plus companion `H2FMorseData.lean` / `H2FData.lean` notes), and falsity/vacuity checks.
- `SUMMARY.md` — 7 one-line recommendations ordered by downstream dependency + the 2 least-sure items (Q6, Q3).
- `PROGRESS.md` — UTC timestamps and completed milestones.

## Key findings requiring immediate lead action
1. **Two frozen-frame falsities found:**
   - **Q2 (`B1Target` / `SlabInclusions`):** `w.Ylower 1 ∩ w.Yupper 1` is nonempty on every anchored realization (`frontier (tail w (w.first 1)) ∩ w.upperEnd 1`), contradicting both `(F.Yrounded 1).boundaryData` (`0 = base x = 1`) and `CollarSlabEquivalence.faces_disjoint` ⇒ `FrameData O` is uninhabitable as frozen.
   - **Q3 (`B3aTarget` + `B3bTarget` via `NativeCut.before_eq`/`carrier_eq`):** on any `RoundedInput Z` (`side_nonempty`) with a critical point `p` of index 2 or 3, `Z.side ∩ {below < S.f ≤ above}` is forced into `range (M.cut p).cell`, contradicting `B3bTarget` + `push_fixed` + `side_eq` + `OneTriad51.sides.two_attach_interior`/`three_attach_interior`.
2. **Three vacuity / downstream-unsatisfiability gaps flagged:**
   - **Q1 (`E1Selection`):** missing `∀ i, w.select i % 2 = i % 2` allows `w.select i = 2 * i`, making `JointExportR4` unsatisfiable; missing `w.finish i = w.first (i + 1)` leaves interior gaps breaking H6 `cover` and Q6 `S³_{i+1}` collar containment.
   - **Q6 (`E2Incidence`):** `∃` nonemptiness allows empty slabs/arrows for all `i ≥ 1`; full vertex-label recovery and `S⁵_i/S⁶_{i+1}` vs frozen `SlabLevelsR2.M2_in` require consulting printed Freedman 1982 p. 444 Diagram 10.6.
   - **Q7 (`COMPARE`):** `JointExportR4.compare_d` is vacuously satisfied by `compare3 = 0, compare2 = 0`; characteristic-cell normalization must be added in the H2→H3 joint-export scope (outside frozen `H2TargetR21`).
