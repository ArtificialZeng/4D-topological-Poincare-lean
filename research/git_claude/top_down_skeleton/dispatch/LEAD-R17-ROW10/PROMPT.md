# LEAD-R17-ROW10 — row 10 frame revision R4.5: adopt the compiled repairs, remove what is false, re-prove the reduction

You are the session that did row 10 continuation 7 (takeover run, 2026-11-21). The project was paused and restarted; the
rules changed. Read first, completely, and obey:
`/Users/zeng/Lean4D-worktrees/claude/research/git_claude/top_down_skeleton/dispatch/COMMON_R17.md`.

- Scope (the only place you write): `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_row10_frame_r16/continuation8`
  (created by the lead on the accepted `continuation7` environment; import probe `dev/probe/LeadImport.lean`, run 001, passed).
  `continuation7` and everything before it are now READ-ONLY.
- Module prefix `R10F` with a suffix `R45` in every new module name (no name of an existing module); namespace
  `Poincare4D.R10F.R45`. HARD TIME BOX: 120 minutes; final message by minute 115.

## Direction — decisions of the lead on your continuation 7 report

Your `SUSPECTS_ROW10.md` showed that the frame `R44.row10Target_of_protected_engulfing_leaves_R44` still CONTAINS refuted
and dead hypotheses. A reduction theorem with a hypothesis that cannot be supplied proves nothing about row 10, so before
any further leaf is proved the frame is revised ONCE, as R4.5:

1. Rank 1, `J : FiniteBallIterationLeaf …` (empty under `StrictUpperInterior`): **the repair `RepairedBallControl` is
   ADOPTED** (one-sided `cell_in_ball` plus `ball_separates`, still giving `IterationControl` by `toIterationControl`).
2. Rank 2, `L : MarkedLiftLeaf F S₅₁` (empty for off-tower `F`): **the repair `RepairedFramedTower` is ADOPTED**
   (`frame_in_tower`); also fix the order of choice you reported (`S₅₁` chosen before `F` without protecting `F.frame`).
3. Rank 4, the dead binders `S`, `B`, `Fork`, `_Frontier`: a binder that is FALSE on an actual instance (you report `Fork`
   false on the repeated unary tree) may not stay — it makes the frame unusable on that instance. For each of the four,
   decide by evidence: WIRE it (if the mathematics of Freedman §§4–5 needs it: say where it is consumed, and make the
   reduction consume it) or REMOVE it. Removing a dead binder is NOT closing a leaf: count it separately.
4. Rank 5, `Charts : RegularReadLeaf J.selected` (false for a wild continuous iteration): put the smoothness where it
   belongs — in the selected iteration data, or restrict the leaf to smooth iterations — so that the leaf is not false on
   an admissible input.
5. Ranks 6–11 you judged TRUE: keep them, but each keeps its verdict only with the evidence you had; do not upgrade any.

## Targets, in order

**T1 — statements R4.5** (module `R10FStatementsR45`): the revised leaf statements under new names, the frozen row target
`row10Target` and every accepted definition untouched. For EACH leaf of R4.5 give, in `LEAVES_ROW10_R45.md`: its exact type;
the non-vacuity fact of its INPUT types as a compiled theorem on the canonical instance (the unary tree with the actual
defining data — `DefinesActual`), and on a BRANCHING tree and both kink signs where the leaf's inputs depend on them; and
your attack verdict (SURVIVES with what was tried / UNREVIEWED). No leaf of R4.5 may be known false or known empty.

**T2 — the reduction re-proved** (gate root):
`Poincare4D.R10F.R45.row10Target_of_named_leaves_R45` — from the R4.5 leaves (and the Row 8 leaf `P`) to the SAME frozen
conclusion as `R44.row10Target_of_protected_engulfing_leaves_R44`, consuming `R44.bareGapCompact_of_meeting` /
`proper_of_meeting` as before. State in `LEAVES_ROW10_R45.md` the honest count: own open leaves under R4.4 (13), binders
removed as dead (k), leaves replaced by repaired statements (2), own open leaves under R4.5.

**T3 — joint check** (module `R10FJointR45`): one compiled theorem that the input types of ALL R4.5 leaves are inhabited
TOGETHER on the canonical instance in the order of choice the frame uses (each later input built from the earlier chosen
ones, not from independent witnesses) as far as the accepted producers reach; where the chain stops (the Row 8 placement
family `P` has no producer yet) say exactly at which binder and continue below it with `P` as the only hypothesis.

**T4 — only after T1–T3 are built officially:** the engulfing leaf `U : ProtectedUpperChartLeaf P` — the smooth
1-complex spine of the six-layer `upperSix` neighbourhood and the general-position embedding you reduced it to
(`componentSmoothEngulfing_of_spine`, `protectedUpperCharts_of_spine_engulfing`).

## Boundary conditions of this lane

- Frozen, never edited: `row10Target`, the R4.3 and R4.4 statement modules, `MeetingR4`, `DefinesActual`,
  `PlacementFamilyLeaf`, and every accepted module of continuations 1–7. R4.5 lives in new modules.
- ONE canonical witness: the leaves of R4.5 are stated on the same defining data, the same ordered association and the same
  meeting; if the order of choice must change (`O` jointly with `S` and `M`), the reduction's binder order shows it.
- A hypothesis may be dropped from the frame only if the reduction still builds without it AND you record why the
  mathematics does not need it. A hypothesis may be weakened only as a named repair with its non-vacuity fact.
- Do not touch the row 11 belts, the H3/H4 framing reads or the master frame; note cross-frame consequences in
  `FOR_MASTER.md` in your scope (in particular whether `H4WhitneyFramingCert` changes under `RepairedFramedTower`).
- Final message, first line: `CLOSED` is not available in this run (the row stays open). Use `REDUCED` with
  "frame R4.5: built / not built; own open leaves 13 → N (k dead binders removed, 2 statements repaired, m leaves closed)".
