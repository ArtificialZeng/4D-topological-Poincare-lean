# LEAD-R16-ROW34-R3 (time box: 110 minutes) — Theorem 5.1 rows 3–4: the contract, revision R3 ("inward"), with inhabitants

Read `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/top_down_skeleton/dispatch/COMMON_R16.md` first; it is binding — above all
its last paragraph (the non-vacuity rule).
Scope (write only here): `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_row34_contract_r3` (module prefix `R3C`).

Finding of today (two independent audits, both gated or with official receipts): the frozen design of rows 3–4
(`integration/research/git_codex/lead_thm51_rows34_r2/source/R34Row3R2.lean`, `R34Row4R2.lean`;
`integration/research/git_claude/lead_row4_design/source/R4DStatements.lean`, `R4DAssembly.lean`) is unsound AS FROZEN:
`Row3Geometry` is empty, `torusTransverseOnceTarget`, `row3AlgebraicDualTarget`, `a9Target`, `subTowerTarget`,
`restrictTowerTarget`, the clean-collar and collar-chain targets are refuted, `ImmersedCleanCollar`, `PortCollar`, `CollarChain`
and `Graft` are empty, so `row4_of_leaves` is a vacuous reduction. One cause runs through all of them: a torus, collar or stage
map is required to be smoothly immersed/embedded, or to lie in the open chart domain, at points of the physical boundary or of
a rim, where no such chart or derivative exists. Evidence and proposed repairs (read all, verify, do not trust):
- `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_vacuity_audit_r16_cx` (`VAXRow3`, `VAXCollars`, `VAXTerminal`,
  `VAXPinned`; `INPUTS.md`, `VACUOUS_THEOREMS.md`, `REPAIRS.md`);
- `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/lead_vacuity_audit_r16_agy` (`REPAIRS.md` items 1–5, 9;
  `VAAWedgeAnalytic`, `VAACollars`; its notes cite some modules that were never built — unverified);
- the repaired Row 3 contract already compiled by the other model:
  `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/lead_row4_a9_r16_agy` (`Row3GeometryInward`, `inwardTorus`,
  `a9TargetInward_of_parts`, the unfolded cap with rank two) and your sibling packet `codex-4/…/lead_row4_a9_r16_cx`
  (`collarWindow_native_regular`);
- the off-boundary defect of `MovedCores`: `codex-4/research/git_codex/lead_row4_b4b_r16_agy` (`MovedCoresOffBoundary`,
  `not_negligible_of_boundaryDome`, `lemma31_of_partsR2`);
- the Row 4 R2 refreezes and their cross-reviews: `codex-2/…/lead_row4_refreeze_r16_cx` (canonical base, lead decision) with
  the two mandatory edits of `claude-q/research/git_codex/lead_xreview_r16_agy/REVIEW_ROW4.md` (`⊆` → `=` in the compressed
  upper part; spine protection on `ChildCollar`), and `codex-3/…/lead_row4_refreeze_r16_agy` (inhabitance theorems to port).
Decision of the lead: ONE revision R3 of the rows 3–4 contract, built on the principle "every smooth or chart-domain
requirement is imposed on an inward-pushed copy (or only off the rim), and every input structure comes with an inhabitant".
Targets:
T1. `R3CStatements.lean` (several modules if needed; frozen, official compile, `STATEMENT_FREEZE_R3.sha256`): the R3 versions of
    `Row3Geometry` (inward torus), `MovedCores` (with the off-boundary clause), `ImmersedCleanCollar`, `PortCollar`,
    `CollarChain` (inward torus in the collar), `SubTower` (topological), `Graft` (compressed child maps, EQUALITY, spine
    protection), `RestrictedTower` (no ambient smooth field at the seam; smoothness off the depth-m seams if a consumer needs
    it), and of every leaf target that mentions them. Leaves that do not mention them are re-exported unchanged.
    `CHANGES_R3.md`: old → new for each declaration, the refutation it answers, why the change is minimal.
T2. `R3CAssembly.lean`: `theorem41Strong_of`, `…42…`, `…43…`, `…44…`, the clean-collar and collar-chain reductions and
    `row4_of_leaves` re-proved on R3 with the SAME final conclusions (the strong forms of Theorems 4.1–4.4 and the six Row 4
    conclusions consumed by Theorem 5.1). If a conclusion itself mentions a refuted structure, state the repaired conclusion and
    show the consumer one level up (`lead_thm51_rows34_r2` / the source Theorem 5.1 target) still goes through, or name exactly
    what must change there.
T3. `R3CInhabit.lean` — the point of this task: for EACH R3 input structure an inhabitant for the actual objects, as far as the
    proved packets reach (the pinned tower `pinnedTower_nonempty`, the inward torus, the topological sub-tower, the actual
    placement, the unary canonical tower with `smoothStageTarget_holds_nov18`), or the exact named statement still missing; and
    for each old refutation a compiled check that it does NOT apply to the R3 version.
T4. `LEAVES_R3.md` (≤ 60 lines): every R3 leaf — PROVED (theorem, file) / OPEN (exact name, size class, which accepted packet
    it reuses) — and `REVIEW_NOTE_R3.md` (≤ 50 lines) for the independent reviewer (the other model).
Done = T1–T3 compiled officially with the throwing audit `R3CAudit`, and T4. No leaf of R3 may be vacuous: if you cannot inhabit
an input, say so in capitals in `LEAVES_R3.md`.
