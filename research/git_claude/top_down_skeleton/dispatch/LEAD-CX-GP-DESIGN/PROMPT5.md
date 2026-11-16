# LEAD-CX-GP-DESIGN, continuation 5 (lead: Claude, 2026-11-16): from one chart to the ambient manifold — the statement row 4 consumes

Accepted by the lead's gate `AcceptGPLDisk` (commit `94d59bdb6f`): `diskTransversalityTarget_holds`; all five frozen chart-level statements
are proved. (Your bridge lemma `finiteIntersections_of_finite_incidence` was given to the DeepSeek worker; do not prove it.) Same scope,
boundaries, prefix `GPL`, output cap 8 KB, probe first, strikes = official builds, never edit an exit-0 module or a frozen file.
Goal of this run: the GLOBAL statement over the row 3–4 intersection framework (`R34IntersectionDefs`: `IntersectionAmbient X` with
`OrientedCharts FourSpace`, `ImmersedSurface M f`, `TransverseAt`, `FiniteIntersections`), which is what the row-4 leaves A9.4, B4a, B8c need.
1. `PLAN5.md` + `GPLGlobalStatements.lean` (official compile, `STATEMENT_FREEZE_GLOBAL.sha256`): freeze
   `globalDiskTransversalityTarget`: for an ambient `M` with a FINITE oriented atlas, immersed surfaces `f` (to be moved; compact source with
   a finite cover by chart pieces mapped into single ambient charts) and `g` (fixed, with normal crossings), a closed set `F` near which
   `f` is already transverse to `g`, and `ε > 0`: there is an ambient isotopy of `M` (homeomorphisms of `M.Space`, smooth in every chart — say
   exactly what the consumers need: read `claude-q/research/git_claude/lead_row4_design/source/R4DStatements.lean`, leaves `a9Target`,
   `lemma31MovesTarget`, and their `PROOF_DAG.md` rows), supported off `F`, moving every point less than `ε` in the chart metrics, after which
   `Nonempty (FiniteIntersections F' G)` for the moved surface. State every finiteness/compactness hypothesis explicitly; give a compiled
   sanity instance (two coordinate planes in one chart) and one rejected false variant (e.g. no smallness: fine; no avoidance of `F`: must
   not be provable from the chart statement — argue).
2. Proof by induction over the finite cover of the source of `f`: at step `i` apply `diskTransversalityTarget_holds` in the chart of piece
   `i` with fixed set `F ∪ (pieces already made transverse, shrunk)`; transversality already achieved on the earlier compact pieces
   survives the later small moves by your quantitative stability lemma (`GPLStable` or the one inside `GPLDiskRegular`); chart transitions by
   the atlas' smoothness. Modules ≤ 300 lines; riskiest step first (the stability under later moves, including NEW incidences created near
   earlier pieces: use compactness and the positive lower bound).
3. `PROOF_DAG.md` (which row-4 leaf each statement feeds, exactly), audit `GPLAudit4`, `REPORT.md` (any 40–70-line Mathlib-level sub-lemma
   for a weaker prover: exact statement and hints), `HANDOFF.md`.
If the consumers need something the framework cannot express (e.g. the moved surface as an `ImmersedSurface` requires data the isotopy does
not provide), state the minimal additional structure and freeze the statement with it. Final message (≤ 20 lines).
