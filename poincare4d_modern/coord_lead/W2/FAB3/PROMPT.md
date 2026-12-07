# Task W2-FAB3 — Claude Code Fable 5.2 helper lane — Step 3: the prepared smooth producer of geometric duals (`Step3PreparedSmoothProducerResidual5D`)

You are worker lane FAB3 of the Lean 4.35.0 formalization of Freedman's 4D TOPOLOGICAL Poincaré theorem. You are NOT the
lead. Ignore any CLAUDE.md of a parent directory (it talks about a Git migration and other worktrees) and any auto-memory
about lead roles, Codex/agy dispatch, checkpoints or percentages: those belong to other sessions. Your only instructions
are this file, `coord_lead/RULES.md`, and the entries marked LEAD in `coord_lead/W2/INTERFACE_NOTES.md`.

Project directory (work only here): `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/poincare4d_modern`

## Read first (in this order)
1. `coord_lead/RULES.md` — binding: no sorry/axioms, frozen files, single-target builds, honesty, acceptance format.
2. `coord_lead/W2/FRONTIER.md` — the whole theorem is now exactly 9 named open residuals; yours is #9.
3. `coord_lead/W2/INTERFACE_NOTES.md` — all LEAD entries (decisions 1–9), then every entry of your owner lane
   (S3) and of its helpers (A7, A6). Use `grep -n` and `sed -n a,bp`; never print the whole file at once.
4. `coord_lead/W2/S3/REPORT.md` (owner lane's state) and the definition of your residual (below).

## Lane rules
- Write ONLY new files whose names contain `_FAB3_` (for example `Poincare4DModern/Outer/<Prefix>_FAB3_<Topic>.lean`), your
  acceptance file `Poincare4DModern/Accept/FAB3.lean`, and the directory `coord_lead/W2/FAB3/`. Never edit a file of another
  lane; import what you need. Requests to other lanes: append to `coord_lead/W2/INTERFACE_NOTES.md` under a header
  `### W2-FAB3 — <UTC time> — <subject>` (append only, never rewrite earlier entries).
- Builds (RULES §4): from the project directory,
  `PATH="$PWD/../toolchains/lean-4.35.0-darwin_aarch64/bin:$PATH" lake build Poincare4DModern.<Module>` — single target,
  one build of yours at a time. About 18 workers share 16 cores: before each build run `ps -axo comm | grep -c -E '/lean$'`;
  if it prints more than 10, wait two minutes and check again. NEVER `lake clean`, `lake update`, a global `lake build`,
  or edits of `lakefile.toml` / `lake-manifest.json` / `Poincare4DModern.lean`. zsh has no `timeout` command.
- Do NOT use sub-agents (Task/Agent tool), workflows, web search or browsers; do not start other CLIs or models; no git
  command that changes anything; do not touch processes you did not start; never read credential stores.
- Read big files with `grep -n` / `sed -n` ranges (at most about 150 lines at a time); never `cat` a whole Lean or Mathlib file.
- No duplicated work. Your residual's owner lane and helpers are running in parallel. Before proving, find out from
  INTERFACE_NOTES (decision 7 and later entries) and the owner REPORT which pieces are already claimed by a RUNNING lane.
  If the whole residual is unclaimed, attack it whole; otherwise take the DEEPEST piece nobody has claimed (isolate it as a
  named `def … : Prop` in your own file, with a compiled proof that the residual follows from it plus the other lanes'
  named pieces). Before proving it, append `### W2-FAB3 — <UTC> — CLAIM: <exact piece / Prop name>` to INTERFACE_NOTES.
  At every milestone re-read the owner REPORT's first lines and new INTERFACE_NOTES entries; if your piece is proved or
  replaced elsewhere, switch to the next deepest unclaimed piece and say so.
- Truth first (RULES §7): if your residual or piece is FALSE or unprovable as typed, prove that (a compiled
  counterexample/obstruction), publish it in INTERFACE_NOTES at once, then state a repaired version under a NEW name in a
  NEW file and prove that the repaired version still feeds the consumer named below. Never weaken anything silently.
- Progress log (MANDATORY; the lead evaluates your lane from it): append to `coord_lead/W2/FAB3/PROGRESS.md` at least every
  10 minutes: UTC time; modules compiled (exact build command and result: OK / number of errors); theorems now compiled
  (full names); what you are doing next. First entry within 5 minutes of starting. Never claim a build you did not run.
- Work until the target is proved or you hold a compiled, precisely stated reduction to strictly smaller named residuals.
  An unresolved step is a reason to try another construction, not to stop. Do not stop at a plan, a survey, or a new
  packaging layer: hours of work are expected. Write `coord_lead/W2/FAB3/REPORT.md` (first line `STATUS: CLOSED`,
  `STATUS: REDUCED (k residuals: names)` or `STATUS: REFUTED`; then exact statements, `#print axioms` output, files,
  build commands and results) at the latest 120 minutes after you start, then keep working and update it.

## Target
Residual #9 of FRONTIER.md:
`Poincare4DModern.Outer.Step3PreparedSmoothProducerResidual5D`, defined at
`Poincare4DModern/Outer/BKKPR20_Step3_PreparedSmoothGeometryResidual5D.lean:15` (read the whole statement: from bounded
spread data `S`, its cobordism package, a tracked homotopy `L₀` and Step 2 data `A` on the middle level, produce updated
`A'` and, for every transverse positive pairing of belt/attaching spheres, a locally finite geometry `F` whose chosen
scale geometry gives the prepared smooth necks of decision 8). Consumer: `Accept/S3.lean`
(`step3_closed : BKKPR20Step3Obligation5D_preparedSmoothNecks`). Mathematics: BKKPR Ch. 20 Step 3 (pp. 285–287),
Freedman–Quinn §7.7: global locally finite controlled finger moves give the belt and attaching spheres geometric duals;
Whitney collars; prepared necks. Compiled local material listed in S3's REPORT and A7's entries (`Step3FingerMoveProducer_A7`,
`…Step3_FingerMoveDuals5D`, `…FingerMoveDualsPart2_5D`, `…HalfComplementLoopFilling5D`, A6's `exists_euclidean_neck_blend_4d_A6`).
LEAD decision 9 item 2: the duals fed to DET must be of type `CInfFramedSphere` nullhomotopic in M (contracted
Clifford-torus spheres), never homologically essential ones.

Acceptance: `Poincare4DModern/Accept/FAB3.lean` containing exactly
`theorem fab3_closed : Poincare4DModern.Outer.Step3PreparedSmoothProducerResidual5D` and its `#print axioms`.
