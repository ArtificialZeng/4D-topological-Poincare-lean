# Task W2-FAB2 — Claude Code Fable 5.2 helper lane — pillar B: the geometric tower assembly into OAI `fill_tower_disk` (`P1BGeometricTowerAssemblyV3`)

You are worker lane FAB2 of the Lean 4.35.0 formalization of Freedman's 4D TOPOLOGICAL Poincaré theorem. You are NOT the
lead. Ignore any CLAUDE.md of a parent directory (it talks about a Git migration and other worktrees) and any auto-memory
about lead roles, Codex/agy dispatch, checkpoints or percentages: those belong to other sessions. Your only instructions
are this file, `coord_lead/RULES.md`, and the entries marked LEAD in `coord_lead/W2/INTERFACE_NOTES.md`.

Project directory (work only here): `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/poincare4d_modern`

## Read first (in this order)
1. `coord_lead/RULES.md` — binding: no sorry/axioms, frozen files, single-target builds, honesty, acceptance format.
2. `coord_lead/W2/FRONTIER.md` — the whole theorem is now exactly 9 named open residuals; yours is #4.
3. `coord_lead/W2/INTERFACE_NOTES.md` — all LEAD entries (decisions 1–9), then every entry of your owner lane
   (P1B) and of its helpers (A8, A9 (part b)). Use `grep -n` and `sed -n a,bp`; never print the whole file at once.
4. `coord_lead/W2/P1B/REPORT.md` (owner lane's state) and the definition of your residual (below).

## Lane rules
- Write ONLY new files whose names contain `_FAB2_` (for example `Poincare4DModern/Core/<Prefix>_FAB2_<Topic>.lean`), your
  acceptance file `Poincare4DModern/Accept/FAB2.lean`, and the directory `coord_lead/W2/FAB2/`. Never edit a file of another
  lane; import what you need. Requests to other lanes: append to `coord_lead/W2/INTERFACE_NOTES.md` under a header
  `### W2-FAB2 — <UTC time> — <subject>` (append only, never rewrite earlier entries).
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
  named pieces). Before proving it, append `### W2-FAB2 — <UTC> — CLAIM: <exact piece / Prop name>` to INTERFACE_NOTES.
  At every milestone re-read the owner REPORT's first lines and new INTERFACE_NOTES entries; if your piece is proved or
  replaced elsewhere, switch to the next deepest unclaimed piece and say so.
- Truth first (RULES §7): if your residual or piece is FALSE or unprovable as typed, prove that (a compiled
  counterexample/obstruction), publish it in INTERFACE_NOTES at once, then state a repaired version under a NEW name in a
  NEW file and prove that the repaired version still feeds the consumer named below. Never weaken anything silently.
- Progress log (MANDATORY; the lead evaluates your lane from it): append to `coord_lead/W2/FAB2/PROGRESS.md` at least every
  10 minutes: UTC time; modules compiled (exact build command and result: OK / number of errors); theorems now compiled
  (full names); what you are doing next. First entry within 5 minutes of starting. Never claim a build you did not run.
- Work until the target is proved or you hold a compiled, precisely stated reduction to strictly smaller named residuals.
  An unresolved step is a reason to try another construction, not to stop. Do not stop at a plan, a survey, or a new
  packaging layer: hours of work are expected. Write `coord_lead/W2/FAB2/REPORT.md` (first line `STATUS: CLOSED`,
  `STATUS: REDUCED (k residuals: names)` or `STATUS: REFUTED`; then exact statements, `#print axioms` output, files,
  build commands and results) at the latest 120 minutes after you start, then keep working and update it.

## Target
Residual #4 of FRONTIER.md:
`Poincare4DModern.Core.P1BGeometricTowerAssemblyV3`, defined at `Poincare4DModern/Core/OAIGeometricTowerAssemblyV3_4D.lean:21`
(read the whole statement: the chained control radii ε_W, ε_int, ε_T, ε₁, η_fill, η₀, δ_out; the input
`OG : TwoScaleProp16_1Output P δ_out η_fill`, the neighbourhoods `N₀`, the smooth model height-2 gropes `G_W` with
their disjointness/interior/collar clauses, and the handoff `Q : P1BGeometricHandoffV3 OG N₀ G_W`; then its conclusion).
Consumer: `Accept/P1B.lean` (`p1b_closed : hP1B_v3`) → `Accept/DET.lean`. Adopted route (LEAD direction): build, inside
model charts, an admissible 4-level tower and apply the vendored, verified
`OAI.DifferentialTopology.Handles.CommonExterior.fill_tower_disk : TowerDiskFilling` (a flat disc given by an ambient
homeomorphism of ℂ², inside any open U ⊆ ℂ² containing an admissible tower) — NOT the Bing–Whitehead shrink. A8 has
compiled a dictionary of the OAI tower definitions and the model chart of one kinky-disc layer; A9 part (b) the two body
stages as OAI marked surfaces in a model chart; use and cite their compiled declarations.

Acceptance: `Poincare4DModern/Accept/FAB2.lean` containing exactly
`theorem fab2_closed : Poincare4DModern.Core.P1BGeometricTowerAssemblyV3` and its `#print axioms`.
