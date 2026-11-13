# LEAD-CX-BETA-B10 (lead: Claude, 2026-11-13): the general β localization — singular fibres accumulating at infinity

Accepted: your bridge `compactCoreBridge_holds` and `sphereUniform_holds` (gate `AcceptBetaSphereBridge`, `agent/codex-2 f31034b0f`),
under the compact-core / regular-tail hypothesis. Your HANDOFF says what is open: "general fine localization when singular
fibres accumulate at infinity" (step B10 of the β DAG in `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_beta_design/PROOF_DAG.md`). In the actual
compactified Casson handle the gap⁺ elements DO accumulate at the end, so this general case is what the β recognition needs.

## Boundaries (no sandbox; binding)
- Write ONLY inside the scope named below. Everything else on this machine is read-only. No Git commands that change
  state (add, commit, push, reset, clean, checkout, switch, stash, rebase, merge, worktree). No installs, no
  toolchain, environment or configuration edits, no sub-agents, no network.
- Lean 4.35.0 only through `python3 environment/build.py <Module>` (official, receipt in `build/`) and
  `python3 dev/probe/run.py dev/probe/X.lean [X.olean]` (probe, no receipt; iterate there first). The environment of the
  scope is prepared and tested by the lead: `dev/probe/Imp.lean` passed (run 001 or later, exit 0). Do not edit
  `environment/`. Caps 240 s / 8 GiB per module: split modules, never raise caps.
- No `sorry`, `admit`, `sorryAx`, `unsafe`, `partial`, `implemented_by`, `native_decide`, no new axioms. Accepted axioms:
  `propext`, `Classical.choice`, `Quot.sound`. Never change a frozen file of another scope.
- Three strikes: at most three failed OFFICIAL builds and fifteen failed probes per module; then stop that module,
  write the last error and your diagnosis into `HANDOFF.md`, and finish whatever does not depend on it.
- The original theorem `poincare_4d_topological` is INCOMPLETE and stays so. Report exactly what is proved; a
  conditional statement is never reported as unconditional.
- Keep `HANDOFF.md` current after every finished item (status DONE / PARTIAL / BLOCKED, sha256 of every file you
  created, official receipts with exit codes, failed-build counts), so an interrupted run is usable.
Scope: `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_beta_general_localization`. Its environment is the project's UNIFIED environment (both the
ideal and the actual side import together) plus the β design, your bridge and the α-side annular majorant proof:
`dev/probe/Imp.lean` imports `BetaSphereBridge`, `BetaRecognitionAdapter`, `AnnularMajorant`, `LayerPasting` (run 001 exit 0).

## Method to try first (it worked on the α side for exactly this kind of problem)
The α side had the same obstruction: a general majorant restriction principle (Freedman 7.3) was out of reach, and it was
replaced by an application-specific construction proved by LAYER PASTING (`/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_annular_majorant_proof`:
`LayerPasting`, `CompactLayers`, `ScalarLayers`, `MajorantComposition`, `CountableNullOpen`; read its `HANDOFF.md` and `REPORT.md`):
exhaust the space by compact layers cut at generic levels of a proper function, apply a compact relative shrinking theorem on
each layer with an error below the majorant on that layer, keep each layer's homeomorphism equal to the quotient map near the
layer boundaries, and compose. For β: the layers are given by the end structure of the Casson handle (the decomposition is
null and its elements in each compact layer are finitely many large ones plus small ones); the compact theorem on each layer is
your compact-core bridge.

## Deliverables (in order)
1. `PLAN.md`: the exact general statement B10 needs (as close as possible to the frozen `betaSphereControlTarget` /
   `actualBetaRecognitionTarget` inputs), whether layer pasting proves it, and the extra hypothesis if it does not hold in
   general (state it as a property the ACTUAL D(β) has, with the reason it has it).
2. `BetaLocalizationTarget.lean` frozen (official compile, sha256 in `TARGET_FREEZE.sha256`), then the proof in modules officially
   compiled one after another (copy needed α-side lemmas under new names only if a direct import fails).
3. The adapter: `actualBetaRecognitionTarget` (frozen in the β design) from your bridge plus this localization, with the remaining
   inputs of the actual Casson handle as explicit, named hypotheses.
4. Throwing audit (exact types, owned constants safe and std3, explicit constant-closure walk of every root throwing on unknown
   constants), `REPORT.md`, `HANDOFF.md`. Keep messages and tool outputs short.
Final message: status, official exit codes, `HANDOFF.md` path.
