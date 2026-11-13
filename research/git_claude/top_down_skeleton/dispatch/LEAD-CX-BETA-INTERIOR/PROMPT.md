# LEAD-CX-BETA-INTERIOR (lead: Claude, 2026-11-13): β side — which `InteriorConditions` follow from a `BetaPresentation` (size S–M)

You are Codex, a proof engineer under the lead (Claude) of the Lean 4.35.0 formalization of Freedman's proof of the 4-dimensional
topological Poincaré conjecture. Authority: `/Users/zeng/Lean4D-worktrees/integration/coord/LEADERSHIP.json`. Non-interactive run, NO sandbox; boundaries binding.
Nobody answers questions; when blocked, write `HANDOFF.md` and stop. Keep messages and tool outputs short.

## Boundaries (no sandbox; binding)
- Write ONLY inside the scope named below. Everything else on this machine is read-only. No Git commands that change
  state, no installs, no toolchain, environment or configuration edits, no sub-agents, no network.
- Lean 4.35.0 only through `python3 environment/build.py <Module>` (official, receipt in `build/`) and
  `python3 dev/probe/run.py dev/probe/X.lean [X.olean]` (probe; iterate there first). Environment prepared and tested by the lead:
  `dev/probe/Imp.lean` imports `CappedLayersTarget`, `BetaCutCappedLayersProof`, `BetaGeneralAdapter`, `ActualBetaRecognitionTarget`
  (run 001 exit 0). Do not edit `environment/`. Caps 240 s / 8 GiB per module. NEVER name a module like an existing one (a same-named
  module shadows the library one and blows the memory cap; prefix all your modules with `BetaInt`).
- No `sorry`, `admit`, `sorryAx`, `unsafe`, `partial`, `implemented_by`, `native_decide`, no new axioms; only `propext`,
  `Classical.choice`, `Quot.sound`. Never change a frozen file of another scope.
- Three strikes: three failed OFFICIAL builds and fifteen failed probes per module; then stop that module and record why.
- The original theorem `poincare_4d_topological` is INCOMPLETE. Report exactly what is proved.

Scope: `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_beta_interior_conditions`.

## Context
Accepted: `Poincare4D.BetaCappedLayers.actualBetaRecognitionFromControl_holds`
(`/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_beta_capped_layers`, `REPORT.md`): the literal actual β recognition holds for a
`BetaPresentation B` (`/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_beta_design/source/ActualBetaDecomposition.lean`), a
metric realization `r`, a metric model `m : X ≃ₜ D.Retained` and `q = realizedBetaMap B r ∘ m`, under three hypotheses:
`InteriorConditions q (m ⁻¹' B.Interior)` (`BetaGeneralAdapter.lean`: proper, surjective, open source, open image, saturated, singleton
fibres off U), `betaSphereControlTarget B` (blocked upstream on the actual α side), and the metric model. No actual Φ(S(T)) presentation
exists yet. The fields of `BetaPresentation` alone (an arbitrary closed design set, flat disks, a collar) may not force all six clauses.

## Items
1. `PLAN.md`: for each of the six clauses of `InteriorConditions q (m ⁻¹' B.Interior)`: provable from the `BetaPresentation` fields and the
   definitions of `B.q`, `B.Interior`, `B.Space` (which lemma), or not (why; candidate counterexample).
2. `BetaIntFromFields.lean`: prove every clause that follows from the fields, for EVERY `B r X m q` with `q = realizedBetaMap B r ∘ m`
   (theorem names `interior_<clause>`; exact hypotheses, nothing extra).
3. `BetaIntCounter.lean`: for each clause that does not follow, a compiled counterexample (an explicit `BetaPresentation` on an honest
   `SBDefiningData` if one is available in this environment; otherwise an abstract counterexample to the implication from the exact
   fields used, stated precisely), or an ARGUED reason if neither can be compiled.
4. `BetaIntFieldsTarget.lean`: freeze the MINIMAL additional fields (as a structure `BetaInteriorGeometry B`) that, together with
   item 2, give all six clauses, plus `interiorConditions_of_geometry : BetaInteriorGeometry B → InteriorConditions q (m ⁻¹' B.Interior)`
   and its proof. This is what the future actual Φ(S(T)) producer must supply. Do not invent fields that are conclusions of later links.
5. Throwing audit (exact types; owned constants safe and std3; explicit constant-closure walk throwing on unknown constants),
   `REPORT.md`, `HANDOFF.md`.
Final message: status per item, official exit codes, `HANDOFF.md` path.
