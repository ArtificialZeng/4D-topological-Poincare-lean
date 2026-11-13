# LEAD-CX-PCOLL-A2 (lead: Claude, 2026-11-13): parent collar A2 revision 2 — `ParentCollarR2` for every tube (L)

You are Codex, a proof engineer under the lead (Claude) of the Lean 4.35.0 formalization of Freedman's proof of the 4-dimensional
topological Poincaré conjecture. Authority: `/Users/zeng/Lean4D-worktrees/integration/coord/LEADERSHIP.json`. Non-interactive run, NO sandbox; boundaries binding.
Nobody answers questions; when blocked, write `HANDOFF.md` and stop.

## Boundaries (no sandbox; binding)
- Write ONLY inside the scope named below. Everything else on this machine is read-only. No Git commands that change
  state, no installs, no toolchain, environment or configuration edits, no sub-agents, no network.
- Lean 4.35.0 only through `python3 environment/build.py <Module>` (official) and `python3 dev/probe/run.py dev/probe/X.lean` (probe).
  Environment prepared and tested by the lead: `dev/probe/Imp.lean` imports `PCollStatementsR2`, `PCSSmooth`, `PCSOutside`, `PCSPlug`,
  `PCollHomeo`, `RevPCProfile`, `RevPCCore` and resolves `pcollA2TargetR2` (run 001 exit 0). Do not edit `environment/`. Caps 240 s / 8 GiB.
  Prefix modules with `PCA2`. Only official receipts in `build/`.
- HARD OUTPUT CAP: no tool output above 8 KB; `grep -n`/`sed -n` ranges ≤ 60 lines; logs through `tail -20`.
- No `sorry`, `admit`, `sorryAx`, `unsafe`, `partial`, `implemented_by`, `native_decide`, no new axioms; only `propext`,
  `Classical.choice`, `Quot.sound`. Never change a frozen file of another scope.
- Three strikes per module. An unresolved step is a reason to TRY, not to end the run; stop a module only at its strike limit.
- The original theorem `poincare_4d_topological` is INCOMPLETE. Report exactly what is proved; a conditional theorem is reported as such.

Scope: `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_parent_collar_a2`.

## The target
`Poincare4D.ParentCollarLead.pcollA2TargetR2` (`/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_parent_collar/source/PCollStatementsR2.lean`
line ~132): for every block sign, tube `k`, count `N` and `ε₀ > 0`, a `ParentCollarR2 sign k N` with `ε ≤ ε₀` (structure at line ~61:
`ε`, `η₀`, `κ`, profile `lam` with `IsProfile lam δ (1/4) κ`, `cone_fits : ε + κ ≤ η₀`, the map `G` with `periodic`, `inj`, `emb`, `trace`,
`boundary`, `off_tubes`, `off_outer`, the pinned `local_formula`, `outside_formula`, `cone_formula`, and `smooth_neg`).
The junction-cone target `pcollA3JunctionTargetR2` is being proved by another worker right now: take it as a HYPOTHESIS.

## Accepted inputs (all on your path)
`pcollEstimate_holds`, `pcollInj_holds`, `pcollCornerHomeo_holds` (`PCollEstimate`, `PCollInj`, `PCollHomeo`), the cone model lemmas
(`PCollConeModel`), the sanity identities `jPolarR2_core`, `jLocalR2_far` (`PCollR2Sanity`), `pcollCornerSmoothTarget_holds`,
`pcollA3OutsideTarget_holds`, `pcollParentHalfTargetR2_holds` (your scope `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_parent_collar_smooth`),
the reviewer's admissible profile `exists_profile` (`RevPCProfile`; Lipschitz 1/4, any bound) and trace lemma (`RevPCCore`), and
`ParentCollarR2.restrict` (`RevPCPlugR2`, the review scope: any collar restricts to smaller `ε`). The re-review's constraints on the
constants: `κ/η₀ < 1/8` (positive sign), `η₀ < 0.009` (negative sign).

## Items
1. `PLAN.md`: for every field, its supplier (accepted lemma, the junction hypothesis, or a new lemma).
2. `PCA2*.lean`: `pcollA2TargetR2_of_junction : pcollA3JunctionTargetR2 → pcollA2TargetR2` — choose `η₀`, `c` from the junction
   hypothesis, the profile from `exists_profile` with Lipschitz ≤ min(1/4, c) and bound ≤ c·η₀ (rescale the profile if needed), `ε` small;
   define `G` piecewise by the pinned formulas; prove each field. Modules ≤ 400 lines each.
3. Throwing audit `PCA2Audit`, `REPORT.md`, `HANDOFF.md` after every module.
Final message: status, the exact hypothesis list of the final theorem, official exit codes, `HANDOFF.md` path.
