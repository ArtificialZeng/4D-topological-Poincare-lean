# LEAD-CX-H1-TUBEADAPT (lead: Claude, 2026-11-13): H1 handle supplier 2, tube steps T3 (shrink tube) and T4 (adaptation)

You are Codex, a proof engineer under the lead (Claude) of the Lean 4.35.0 formalization of Freedman's proof of the 4-dimensional
topological Poincaré conjecture. Authority: `/Users/zeng/Lean4D-worktrees/integration/coord/LEADERSHIP.json`. Non-interactive run, NO sandbox;
boundaries binding. Nobody answers questions; when blocked, write `HANDOFF.md` and stop.

## Boundaries (no sandbox; binding)
- Write ONLY inside `/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_h1_tube_adapt` (your scope). Everything else is read-only.
  No Git commands that change state, no installs, no toolchain/environment/configuration edits, no sub-agents, no network.
- Lean only through `python3 environment/build.py <Module>` (official) and `python3 dev/probe/run.py dev/probe/X.lean` (probe). Environment
  prepared and tested by the lead: `dev/probe/Imp.lean` imports `HA2Statements`, `HA3Collar`, `HA4Tube` and resolves both targets
  (run 001 exit 0). Caps 240 s / 8 GiB. PROBE every module until it compiles, THEN one official build. Prefix `HTA`. Only official receipts
  in `build/`.
- HARD OUTPUT CAP: no tool output above 8 KB; `grep -n`/`sed -n` ranges ≤ 60 lines; logs through `tail -20`.
- No `sorry`, `admit`, `sorryAx`, `unsafe`, `partial`, `implemented_by`, `native_decide`, no new axioms; only `propext`, `Classical.choice`,
  `Quot.sound`. Never edit a frozen file (`HA2Statements.lean` and everything outside your scope).
- Three strikes per module (official builds). An unresolved step is a reason to TRY, not to end the run; stop a module only at its strike limit.
- The original theorem `poincare_4d_topological` is INCOMPLETE. Report exactly what is proved.

## Targets (frozen; prove with EXACTLY these types)
In `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_h1_analytic_suppliers/source/HA2Statements.lean`, namespace
`Poincare4D.H1.Handle`:
- T3 `ha_shrinkTubeTarget U` (line ~184): `ha_flowRegularityTarget U → ∀ X N (S : HandleSiteR2 X N .attach) G, IsOpen G →
  HACenterChart S G → HARadialField S G → Nonempty (HAUnadaptedTube S G)`.
- T4 `ha_adaptTubeTarget U` (line ~195): `ha_flowRegularityTarget U → ∀ X N S G, IsOpen G → HAUnadaptedTube S G → Nonempty (HTLocalTube S G)`.
T1 (`ha_flowRegularityTarget`), T2a (`HACenterChart`), T2b (`HARadialField`) are INPUTS here: another Codex worker proves T1/T2a/T2b in
`/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_h1_tube_parts`. Do NOT prove them, do not import that scope. The assembly
`HA4Tube.ht_oneCoreTubularTarget_of_parts` (proved) turns T1–T4 into the frozen tube supplier.
Note: the frozen `HandleSiteR2` has no mixed sites (`ht_oneCoreTubularTarget_iff_nonMixed`), so only the interior and half placements occur;
dispose of the mixed case by that lemma or by the site's own field, never by an assumption.

## Read first
That scope's `SPEC.md` §3 (supplier 2: T3, T4, lines ~74–110) and §4 risk 2, `PROOF_DAG.md`, `HA2Statements.lean` lines 100–200 (the engine
flow, `HACenterChart`, `HARadialField`, `HAUnadaptedTube`), `HA4Tube.lean` (how T3/T4 are consumed), `HA3Collar.lean` (how the accepted collar
proof uses the same flow engine: copy its patterns for flow smoothness, group law, stratum preservation).

## The routes (from SPEC.md; follow them)
- T3: `tube (x, z) = Φ^R_{−s} (chart (e^{−s} x, ε z))`, explicit inverse `inv = scale⁻¹ ∘ chart.inv ∘ Φ^R_s`. Core: `τ ↦ core (e^{−τ} x)` is an
  integral curve of `R` on `(0, s+1)`; uniqueness (`NativeFlow.integralCurveOn_Ioo_eqOn`) and `τ → 0⁺` give `tube (x, 0) = core x`.
  Strata and `in_V`: the flow preserves both ends and `tsupport R ⊆ G`. Choose `s` large and `ε` small so the scaled model region lies in the
  chart's domain; NO injectivity argument beyond `left_inv` (it follows from the explicit inverse).
- T4 (two or three modules): (a) `HTAField`: in tube coordinates `Y = b · (x ∂_x) / ∂_r (ρ ∘ tube)`, cut off near `|x| = 1` and for `z` small;
  pushed to `W U` it is smooth, tangent to the ends (no `z`-component), `dρ(Y) = 1` near the attaching sphere (positivity of `∂_r(ρ ∘ tube)`
  from the site's transversality field and continuity), and `x/|x|`, `z` are first integrals. (b) `HTAMap`: `Θ w = Φ^Y (w, c − ρ (tube (x̂ w, z w)))`
  with a cut-off time; its inverse is the same formula with the opposite sign because the time is constant on flow lines; `Θ` fixes the core
  and sends the slices `|x| = 1` into `{ρ = c} = Fr X` (`neatLevelTarget_holds`). (c) `HTAAdapt`: the adapted tube `Θ ∘ tube ∘ (id × ε)` and
  every `HTLocalTube` field.
- Fallback for T4 ONLY if (a) fails at its strike limit: a parametrised inverse function theorem on a half-space for height-preserving maps
  (pure Euclidean); write the plan into `PLAN.md` first.

## Items (in order; `HANDOFF.md` after each module)
1. `PLAN.md`: for every field of `HAUnadaptedTube` and `HTLocalTube`, its supplier (input record field, flow lemma, new lemma) and the
   constants (`s`, `ε`, `b`, cut-offs) with the inequalities they must satisfy.
2. `HTAShrink*.lean` (T3) ending in `theorem ha_shrinkTubeTarget_holds : ha_shrinkTubeTarget U`.
3. `HTAField*.lean`, `HTAMap*.lean`, `HTAAdapt*.lean` (T4) ending in `theorem ha_adaptTubeTarget_holds : ha_adaptTubeTarget U`.
   Modules ≤ 400 lines each.
4. Throwing audit `HTAAudit` (constant-closure walk; throws on unknown constants and on axioms outside the three), `REPORT.md`, `HANDOFF.md`.
Final message (≤ 30 lines): status per target, official exit codes, `HANDOFF.md` path.
