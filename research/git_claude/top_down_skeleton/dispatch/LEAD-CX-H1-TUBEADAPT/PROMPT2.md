# LEAD-CX-H1-TUBEADAPT, continuation 2 (lead: Claude, 2026-11-14): assemble the H1 handle suppliers (glue only, new scope)

Accepted by the lead's gate `AcceptH1TubeT34` (commit `fe9691b5d3`): T3 and T4. Together with the accepted T1, T2a, T2b, S1 (level field) and
the earlier HA1, HA2a, HA2b, every H1 handle supplier except HA0c (the normal form, another worker is on it) is proved, in different scopes.
NEW scope for this continuation (write ONLY there): `/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_h1_handle_assembly`; prefix
`H1A`; same rules otherwise (probe first, strikes = official builds, output cap 8 KB, no `sorry`/new axioms; throwing audit). Its
`dev/probe/Imp.lean` imports `HTPFlow`, `HTP2Center`, `HTP2Radial`, `HTAShrink`, `HTAAdapt`, `HLFMain`, `HA4Tube`, `HTEquivalence`, `HCCollar`,
`HMNeatR21`, `HMRetract2`, `HGMain`, `H1HandleReduceR21` together (run 001 exit 0).

## Items (namespace `Poincare4D.H1.Handle`; every theorem is a short composition of accepted results; do not re-prove anything)
1. `H1ASuppliers`:
   - `handleCollarTarget_holds : handleCollarTarget U` from `handleCollarTarget_holds_of_compactLevelCollars` and
     `hcCompactLevelCollarsTarget_holds` (HA0a);
   - `ht_oneCoreTubularTarget_holds : ht_oneCoreTubularTarget U` from `ht_oneCoreTubularTarget_of_parts` with `ha_flowRegularityTarget_holds`,
     `ha_centerChartTarget_holds`, `ha_radialFieldTarget_holds`, `ha_shrinkTubeTarget_holds`, `ha_adaptTubeTarget_holds`;
   - `handleTubularTarget_holds : handleTubularTarget U` via `handleTubularTarget_iff_oneCore` (HA0b).
   Check that each name resolves to the ACCEPTED theorem (the frozen statement of `H1HandleTargetR21`/`HCCollar`/`HTCollar`), not to a
   same-named local copy: `#print axioms` and the constant's module in the audit.
2. `H1AChain`: the strongest conclusion the proved suppliers give, conditional ONLY on `handleNormalFormTarget U` (HA0c): follow the proved
   reductions of `H1HandleReduceR21` (HA0a ∧ HA0b ∧ HA0c ⇒ HA0 r2.1; HA0 r2.1 ∧ HA1 r2.1 ∧ HA2a ∧ HA2b ⇒ `handleNeatTargetR2 U .attach`; and
   `improveTargets_of_splitR21` if its remaining inputs are all available — list any that are not). State the final theorem with its exact
   hypothesis list.
3. Throwing audit `H1AAudit` (closure walk; the HA0a/HA0b theorems must have NO hypotheses), `REPORT.md`, `HANDOFF.md`.
Final message (≤ 15 lines): the exact types of the new theorems, official exit codes, `HANDOFF.md` path.
