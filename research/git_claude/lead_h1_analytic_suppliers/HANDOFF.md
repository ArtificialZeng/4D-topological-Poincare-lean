# HANDOFF — LEAD-CL-H1-ANALYTIC (final, 2026-11-13)

**Both analytic suppliers of HA0 remain OPEN; the original theorem is INCOMPLETE.**
Lead: Claude. Scope: `research/git_claude/lead_h1_analytic_suppliers`.

## Decision needed from the lead
`HandleSiteR2.placement_ne_mixed` (PROVED): the frozen site type has NO mixed sites, because
`core` is smooth on all of `ℝ^k`. Supplier 2 therefore only has the interior and half cases, but
the frozen I3/I4 leaves cannot use mixed handles either. Either accept that (and check I3/I4
are still provable), or revise `HandleSiteR2` (core smooth on the half-space only) — then the
mixed tube case comes back and is not designed here.

## Ready to import (`HA4Tube` imports everything)
```lean
HandleSiteR2.placement_ne_mixed            : S.placement ≠ .mixed s
ht_oneCoreTubularTarget_iff_nonMixed       : ht_oneCoreTubularTarget U ↔ ha_oneCoreTubularNonMixed U
hcCompactLevelCollarsTarget_of_levelField  : ha_levelFieldTarget U → hcCompactLevelCollarsTarget U
ht_oneCoreTubularTarget_of_parts           : T1 → T2a → T2b → T3 → T4 → ht_oneCoreTubularTarget U
handleCollar_and_tubular_of_parts          : (7 open statements) → handleCollarTarget U ∧ handleTubularTarget U
```
Reusable tools: `ha_tangent_eq_zero`, `ha_bottom_range`, `ha_top_range`,
`ha_core_height_deriv_zero`, `ha_hasDerivAt_along`, `ha_flow_affine`, `ha_flow_strictMono`,
`ha_stay`, `ha_collar_inj_kernel`, `haIb_smooth`, `haIt_smooth`, `haQt_mdifferentiableAt`.

## Open work, in dispatch order (statements frozen in `source/HA2Statements.lean`,
sha256 `e8b1d8f04249adc153555d84ffa54fd0102591f668c5582b06c2843c0aaf616c`)
1. `ha_localLevelFieldTarget` and `ha_glueLevelFieldTarget` — close supplier 1. Independent.
2. `ha_flowRegularityTarget` — first for supplier 2.
3. `ha_centerChartTarget`, `ha_radialFieldTarget` — parallel.
4. `ha_shrinkTubeTarget`, then `ha_adaptTubeTarget` (largest, least certain; two modules).
Routes, existing lemmas and risks: `SPEC.md`. Graph and receipts: `PROOF_DAG.md`. Details: `REPORT.md`.

## Official receipts
HA1Mixed-001, HA2Statements-001, HA3Flow-001, HA3Collar-001, HA4Tube-001: exit 0.
HA5Audit-001: exit 1 (audit name check bug, 1 strike); HA5Audit-002: exit 0, 52,584 closure
constants, only `propext`, `Classical.choice`, `Quot.sound`.
Reproduce: `python3 environment/build.py HA5Audit` from this directory.

No questions pending. Nothing outside this scope was written.
