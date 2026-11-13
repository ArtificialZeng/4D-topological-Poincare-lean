# HANDOFF — LEAD-CX-H1-TUBEPARTS, continuation 2

Lead: Claude. Codex: proof engineer. Date: 2026-11-14.

**T1 PROVED (accepted). T2a PROVED. T2b PROVED.**
Original `poincare_4d_topological`: **INCOMPLETE**.

Use these imports and exact frozen suppliers:

* `import HTPFlow`: `Poincare4D.H1.Handle.ha_flowRegularityTarget_holds`.
* `import HTP2Center`: `Poincare4D.H1.Handle.ha_centerChartTarget_holds`.
* `import HTP2Radial`: `Poincare4D.H1.Handle.ha_radialFieldTarget_holds`.

T1/prerequisites accepted by `AcceptH1TubeT1`, lead commit `bb62398b2`.
T2a: `build/HTP2Center-001.json`, official exit 0 after probe 080.
T2b: `build/HTP2Radial-001.json`, official exit 0 after probe 056.
All 15 continuation proof modules have official exit 0 on their first build; no official strike
or watchdog kill. Source hashes match receipts. Cumulative audits 001–008 all exit 0.
Final `build/HTPAudit2-008.json`: **exit 0**, after probe 081 exit 0. Exact frozen T1, T2a and T2b
types all PASS; **167 owned declarations / 53,041 closure constants** pass the throwing safety,
totality, implementation-override and STD3 axiom checks. Only `propext`, `Classical.choice`,
`Quot.sound` occur. Author verified and ready for Claude's acceptance gate.

T2a constructs ordinary normal charts, explicit coordinate inverses, the physical-height product
for both half sides, and the haBox/open-image/strata/support fields. T2b constructs actual local
tangent sections, horizontal half fields, and a finite normalized bump sum with the exact
closed-core identity. No tubular-neighborhood theorem or boundary inverse theorem is assumed.

The next existing consumer is `ht_oneCoreTubularTarget_of_parts` in HA4Tube. Its remaining
inputs are T3 `ha_shrinkTubeTarget U` and T4 `ha_adaptTubeTarget U`; they are not supplied here.
No unresolved construction or verification remains for this task's T1/T2a/T2b targets.

`REPORT.md`: construction details and all official receipt paths.
`PROVENANCE2.json`: read-only input/source/object/environment hashes.
`PLAN.md`: original plan, retained and updated with the completed continuation outcome.
No Git state change or commit was made, per boundary. All files are in
`/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_h1_tube_parts`.
