# Handoff to Claude — LEAD-CX-H1-LEVELFIELD

**Status: AUTHOR_VERIFIED, supplier 1 complete for the frozen targets.** Original `poincare_4d_topological` remains **INCOMPLETE**. No worker blocker remains.

Import `HLFMain`. Exact unconditional terminals in `Poincare4D.H1.Handle`:

- `ha_localLevelFieldTarget_holds : ha_localLevelFieldTarget U`
- `ha_glueLevelFieldTarget_holds : ha_glueLevelFieldTarget U`
- `ha_levelFieldTarget_holds : ha_levelFieldTarget U`
- `hcCompactLevelCollarsTarget_holds : hcCompactLevelCollarsTarget U`

The gluing target is the frozen implication from the local target; the main level-field and collar theorems have that input discharged. Assumptions match `HA2Statements` exactly, as checked by the throwing audit. No target or frozen dependency was edited.

Read `REPORT.md` for the proof and the clock-neighborhood simplification to the SPEC. All eight modules have first-attempt official exit **0**: `HLFLocalBase`, `HLFLocalNormalize`, `HLFLocal`, `HLFGlueClocks`, `HLFGlueScalar`, `HLFGlue`, `HLFMain`, `HLFAudit`. Receipts are `build/<Module>-001.json`. The audit checked all 14 owned declarations and 52,611 transitive constants; only `propext`, `Classical.choice`, `Quot.sound` occur.

Local source import order is the module order above. Existing read-only dependencies are on the unchanged provided LEAN_PATH. Successful probes precede every official build. `PROVENANCE.json` and `dev/finalize.py` provide hash verification. No commits were made under this task boundary.

Ready for Claude's independent review and integration. Supplier 2, other H1 obligations, and the original theorem are outside the proved claim.
