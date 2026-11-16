# CLR HANDOFF — requested cone/local case COMPLETE

Requested result: `Poincare4D.ParentCollarLead.coneLocalRemainingCase_holds` in source/CLRRemaining.lean:72, exact hJ-only chosenTube type for every n, sign, k, N, epsilon0>0. Stronger `CLR.remaining_case_prepared` at line58 holds for every PreparedTube. Both signs, both ports, all weights and the entire local interval are proved. No mathematical blocker remains in this allocation.

All 12 first official builds exited 0, with passing identical-source probes before each; zero official failures, no watchdog kills. Receipts:
- build/CLRGeometry-001.json; build/CLRRadius-001.json
- build/CLRPositiveOrder-001.json; build/CLRPositiveCase-001.json
- build/CLRNegativeBase-001.json; build/CLRNegativeOrder-001.json
- build/CLRActiveCase-001.json; build/CLRPolarInverse-001.json
- build/CLRInverseBounds-001.json; build/CLRLowering-001.json
- build/CLRRemaining-001.json; build/CLRAudit-001.json

CLRAudit: exact requested kernel type and unchanged target definition checked; 11 owned modules, 46 owned constants, 43 theorem constants, complete closure39188, exactly std3 axioms. Throwing unknown/safety/closure checks passed. Maximum module length112 lines. PLAN.md explains the alternative to extending existential coercivity: positive phase separation; negative active radial margin; negative zero-weight inverse stability with phase shift<=3*cutGap<eta-X. The whole local interval is covered; no unresolved far phase is omitted.

Review/import entry: source/CLRRemaining.lean. Dependencies are the eleven CLR proof modules in INPUTS.json; use the prepared environment. Read REPORT.md for the proof chain and evidence limits. INPUTS.sha256 binds525 files; all88 module records have matching source/object receipts and source snapshots. Five historical supplier environment changes are explicitly recorded; no fresh dependency rebuild is claimed. EVIDENCE.json and DELIVERY.sha256 bind final results.

Numerical correction: the first exploratory scan had nominal profile slope1/2, despite an early 1/4 claim. It is preserved; the corrected 144000-point scan uses twice the transition width. NUMERICS.md details this. Neither scan is used by Lean.

Old junction/A2 scopes and all other machine paths remained read-only; no agents/network/Git mutation/installs/environment edits. Earlier handoffs, failed probes and receipts are preserved. New independent lead acceptance is PENDING, not claimed.

Only the cone_local field is closed here. Other parent-collar cases and the full original `poincare_4d_topological` remain INCOMPLETE.
