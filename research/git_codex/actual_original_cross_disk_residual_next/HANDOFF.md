# Handoff: original protected compact-obstacle residual

- Task: CX-ACTUAL-ORIGINAL-CROSS-RESIDUAL-CAPTURE.
- Proof commit: `48a4fea325aee08987a2fcdfea257352165a62ad`.
- Author verification: Lean 4.35; final five builds exit 0, zero warnings; ALL39 including five generated declarations; only propext/Classical.choice/Quot.sound; exact raw/frozen-target equality and owned safety PASS. No independent review claimed.
- Receipt: `build/AuditCompactObstacleResidual-001.json`; evidence: `VERIFICATION.json`.

Import `CompactObstacleResidualCore` or `CompactObstacleResidualRaw` from this scope's objects. Main API: `Poincare4D.ActualOriginalCrossDiskResidualNext.originalProtectedCrossResidualTarget_holds`. It retains the same original B.beta and every supplied obstacle map. The general `compactObstacleResidualTarget_holds` requires only continuity. `CompactObstacleResidualData.finite_whole_hits` and `.finite_interior_hits` transfer finite residual hits to actual original source sets after a relative replacement.

For root's target-curve consumer, set e_i(z)=γ_i(z.re), K_i=ofReal '' Icc 0 1 and use `(R.old_movable i z hz hhit).2` as original movability on the full source. For fixed other disks use their actual compact closed source. No C ⊆ U assertion is needed or proved. Every allowed relative replacement keeps closure V fixed and has all new hits captured in C.

Unresolved: original frontier avoidance is explicit input. Root target-curve preparation and genuine same-family assembly must supply it. The three historical targets in OriginalCrossResidualTarget are compiled definitions only. This packet does not discharge hcross/mixed no-triples, embedded Whitney disks, prescribed framing, DET, actual handle cancellation, or the full Poincare theorem.

All failed/warning attempts and the prior specification checkpoint are preserved. No supplier was rebuilt, no foreign source changed, no push performed. CD index is released after this two-file handoff commit. No new proof package is started under this task.
