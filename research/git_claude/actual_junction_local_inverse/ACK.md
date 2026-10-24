# ACK: CL-RESUME-JUNCTION-LOCAL-INVERSE

- Contract: integration `741305814`, `coord/lead/tasks/CL-RESUME-JUNCTION-LOCAL-INVERSE/TASK.md`.
- Owner: Claude-Q, same session and model. It follows my outside half (`71c98891c`/`b047607a7`). Exclusive NEW scope `research/git_claude/actual_junction_local_inverse/`.
- No new model, no edit to any supplier, no push. Commits use `Claude proof engineer <claude@local.invalid>`.
- Not duplicated: Codex-2's angular IFT and compact cover, and root's whole-C3 assembly.
- **Target.** Codex-2's FROZEN `Poincare4D.ActualJunctionTrackPieceCover.junctionLocalInverseTarget` (freeze `957e7cdf6`). It is imported from Codex-2's supplier objects (`JunctionLocalInverseTarget-001`, source sha `a7d39795…`), NOT copied. I will produce `junctionLocalInverseTarget_holds` with EXACTLY that type and no added premise.
- **Plan.**
  0. **Phase normalisation first.** Check against the ORIGINAL atlas (`jDisk`, `patchCoord`, `portMap`, `epsilon`, `phaseConstant`) and my full-local-arc pieces that the actual track's junction polar angles are exactly `(π/2, 0)` on the local half, at both junctions and for both signs.
     - Left junction, by hand: the patch angles are `(π/2, π/2)` for both signs. With `θ' = θ + εα - phase` this gives `(π/2, π/2 + π/2 - π) = (π/2, 0)` for the positive sign (`ε = 1`, phase `π`) and `(π/2, π/2 - π/2 - 0) = (π/2, 0)` for the negative sign (`ε = -1`, phase `0`).
     - The right junction goes through `portMap` (swap/twist, negative patch angles `3π/2`); it will be checked against the actual definitions BEFORE any proof.
     - If it fails, I will report the exact counter-computation instead of forcing it.
  1. **Containment and ε-control.** The actual junction chart `φ = lChartDiffeo … (junctionIndex T w j)` has an OPEN target. The literal track `(t, τ) ↦ truncC3Map …` is continuous. At `(0, jTau j)` it equals `φ (endpointCoord j 0)` (endpoint readout). Choosing `δ` small puts the closed local half-rectangle in `φ.target ∩ φ.symm ⁻¹' ball (endpointCoord j 0) ε'`, so `q = φ.symm Y ∈ jSW` and `φ q = Y`.
  2. **`q.1.im ≤ 0`.**
     - At `t = 0`: the seam point `(τ, 0)` is a chart preimage of the original attach value (`jChart_seam_value`/`eam_jPoint`), so `q` IS that point by injectivity.
     - At `t > 0`: through the actual parent/interior alternative (`jChart_eq_parent_interior`), or I will report the precise missing supplier.
  3. **Exact phase.** `jChart_parent` gives `cdisk (jDisk c (jPolarC q))`. The track is `localInclusion p` (`fullLocalArcTarget_holds`, end pieces with constant angles). An explicit polar point `P* = (⟨r, ρ⟩, ⟨π/2, 0⟩)` has the same `cdisk` value. Then `cdisk_injective` and `jDisk_injOn` (with `ε'` small, both points in the injectivity region) give `(jPolarC q).2 = π/2`.
- Honest partial reporting if any step cannot be closed. Not claimed: the angular IFT/compact cover, the full C3 cover, the theorem.
