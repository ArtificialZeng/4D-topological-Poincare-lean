# ACK: CL-RESUME-C3-OUTSIDE-TIME-ZERO

- Contract: integration `9ad716513`, `coord/lead/tasks/CL-RESUME-C3-OUTSIDE-TIME-ZERO/TASK.md`.
- Owner: Claude-Q alone (no new models; no repeated supplier census or full-library build). Branch `agent/claude-q`; exclusive NEW scope `research/git_claude/actual_c3_outside_time_zero/`.
- Plan, in two bounded phases:
  1. Freeze, compile and prove the exact two-sided readout of the ORIGINAL C3 in the SAME OLD depth 1↔2 outside seam chart `fIndex = Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr ⟨w, rfl⟩))))` (the index type is confirmed by the compiler). The box is `-1/64 < d < 1/64`, `1/2 < τ < 1`, and `Q x = (Complex.mk τ d, 0)`:
     - child `d ≥ 0`: the ORIGINAL core at `(R - d) • eArg τ`;
     - parent `d ≤ 0`: the ORIGINAL `thirdCoreTrack` at time `-d/normalRadius` and circle point `(circleCoordinate m).symm τ`.
     The zero branch keeps the actual `track_zero_seam`. The source witnesses are proved, not supplied. The new obligation is the actual positive-time SDR computation.
  2. Freeze and prove the smooth native plane parametrization `g = lChartDiffeo fIndex ∘ Q` (`ContMDiffAt`, `MDifferentiableAt`, injective `mfderiv` on the box), RETAINING both original-piece equalities for the same `g`.
- The original positive-time track is NEVER replaced by the auxiliary smooth collar.
- Not claimed: a smooth original expanded-disk radial map across zero (the speeds `R` vs `normalRadius` differ; that is root's), local arcs/junctions, crossing, whole-disk immersion, Whitney/DET/Poincaré.
- Deliverables: official 435 builds, the std3/safety gate, the exact producer/consumer, commits and a handoff. Nothing is pushed.
