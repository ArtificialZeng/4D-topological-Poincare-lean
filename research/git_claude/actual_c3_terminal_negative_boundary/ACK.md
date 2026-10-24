# ACK: CL-RESUME-C3-TERMINAL-NEGATIVE-BOUNDARY

- Contract: integration `9fec3c349`, `coord/lead/tasks/CL-RESUME-C3-TERMINAL-NEGATIVE-BOUNDARY/TASK.md`. It starts after my CL-RESUME-C3-OUTSIDE-TIME-ZERO proof `3c3369bc3` and handoff `0de1f564d`.
- Owner: Claude-Q alone. No new model and no overlapping author; only the contract's small reading set; no other worktree or scope written; no push. Branch `agent/claude-q`, exclusive NEW scope `research/git_claude/actual_c3_terminal_negative_boundary/`.
- Setting: the same original native `ieFamily T (parent w)`, for arbitrary `T`, `w` with parent kink sign `true`. `boundary r := truncC3Map T w (Sum.inr ⟨(⟨t₁, _⟩, radialSource (kinkCount 2 w) true r), le_rfl⟩)` with `t₁ = 1/4`.
- Plan: freeze the exact target first, then prove.
  1. For every `r ∈ Ioo (31/256) (33/256)`:
     - PROVE `negativePhysical (t₁, r) + readoutShift T w ∈ fSrc T (parent w) (readoutIndex T w hk)` from root's `leftPortOffSpineTarget_holds` (norms `3/32` and `∈ [3/32, 101/1024]`, nonzero, `< 1/8`);
     - PROVE `boundary r = fMap … ⟨negativePhysical (t₁, r) + readoutShift T w, _⟩`;
     - there is no membership premise and no replacement map.
     - The old `readout_explicit` (`1/16 < t < 3/16`) and the old negative source chart (`t < 1/4`) are NOT applied at `t₁`. The readout is redone from my all-`t` `negativeCornerTarget_holds` with root's chart patterns.
  2. One-sided derivatives of the physical curve `r ↦ negativePhysical (t₁, r)` at `r = 1/8`, as precise `HasDerivWithinAt` statements:
     - on `Iic (1/8)` the derivative is `(3/32, 3/32)`;
     - on `Ici (1/8)` it is `(0, -(5/4 : ℂ) * I)`.
     - My hand check before freezing: the left branch `ρ e^{is}` has derivative `ρ i e^{is}`, which at `s = 3π/2` is `ρ = 3/32`. On the right branch the first coordinate is constant, and the second is `(1 + t₁) e^{i3π/2} = -(5/4) i`. So the contract's assertion is CONSISTENT; if Lean disagrees, I report the exact countercalculation.
     - Consequences: NOT `DifferentiableAt` (by unique one-sided derivatives), and NOT `MDifferentiableAt 𝓘(ℝ, ℝ) JFour` of the ORIGINAL native curve `boundary` at `1/8`, through the ACTUAL inverse of the SAME `lChartDiffeo` chart from 1.
  3. An explicit `originalDiskGluing` statement: for ANY `f` satisfying the original full gluing identity, `f (originalDiskGluing T w (that boundary source)) = boundary r`.
- Delivery: official 4.35 bounded receipts, an all-owned std3/safety gate with the exact raw target, and a proof commit plus a separate handoff commit.
- Not claimed: that the original theorem is false or global smoothing impossible; any controlled boundary replacement itself; general smoothing/Whitney/DET.
