# Freeze: CL-RESUME-C3-TERMINAL-NEGATIVE-BOUNDARY

- **Build.** `source/C3TerminalNegBoundaryTarget.lean` is built as `build/C3TerminalNegBoundaryTarget-001.json`:
  - exit 0, zero warnings, std3, peak 4.06 GB;
  - source `2184f8487505…`, olean `1e6c48ec1054…`, environment `ec10e0296910…`;
  - byte-identical to probe run `002`. Probe run `001` is kept: there the clause-1 chart inverse lacked the `letI` charted-space instance.
- It is committed BEFORE any proof.
- **Environment.** My objects directory, then root's COMMITTED `actual_c3_rounding_native` LEAN_PATH verbatim (854 entries).
  - Before the build I checked that none of the module names `C3TerminalNegBoundaryTarget`, `C3TerminalNegBoundary` and `AuditC3TerminalNegBoundary` occurs on that path.
  - This is the shadowing lesson from the previous task.
- **Data.**
  - `terminalSource T w r = Sum.inr ⟨(⟨t₁, t₁_mem⟩, radialSource (kinkCount 2 w) true r), le_rfl⟩`;
  - `terminalBoundary T w r = truncC3Map T w (terminalSource T w r)`, the literal map.
- **Target `terminalNegativeBoundaryTarget`.**
  1. Readout. For all `T`, `w` with `hk` (sign `true`) and every `r ∈ Ioo (31/256) (33/256)`:
     - `∃ h : negativePhysical (t₁, r) + readoutShift T w ∈ fSrc … (readoutIndex T w hk)`;
     - `terminalBoundary T w r = fMap … ⟨_, h⟩`;
     - `(lChartDiffeo (ieFamily T _) (readoutIndex T w hk)).toPartialEquiv.symm (terminalBoundary T w r) = negativePhysical (t₁, r) + readoutShift T w`.
     There is no membership premise.
  2. One-sided derivatives and non-differentiability:
     - `HasDerivWithinAt (fun r => negativePhysical (t₁, r)) (3/32, 3/32) (Iic (1/8)) (1/8)`;
     - `HasDerivWithinAt … (0, -(5/4 : ℂ) * I) (Ici (1/8)) (1/8)`;
     - `¬ DifferentiableAt ℝ (fun r => negativePhysical (t₁, r)) (1/8)`;
     - for every `T`, `w` with sign `true`, `¬ MDifferentiableAt 𝓘(ℝ, ℝ) JFour (terminalBoundary T w) (1/8)` under the ORIGINAL `lChartedSpace`.
  3. Gluing. For all `T`, `w`:
     - there is a continuous `f` with `∀ x, f (originalDiskGluing T w x) = truncC3Map T w x` (the baseline);
     - for ANY `f` with that identity, `∀ r, f (originalDiskGluing T w (terminalSource T w r)) = terminalBoundary T w r`;
     - and (sign `true`) the composite `r ↦ f (originalDiskGluing (terminalSource r))` is not `MDifferentiableAt` at `1/8`.
- **Hand check of 2 before freezing.**
  - For `r ≤ 1/8` the curve is `ρ e^{i(3π/2 + r - 1/8)}` in both coordinates, with `ρ = (1 - 1/4)/8 = 3/32`. The derivative is `ρ i e^{i3π/2} = ρ`.
  - For `r ≥ 1/8` (the branches agree at `1/8`) the first coordinate is constant. The second is `(ρ + (5/4)(r - 1/8)) e^{i3π/2}`, with derivative `(5/4)(-i)`.
- No contract assertion is weakened. The old `readout_explicit` (`t < 3/16`) is not used at `t₁`.
