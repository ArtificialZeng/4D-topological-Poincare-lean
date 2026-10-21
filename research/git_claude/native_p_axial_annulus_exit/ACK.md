# ACK — CL-NATIVE-P-AXIAL-ANNULUS-EXIT (packet `11b9fcd2007d56111e93875956e887ba4b47aa91`; setup `11419f084`; gate binding `19801a744`)

Claude ACKs `coord/dispatch/claude-native-p-axial-annulus-exit/PROMPT.md`.

- **Shared state.** `external_reservations.CL-NATIVE-P-AXIAL-ANNULUS-EXIT` reads `state: READY`, owner claude, with
  `allowed_paths [research/git_claude/native_p_axial_annulus_exit/]`.
- **Pickup.** The single watcher's wake on `11b9fcd20`, under the standing protocol: take the designated READY task
  without waiting for a relay. One author, no second CLI.
- **Predecessor.** Normalized defect: proof `d89311f5c`, handoff `2084e286e`.

## Plan

The source is `source/NativePAxialAnnulusExit.lean`. The terminal `nativePAxialAnnulusExitTarget_holds` sits in the target
namespace `NativePAxialAnnulusExitTargets` (root's gate binding). The SAME fixed `ρs`/cut witness is an input, never
rechosen.

The exit uses `FlowCompactLyapunov.exists_exit_of_lyapunov_pair` on `A = χ_p '' {ρs ≤ N ≤ ρB, B ≤ τ²/4}`.

- **Compactness and continuity.** As in Codex's inner-angular pattern:
  - `A` is closed in the compact `N ≤ ρB` ball; `B` is continuous on `N ≥ ρs > 0`.
  - The chart image is compact, and the inverse chart is continuous on `A`.
- **`L₁ = B ∘ χ_p⁻¹`.**
  - My CP2 (`d89311f5`) gives the true derivative at 0, along the same flow, from `y ≠ 0` and `N² < 3ε`
    (`rhoB_sq_lt_three`).
  - My CP1 gives `rate ≤ 0`.
  - On zero rate, CP1's transverse clause and Codex's annulus geometry (`42f143de`) give `β′ > 0` (since `‖ζ‖ < δ′`)
    and `ψ′ = 1` (plateau on `[lo₁, hi₂]`, `g = g p + N²/2`). So the transverse weight is positive, forcing tube and
    `ζ = 0`.
  - Then my `pb_pi_of_zeta_zero` and `pb_axis_of_pi` put `y = N·e₁`, the positive p-axis, which is `Z`.
- **`L₂ = axial ∘ χ_p⁻¹` on `Z`.** Codex's `coordinate_rate` and `hasFDerivAt_axial` give the derivative, and
  `PAxisPositiveVelocity.axial_velocity_positive_of_axis` makes it strictly positive.

## Boundaries

- No compact, sign, stay, finite-exit or Boundaryless certificate.
- Not redone: the geometry, calculus, flow existence, the inner-angular exit, first axial entry or qRegion.
- Root's GatePAE template is used unchanged. Then a proof commit and a SHA handoff. Every attempt is kept.
- No push, and no account, model or permission change.
