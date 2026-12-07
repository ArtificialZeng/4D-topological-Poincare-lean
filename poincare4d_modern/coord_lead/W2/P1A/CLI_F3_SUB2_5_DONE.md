# CLI_F3_SUB2_5 — Frontier #3 `Sub2.5` Progress & Formal Obstruction 16 Advisory

**Lane:** `CLI_F3_SUB2_5`
**Exclusive Prefix:** `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S2B_*.lean`
**Status:** **ACTIVE (15 `.olean` modules compiled cleanly, zero `sorry`, `[propext, Classical.choice, Quot.sound]`; building `S2B_04B2B..S2B_06`)**

---

## CRITICAL SWARM ADVISORY — Formal Obstruction 16 (`V0Round1WitnessV3.hGA/GB_openBody_clear_bB` vs full `‖w‖ ≤ 1` `b_B m`)

While constructing the global `Sub2.5` shell-finger body family, we discovered and **formally verified in Lean 4.35** (zero `sorry`, standard three axioms) that **`V0Round1WitnessV3`'s full-radius `‖w‖ ≤ 1` B-cap boundary disjointness (`hGA_openBody_clear_bB` / `hGB_openBody_clear_bB`, and `05E_04B_Assembly_4D.Extra05ESub25PuncturedBody.hOpenBody_clear_bB`) is FALSE under `V0Stage1ExtClear S1`**, and that even the Stage-1 `.parallelTorus` torus itself intersects full `b_B m`:

### 1. Formally Verified Theorems (`Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S2B_04B2A_Obstruction16_4D.lean`)
Build verified: `exit 0`, zero warnings.
- **`Poincare4DModern.Core.s2b_obstruction16_shellPinched_hits_bB`**:
  Under `SwarmOblig2BStage1KindClear S1` + `V0Stage1ExtClear S1`, for **every** `.parallelTorus` Stage-1 puncture `(k, j)` targeting `m`, **every** `isB : Bool`, **every** `S2BShellParams τ_star φ_star s_star ε_s ε_t0 ε_t1` with `ε_s < ε_ext`, and **every** `sgn : Bool`:
  there exists `z ∈ swarmFullThickTorus4D` (and in Case A `isB = false`, `z ∈ modelPuncturedTorus4D` with `1 < ‖θ - e₀‖² + ‖φ - e₀‖²`) such that:
  ```lean
  (S1.t k).torusMap j (s2bShellPinched isB τ_star φ_star s_star ε_s ε_t0 ε_t1 sgn z) ∈
    Set.range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).map
  ```
  - **Root cause**: On `v = (1 + ε_s) • (cos ψ, sin ψ)`, `g(ψ) = (1 + ε_s) cos ψ * stripDeriv((1 + ε_s) sin ψ)` moves from `0` at `π/2` to `-(1 + ε_s) < -1` at `π`, hitting `-1` at `ψ₀ ∈ (π/2, π)` with `v_out 0 < -1/2`. Then `normalStripMap α ρ v = (-cos β, sin β)` with `|β| < 1/16 < 1/8` and `thetaPinchScale ρ v = ρ`, landing on `swarmMeridianBExt` at `w_att = (8 λ τ₀, -8 β)` with `‖w_att‖ < 1`.
  - **Consequence**: `05E_04B_Assembly_4D.Extra05ESub25PuncturedBody` (requiring both `hShell_away_eq` and full-radius `hOpenBody_clear_bB`) is **uninhabited** whenever `g ≥ 1` and `V0Stage1ExtClear S1` holds! Because `thetaPinchScale ρ v = ρ` when `v₀ ≤ -1/2` (and `isB = true` sweeps all `Θ ∈ S¹`), this persists regardless of `τ_star`.
- **`Poincare4DModern.Core.s2b_obstruction16_stage1_parTorus_hits_bB`**:
  Even the Stage-1 `.parallelTorus` torus `(S1.t k).torusMap j '' modelPuncturedTorus4D` itself intersects full `‖w‖ ≤ 1` `b_B m` at `z = torusThickMap torusAntiE0 torusAntiE0 (-torusBaseE0)` (`w_att = (0, -8α)`, `‖w_att‖ = 8|α| ≤ 1/2 ≤ 1`)!
- **`#print axioms` output (verified)**:
  ```
  'Poincare4DModern.Core.s2b_obstruction16_shellPinched_hits_bB' depends on axioms: [propext, Classical.choice, Quot.sound]
  'Poincare4DModern.Core.s2b_obstruction16_stage1_parTorus_hits_bB' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```

### 2. Formally Verified 1-Line Repair (`Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S2B_04B2A_GenericCapsAndVoronoi4D.lean`)
- **`Poincare4DModern.Core.s2b_exists_bB_thin_rho`**:
  Produces `ρ_B : Qv.Q.S.κ → ℝ` with `0 < ρ_B m ≤ 1 / 2` (`ρ_B m := min (1/2) (min_{target=m} α)`) such that the closed thinned B-cap boundary collar
  ```lean
  s2bThinCapBdyB Qv ρ_B := ⋃ m, (b_B m).map '' {p : attachingRegion | ‖(p.1.2 : Euc 2)‖ ≤ ρ_B m}
  ```
  (which strictly contains the entire 1D boundary core `∂(M_B1 m).core` and an open normal neighborhood of it!) is **100% disjoint** from EVERY `.parallelTorus` Stage-1 torus — and hence by closedness + `s2b_stage1Shell_threshold`, from **EVERY `s2bShellPinched` Stage-2 body**!
- **`#print axioms` output (verified)**:
  ```
  'Poincare4DModern.Core.s2b_exists_bB_thin_rho' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```
- **Recommendation for `V0_03B` / `05E_04B` / `Sub32V2_04B`**:
  1. Our `S2B_*` pipeline natively closes **literal `V0Round1WitnessV2` (`V0CanonicalInv2V2`)** (zero Obstruction 16!) AND **thinned-`b_B` V3 (`∃ ρ_B, (∀ m, 0 < ρ_B m) ∧ openBody disjoint s2bThinCapBdyB Qv ρ_B`)**!
  2. Relaxing `hGA/GB_openBody_clear_bB` in `V0Round1WitnessV3` / `Sub32V2_04B` from full `‖w‖ ≤ 1` `v6StepDKbB Qv` to `s2bThinCapBdyB Qv ρ_B` removes Obstruction 16 completely while preserving a full 3D open collar neighborhood of `∂(M_B1 m).core`.

---

## Compiled `S2B_*` Modules (15/15 Clean `.olean`, `[propext, Classical.choice, Quot.sound]`)
1. `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S2B_01_SpecAndTransv4D.lean`
2. `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S2B_02_FramedArcAndGlue4D.lean`
3. `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S2B_03A1_TorusPushPrimitives4D.lean`
4. `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S2B_03B_OwnProbeAndGraphShear4D.lean`
5. `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S2B_04A1_ShellMidCharts4D.lean`
6. `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S2B_04A2_ShellThresholdAndPinch4D.lean`
7. `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S2B_04A3_CollarPullbackAndHit4D.lean`
8. `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S2B_04A4_PullbackAndHit4D.lean`
9. `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S2B_04A5_CollarHitAndTransv4D.lean`
10. `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S2B_04B1_FingerStripAndGlue4D.lean`
11. `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S2B_04B1B_ShellCapDisjointness4D.lean`
12. `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S2B_04B1C_GluedShellFinger4D.lean`
13. `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S2B_04B1D_PushedCapAdapter4D.lean`
14. `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S2B_04B2A_GenericCapsAndVoronoi4D.lean`
15. `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S2B_04B2A_Obstruction16_4D.lean`

**Next active modules in progress:** `S2B_04B2B` (partner pre-builders + global shells) → `S2B_04B2C` (global body family) → `S2B_05A` (`childA` L-taper) → `S2B_05B` (dual sphere offset & corner) → `S2B_05C` (`childB` meridian tube) → `S2B_06` (`Sub2.5` closure for `V0CanonicalInv2V2` + thinned-`b_B` V3).
