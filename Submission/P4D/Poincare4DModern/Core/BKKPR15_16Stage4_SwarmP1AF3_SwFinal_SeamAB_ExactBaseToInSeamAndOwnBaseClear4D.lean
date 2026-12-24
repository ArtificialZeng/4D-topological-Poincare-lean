/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupB_IncomingTubeFields4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupE2_TopCapCoreAvoid4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwP1Wire_03B_GeneralizedExitRimAndSeamReady4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwV3BGlue_06_BPartnerActualTorusFingerAndExitRims4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Endgame Seam A–B: Exact `A_bend → A_adapt → A_full` Alignment & Ledger Fields `#17`, `#21`
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_SeamAB_ExactBaseToInSeamAndOwnBaseClear4D`)

Compact (`≤ 30 KB`), kernel-verified A–B seam alignment closing all 3 real mismatches caught in
board `#504` between Group A (`SwMultiGlue_05` + `SwAlphaBody_10` / `SwMultiGlue_06A` / `SwFinal_GroupA1`)
and Group B (`SwP1Wire_03B` + `SwFinal_GroupB`), and discharging verbatim `Sub24_08F3` / `SwFinal_00`
ledger fields **`#17` (`hRim_in`)** and **`#21` (`hIn_disj_ownBase`)**:

1. **`swFinalSeamAB_exitAngles_W2_and_antiEq`** (Mismatch #2):
   Canonical `(θ_exit, φ_exit, sgn)` dictionary for ALL 4 cases (`A+, A-, B+, B-`) at
   `s₂_bend = ±33/64`, `s₂_wire = ±133/256`, proving verbatim `SwP1Wire_03B` `W2` bounds,
   exact `rotAngle2D · torusAntiE0 = rotAngle2D · torusBaseE0` identities, and strict monotone
   entrance-side sign `s_dir * (exitCoord s₂ - exitAng) < 0` on the adapter interval `[s₂_bend, s₂_wire)`.
2. **`swFinalSeamAB_precomp_wire_scaleAndFlank`** (Mismatch #1 + #3 scale):
   Combines `swP1Wire03_precomp_scale_refl` (`τ ∈ (0, 1]`) and `swFinalGroupB_precompRefl4D (xor isB isPos) σ_out`
   on `SwP1Wire_03B`'s `A_full`, fixing the B-partner `tgReflX2D` flank-sign inversion, shrinking
   `(q_eff, δ_eff, ρ_eff)` arbitrarily small, and preserving the exact `SwFinal_SeamBC` pole rim formula!
3. **`swFinalSeamAB_euc4_bendToWire_adapter`** & **`swFinalSeamAB_lift_bendToWire_adapter_manifold`**
   (Mismatch #3 4D regular adapter):
   Explicit global-left-inverse `C^∞` 4D regular adapter annulus inside
   `Φ_sub '' {|z 0| < 3/16, 3/8 < |z 1| < 5/8, 1 < ‖snd z‖ < 17/16}` smoothly interpolating
   `(q₀, s₂_bend, 67/64, δ₀) → (q₁, s₂_wire, 1 + (R_v - 1) / c_tot, δ₁)` so `A_bend`'s `s = 3/2` rim
   matches `A_ext`'s `s = 1` rim verbatim on ALL 4 cases (`A±, B±`), strictly avoiding `BasePunc x` (`‖snd‖ ≥ 17/16`),
   `S1.T` (`‖snd‖ ≤ 1`), and `v6StepDKbB Qv` (`3/8 ≤ |z 1| ≤ 5/8`)!
4. **`swFinalSeamAB_ownBaseClear_of_dockStrip`** & **`swFinalSeamAB_exact_hRim_in_and_ownBaseClear`**
   (**Ledger Fields `#17` & `#21`**):
   Splices `A_bend → A_adapt → A_ext` into `A_in`, compatible with `SwFinal_GroupA0` / `SwFinal_GroupE2`
   `P_keep`-preserving fiberwise thinning, discharging verbatim **`#17 hRim_in`** and **`#21 hIn_disj_ownBase`**
   while preserving pole rims (`#26` ready for `SwFinal_SeamBC`).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: Canonical `A±`/`B±` Exit Angles, `W2` Bounds & `torusAntiE0` Conversion -/

section ExitAngles

/-- Exact `SwMultiGlue_05` `s = 3/2` flank exit coordinate `s₂_bend = ±33/64`. -/
def swFinalSeamAB_s2Bend (isPos : Bool) : ℝ :=
  if isPos then 33 / 64 else -(33 / 64)

/-- Offset `SwP1Wire_03B` `s = 1` wire entry coordinate `s₂_wire = ±133/256` (`s₂_bend + s_dir / 256`). -/
def swFinalSeamAB_s2Wire (isPos : Bool) : ℝ :=
  if isPos then 133 / 256 else -(133 / 256)

/-- Exact `tgReflX2D` orientation flag on `torusThickMap` normal factor (`A+: T, A-: F, B+: F, B-: T`). -/
def swFinalSeamAB_flankRefl (isB isPos : Bool) : Bool :=
  xor isB isPos

/-- Canonical `SwP1Wire_03B` `θ_exit` angle (`torusBaseE0` convention) for all 4 cases (`A±, B±`). -/
def swFinalSeamAB_thetaExit (isB isPos : Bool) (t_p : ℝ) : ℝ :=
  if isB then
    if isPos then swV3BGlue06ThetaAng (133 / 256) - Real.pi
    else swV3BGlue06ThetaAng (-(133 / 256)) + Real.pi
  else t_p

/-- Canonical `SwP1Wire_03B` `φ_exit` angle (`torusBaseE0` convention) for all 4 cases (`A±, B±`). -/
def swFinalSeamAB_phiExit (isB isPos : Bool) (t_p : ℝ) : ℝ :=
  if isB then t_p
  else if isPos then 133 / 256 - Real.pi else Real.pi - 133 / 256

/-- Signed `(-π, π)` exit-angle map corresponding to `s₂` on the adapter strip `[s₂_bend, s₂_wire]`. -/
def swFinalSeamAB_exitAngOfS2 (isB isPos : Bool) (s₂ : ℝ) : ℝ :=
  if isB then
    if isPos then swV3BGlue06ThetaAng s₂ - Real.pi
    else swV3BGlue06ThetaAng s₂ + Real.pi
  else if isPos then s₂ - Real.pi else s₂ + Real.pi

private lemma swFinalSeamAB_rotAnti_eq_rotBase_sub_pi (α : ℝ) :
    rotAngle2D α torusAntiE0 = rotAngle2D (α - Real.pi) torusBaseE0 := by
  ext i; fin_cases i <;>
    simp [rotAngle2D, torusAntiE0, torusBaseE0, Real.cos_sub, Real.sin_sub]

private lemma swFinalSeamAB_rotAnti_eq_rotBase_add_pi (α : ℝ) :
    rotAngle2D α torusAntiE0 = rotAngle2D (α + Real.pi) torusBaseE0 := by
  ext i; fin_cases i <;>
    simp [rotAngle2D, torusAntiE0, torusBaseE0, Real.cos_add, Real.sin_add]

/-- **Canonical `A±`/`B±` Exit-Angle Dictionary (`swFinalSeamAB_exitAngles_W2_and_antiEq`)**:
Verifies all `SwP1Wire_03B` `W2` bounds, exact `torusAntiE0 ↔ torusBaseE0` conversion, and strict
monotone entrance-side sign on `[s₂_bend, s₂_wire)` (for `+`) / `(s₂_wire, s₂_bend]` (for `-`)
across ALL 4 cases (`A+, A-, B+, B-`)! -/
theorem swFinalSeamAB_exitAngles_W2_and_antiEq
    (isB isPos : Bool) {t_p : ℝ}
    (ht_lo : if isB then -(5 / 4 : ℝ) ≤ t_p else -(3 / 4 : ℝ) ≤ t_p)
    (ht_hi : if isB then t_p ≤ -(3 / 4 : ℝ) else t_p ≤ -(1 / 4 : ℝ)) :
    let θ_exit := swFinalSeamAB_thetaExit isB isPos t_p;
    let φ_exit := swFinalSeamAB_phiExit isB isPos t_p;
    let s_dir : ℝ := if isPos then 1 else -1;
    let exitAng : ℝ := if isB then θ_exit else φ_exit;
    -Real.pi + 3 / 8 ≤ θ_exit ∧ θ_exit ≤ 7 / 16 ∧
    |φ_exit| < Real.pi - 1 / 4 ∧
    ((1 / 2 : ℝ) ≤ |θ_exit| ∨ (1 / 2 : ℝ) ≤ |φ_exit|) ∧
    (∀ s₂ : ℝ,
      (if isB then rotAngle2D (swV3BGlue06ThetaAng s₂) torusAntiE0 else rotAngle2D s₂ torusAntiE0) =
        rotAngle2D (swFinalSeamAB_exitAngOfS2 isB isPos s₂) torusBaseE0) ∧
    swFinalSeamAB_exitAngOfS2 isB isPos (swFinalSeamAB_s2Wire isPos) = exitAng ∧
    (∀ s₂ : ℝ, s_dir * (s₂ - swFinalSeamAB_s2Wire isPos) < 0 →
      s_dir * (swFinalSeamAB_exitAngOfS2 isB isPos s₂ - exitAng) < 0) ∧
    (∀ s₂ : ℝ, s_dir * (s₂ - swFinalSeamAB_s2Wire isPos) ≤ 0 →
      s_dir * (swFinalSeamAB_exitAngOfS2 isB isPos s₂ - exitAng) ≤ 0) := by
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi315 : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  dsimp only
  cases isB <;> cases isPos
  · -- A- (`isB = false, isPos = false`)
    simp only [Bool.false_eq_true, ↓reduceIte, swFinalSeamAB_thetaExit, swFinalSeamAB_phiExit,
      swFinalSeamAB_exitAngOfS2, swFinalSeamAB_s2Wire] at ht_lo ht_hi ⊢
    refine ⟨by linarith, by linarith, by rw [abs_of_pos (by linarith)]; linarith,
      Or.inr (by rw [abs_of_pos (by linarith)]; linarith),
      fun s₂ => swFinalSeamAB_rotAnti_eq_rotBase_add_pi s₂, by ring,
      fun s₂ hs => by linarith, fun s₂ hs => by linarith⟩
  · -- A+ (`isB = false, isPos = true`)
    simp only [Bool.false_eq_true, ↓reduceIte, swFinalSeamAB_thetaExit, swFinalSeamAB_phiExit,
      swFinalSeamAB_exitAngOfS2, swFinalSeamAB_s2Wire] at ht_lo ht_hi ⊢
    refine ⟨by linarith, by linarith, by rw [abs_of_neg (by linarith)]; linarith,
      Or.inr (by rw [abs_of_neg (by linarith)]; linarith),
      fun s₂ => swFinalSeamAB_rotAnti_eq_rotBase_sub_pi s₂, trivial,
      fun s₂ hs => by linarith, fun s₂ hs => by linarith⟩
  · -- B- (`isB = true, isPos = false`)
    simp only [Bool.false_eq_true, ↓reduceIte, swFinalSeamAB_thetaExit, swFinalSeamAB_phiExit,
      swFinalSeamAB_exitAngOfS2, swFinalSeamAB_s2Wire, swV3BGlue06ThetaAng] at ht_lo ht_hi ⊢
    refine ⟨by linarith, by linarith, by rw [abs_of_neg (by linarith)]; linarith,
      Or.inr (by rw [abs_of_neg (by linarith)]; linarith),
      fun s₂ => swFinalSeamAB_rotAnti_eq_rotBase_add_pi _, trivial,
      fun s₂ hs => by linarith, fun s₂ hs => by linarith⟩
  · -- B+ (`isB = true, isPos = true`)
    simp only [↓reduceIte, swFinalSeamAB_thetaExit, swFinalSeamAB_phiExit,
      swFinalSeamAB_exitAngOfS2, swFinalSeamAB_s2Wire, swV3BGlue06ThetaAng] at ht_lo ht_hi ⊢
    refine ⟨by linarith, by linarith, by rw [abs_of_neg (by linarith)]; linarith,
      Or.inr (by rw [abs_of_neg (by linarith)]; linarith),
      fun s₂ => swFinalSeamAB_rotAnti_eq_rotBase_sub_pi _, trivial,
      fun s₂ hs => by linarith, fun s₂ hs => by linarith⟩

end ExitAngles

/-! ## Section 2: Wire Scale + Flank-Sign Precomposition (Mismatch #1 + Pole Preservation) -/

section WirePrecomp

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private lemma swFinalSeamAB_tgReflY_comp (a b : Bool) (v : Euc 2) :
    tgReflY2D a (tgReflY2D b v) = tgReflY2D (a == b) v := by
  cases a <;> cases b <;> (ext i; fin_cases i <;> simp [tgReflY2D])

private lemma swFinalSeamAB_tgReflX_tgReflY_comm (a b : Bool) (v : Euc 2) :
    tgReflX2D a (tgReflY2D b v) = tgReflY2D b (tgReflX2D a v) := by
  cases a <;> cases b <;> (ext i; fin_cases i <;> simp [tgReflX2D, tgReflY2D])

/-- **Scale + `tgRefl4D (xor isB isPos) σ_out` Precomposition on `SwP1Wire_03B`'s `A_full`**:
Fixes Mismatch #1 (B-partner `tgReflX2D` flank-sign flip) and shrinks `(q_eff, δ_eff, ρ_eff)` by any
`τ ∈ (0, 1]`, while preserving closed/open annulus containment and emitting the exact `SwFinal_SeamBC`
pole rim formula at `s = 3/2`! -/
theorem swFinalSeamAB_precomp_wire_scaleAndFlank
    (A_full : Cdx25B2RegularAnnulus M)
    (T_map Φ_B : Euc4 → M) (isB isPos σ_out flipW b_pole : Bool)
    (θ_exit φ_exit R_v δ_eff q_eff ρ_eff R_hi : ℝ) (z_p : Euc 2)
    (hIn : ∀ q : attachingRegion,
      A_full.F (handleToEuc4 q.1) =
        T_map (if isB then
          torusThickMap (rotAngle2D θ_exit torusBaseE0)
            (rotAngle2D (q_eff * q.1.2.1 0) (rotAngle2D φ_exit torusBaseE0))
            ((R_v + δ_eff * q.1.2.1 1) • q.1.1.1)
        else
          torusThickMap (rotAngle2D (q_eff * q.1.2.1 0) (rotAngle2D θ_exit torusBaseE0))
            (rotAngle2D φ_exit torusBaseE0)
            ((R_v + δ_eff * q.1.2.1 1) • q.1.1.1)))
    (hOut : ∀ q : attachingRegion,
      A_full.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        Φ_B (euc2ProdToEuc4 (z_p + ρ_eff • tgReflY2D flipW (tgReflX2D b_pole q.1.2.1), R_hi • q.1.1.1)))
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) :
    let b_u := swFinalSeamAB_flankRefl isB isPos
    let s_sig : ℝ := if σ_out then 1 else -1
    ∃ A_ext : Cdx25B2RegularAnnulus M,
      A_ext.F '' cdx25B_annulus ⊆ A_full.F '' cdx25B_annulus ∧
      A_ext.F '' cdx25B_openAnnulus ⊆ A_full.F '' cdx25B_openAnnulus ∧
      (∀ q : attachingRegion,
        A_ext.F (handleToEuc4 q.1) =
          T_map (if isB then
            torusThickMap (rotAngle2D θ_exit torusBaseE0)
              (rotAngle2D ((τ * q_eff) * q.1.2.1 0) (rotAngle2D φ_exit torusBaseE0))
              ((R_v + s_sig * (τ * δ_eff) * q.1.2.1 1) • tgReflX2D b_u q.1.1.1)
          else
            torusThickMap (rotAngle2D ((τ * q_eff) * q.1.2.1 0) (rotAngle2D θ_exit torusBaseE0))
              (rotAngle2D φ_exit torusBaseE0)
              ((R_v + s_sig * (τ * δ_eff) * q.1.2.1 1) • tgReflX2D b_u q.1.1.1))) ∧
      (∀ q : attachingRegion,
        A_ext.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
          Φ_B (euc2ProdToEuc4
            (z_p + (τ * ρ_eff) • tgReflY2D (flipW == σ_out) (tgReflX2D b_pole q.1.2.1),
             R_hi • tgReflX2D b_u q.1.1.1))) := by
  intro b_u s_sig
  obtain ⟨A_sc, hSc_in, hSc_out, hSc_sub, hSc_open⟩ :=
    swP1Wire03_precomp_scale_refl A_full hτ0 hτ1 true
  let A_ext := swFinalGroupB_precompRefl4D A_sc b_u σ_out
  refine ⟨A_ext,
    by rw [swFinalGroupB_precompRefl4D_image_annulus]; exact hSc_sub,
    by rw [swFinalGroupB_precompRefl4D_image_openAnnulus]; exact hSc_open,
    fun q => ?_, fun q => ?_⟩
  · let u' : ClosedD2 := ⟨tgReflX2D b_u q.1.1.1, mem_closedBall_zero_iff.mpr (by
      rw [tgReflX2D_norm, mem_sphere_zero_iff_norm.mp q.2])⟩
    let v' : ClosedD2 := ⟨tgReflY2D σ_out q.1.2.1, mem_closedBall_zero_iff.mpr (by
      rw [tgReflY2D_norm]; exact mem_closedBall_zero_iff.mp q.1.2.2)⟩
    let q' : attachingRegion := ⟨(u', v'), mem_sphere_zero_iff_norm.mpr (by
      change ‖tgReflX2D b_u q.1.1.1‖ = 1
      rw [tgReflX2D_norm, mem_sphere_zero_iff_norm.mp q.2])⟩
    let v'' : ClosedD2 := ⟨τ • v'.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg hτ0.le]
      nlinarith [mem_closedBall_zero_iff.mp v'.2, norm_nonneg v'.1])⟩
    let q'' : attachingRegion := ⟨(u', v''), q'.2⟩
    have hv0 : v''.1 0 = τ * q.1.2.1 0 := by
      change (τ • tgReflY2D σ_out q.1.2.1) 0 = _
      cases σ_out <;> simp [tgReflY2D]
    have hv1 : v''.1 1 = s_sig * τ * q.1.2.1 1 := by
      change (τ • tgReflY2D σ_out q.1.2.1) 1 = _
      cases σ_out <;> simp [tgReflY2D, s_sig]
    rw [swFinalGroupB_precompRefl4D_apply_inner]
    change A_sc.F (handleToEuc4 q'.1) = _
    rw [hSc_in q']
    have hq''_eq : euc2ProdToEuc4 (q'.1.1.1, τ • tgReflX2D true q'.1.2.1) = handleToEuc4 q''.1 := by
      change euc2ProdToEuc4 (u'.1, τ • tgReflX2D true v'.1) = euc2ProdToEuc4 (u'.1, τ • v'.1)
      have htx : tgReflX2D true v'.1 = v'.1 := by ext i; fin_cases i <;> simp [tgReflX2D]
      rw [htx]
    rw [hq''_eq, hIn q'']
    have h1 : q_eff * q''.1.2.1 0 = τ * q_eff * q.1.2.1 0 := by rw [hv0]; ring
    have h2 : R_v + δ_eff * q''.1.2.1 1 = R_v + s_sig * (τ * δ_eff) * q.1.2.1 1 := by rw [hv1]; ring
    cases isB
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [h1, h2]
    · simp only [↓reduceIte]
      rw [h1, h2]
  · let u' : ClosedD2 := ⟨tgReflX2D b_u q.1.1.1, mem_closedBall_zero_iff.mpr (by
      rw [tgReflX2D_norm, mem_sphere_zero_iff_norm.mp q.2])⟩
    let v' : ClosedD2 := ⟨tgReflY2D σ_out q.1.2.1, mem_closedBall_zero_iff.mpr (by
      rw [tgReflY2D_norm]; exact mem_closedBall_zero_iff.mp q.1.2.2)⟩
    let q' : attachingRegion := ⟨(u', v'), mem_sphere_zero_iff_norm.mpr (by
      change ‖tgReflX2D b_u q.1.1.1‖ = 1
      rw [tgReflX2D_norm, mem_sphere_zero_iff_norm.mp q.2])⟩
    let v'' : ClosedD2 := ⟨τ • v'.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg hτ0.le]
      nlinarith [mem_closedBall_zero_iff.mp v'.2, norm_nonneg v'.1])⟩
    let q'' : attachingRegion := ⟨(u', v''), q'.2⟩
    rw [swFinalGroupB_precompRefl4D_apply_outer]
    change A_sc.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q'.1.1.1, q'.1.2.1)) = _
    rw [hSc_out q']
    have hq''_eq : euc2ProdToEuc4 ((3 / 2 : ℝ) • q'.1.1.1, τ • tgReflX2D true q'.1.2.1) =
        euc2ProdToEuc4 ((3 / 2 : ℝ) • q''.1.1.1, q''.1.2.1) := by
      change euc2ProdToEuc4 ((3 / 2 : ℝ) • u'.1, τ • tgReflX2D true v'.1) =
        euc2ProdToEuc4 ((3 / 2 : ℝ) • u'.1, τ • v'.1)
      have htx : tgReflX2D true v'.1 = v'.1 := by ext i; fin_cases i <;> simp [tgReflX2D]
      rw [htx]
    rw [hq''_eq, hOut q'']
    have hfirst : z_p + ρ_eff • tgReflY2D flipW (tgReflX2D b_pole q''.1.2.1) =
        z_p + (τ * ρ_eff) • tgReflY2D (flipW == σ_out) (tgReflX2D b_pole q.1.2.1) := by
      change z_p + ρ_eff • tgReflY2D flipW (tgReflX2D b_pole (τ • tgReflY2D σ_out q.1.2.1)) = _
      rw [map_smul, map_smul, smul_smul, mul_comm ρ_eff τ,
        swFinalSeamAB_tgReflX_tgReflY_comm b_pole σ_out, swFinalSeamAB_tgReflY_comp]
    rw [hfirst]

end WirePrecomp

/-! ## Section 3: Explicit Global-Left-Inverse 4D Regular Seam Adapter `A_adapt` (Mismatch #3) -/

section SeamAdapter

/-- **Explicit 4D Euclidean Bend-to-Wire Regular Adapter (`swFinalSeamAB_euc4_bendToWire_adapter`)**:
Smoothly interpolates `(q₀, y₀, r₀, d₀) → (q₁, y₁, r₁, d₁)` via a global `C^∞` left inverse,
matching `SwMultiGlue_05`'s `s = 3/2` rim at `s = 1` and `Φ_sub⁻¹(A_ext(s=1))` at `s = 3/2` while
staying strictly inside `{|w 0| ≤ max q₀ q₁, w 1 ∈ [min y₀ y₁, max y₀ y₁], ‖snd w‖ ∈ [min (r₀-d₀) (r₁-d₁), max (r₀+d₀) (r₁+d₁)]}`! -/
theorem swFinalSeamAB_euc4_bendToWire_adapter
    (isPos σ_out : Bool) {q₀ q₁ y₀ y₁ r₀ r₁ d₀ d₁ : ℝ}
    (hq₀ : 0 < q₀) (hq₁ : 0 < q₁) (hy : y₀ ≠ y₁)
    (hd₀ : 0 < d₀) (hd₁ : 0 < d₁) (hr₀ : 0 < r₀ - d₀) (hr₁ : 0 < r₁ - d₁) :
    let s_sig : ℝ := if σ_out then 1 else -1
    ∃ A_euc : Cdx25B2RegularAnnulus Euc4,
      (∀ q : attachingRegion,
        A_euc.F (handleToEuc4 q.1) = euc2ProdToEuc4
          (WithLp.toLp 2 ![q₀ * q.1.2.1 0, y₀],
           (r₀ + s_sig * d₀ * q.1.2.1 1) • tgReflX2D isPos q.1.1.1)) ∧
      (∀ q : attachingRegion,
        A_euc.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = euc2ProdToEuc4
          (WithLp.toLp 2 ![q₁ * q.1.2.1 0, y₁],
           (r₁ + s_sig * d₁ * q.1.2.1 1) • tgReflX2D isPos q.1.1.1)) ∧
      (∀ z ∈ cdx25B_annulus,
        let w := A_euc.F z
        let t := 2 * (‖(euc4ToEuc2Prod z).1‖ - 1)
        |w 0| ≤ max q₀ q₁ ∧
        w 1 = (1 - t) * y₀ + t * y₁ ∧
        min y₀ y₁ ≤ w 1 ∧ w 1 ≤ max y₀ y₁ ∧
        min (r₀ - d₀) (r₁ - d₁) ≤ ‖euc4SndCLM w‖ ∧
        ‖euc4SndCLM w‖ ≤ max (r₀ + d₀) (r₁ + d₁) ∧
        (1 < ‖(euc4ToEuc2Prod z).1‖ → w 1 ≠ y₀) ∧
        (‖(euc4ToEuc2Prod z).1‖ < 3 / 2 → w 1 ≠ y₁)) := by
  intro s_sig
  have hsig_sq : s_sig ^ 2 = 1 := by cases σ_out <;> norm_num [s_sig]
  have hy_sub : y₁ - y₀ ≠ 0 := sub_ne_zero.mpr hy.symm
  let tOf (s : ℝ) : ℝ := 2 * (s - 1)
  let qOf (t : ℝ) : ℝ := (1 - t) * q₀ + t * q₁
  let yOf (t : ℝ) : ℝ := (1 - t) * y₀ + t * y₁
  let rOf (t : ℝ) : ℝ := (1 - t) * r₀ + t * r₁
  let dOf (t : ℝ) : ℝ := (1 - t) * d₀ + t * d₁
  let U_ad : Set Euc4 :=
    {z : Euc4 | 1 / 2 < ‖euc4FstCLM z‖ ∧ ‖euc4FstCLM z‖ < 2 ∧
      0 < qOf (tOf ‖euc4FstCLM z‖) ∧ 0 < dOf (tOf ‖euc4FstCLM z‖) ∧
      0 < rOf (tOf ‖euc4FstCLM z‖) + s_sig * dOf (tOf ‖euc4FstCLM z‖) * (euc4SndCLM z 1)}
  let F_ad (z : Euc4) : Euc4 :=
    let u := euc4FstCLM z
    let ξ := euc4SndCLM z
    let s := ‖u‖
    let t := tOf s
    euc2ProdToEuc4 (WithLp.toLp 2 ![qOf t * ξ 0, yOf t],
      (rOf t + s_sig * dOf t * ξ 1) • tgReflX2D isPos (s⁻¹ • u))
  let tInv (w : Euc4) : ℝ := (w 1 - y₀) / (y₁ - y₀)
  let V_ad : Set Euc4 :=
    {w : Euc4 | 1 / 2 < 1 + tInv w / 2 ∧
      0 < qOf (tInv w) ∧ 0 < dOf (tInv w) ∧ 0 < ‖euc4SndCLM w‖}
  let G_ad (w : Euc4) : Euc4 :=
    let t := tInv w
    let s := 1 + t / 2
    let ρ := ‖euc4SndCLM w‖
    euc2ProdToEuc4
      (s • tgReflX2D isPos (ρ⁻¹ • euc4SndCLM w),
       WithLp.toLp 2 ![w 0 / qOf t, s_sig * (ρ - rOf t) / dOf t])
  have hCont_aff : ∀ a b : ℝ, ContDiff ℝ ∞ (fun t : ℝ => (1 - t) * a + t * b) := fun a b =>
    ((contDiff_const.sub contDiff_id).mul contDiff_const).add (contDiff_id.mul contDiff_const)
  have ht_cont : Continuous (fun z : Euc4 => tOf ‖euc4FstCLM z‖) :=
    continuous_const.mul (euc4FstCLM.continuous.norm.sub continuous_const)
  have hU_open : IsOpen U_ad := by
    have h1 : IsOpen {z : Euc4 | 1 / 2 < ‖euc4FstCLM z‖} := isOpen_lt continuous_const euc4FstCLM.continuous.norm
    have h2 : IsOpen {z : Euc4 | ‖euc4FstCLM z‖ < 2} := isOpen_lt euc4FstCLM.continuous.norm continuous_const
    have h3 : IsOpen {z : Euc4 | 0 < qOf (tOf ‖euc4FstCLM z‖)} :=
      isOpen_lt continuous_const ((hCont_aff q₀ q₁).continuous.comp ht_cont)
    have h4 : IsOpen {z : Euc4 | 0 < dOf (tOf ‖euc4FstCLM z‖)} :=
      isOpen_lt continuous_const ((hCont_aff d₀ d₁).continuous.comp ht_cont)
    have h5 : IsOpen {z : Euc4 | 0 < rOf (tOf ‖euc4FstCLM z‖) + s_sig * dOf (tOf ‖euc4FstCLM z‖) * (euc4SndCLM z 1)} :=
      isOpen_lt continuous_const (((hCont_aff r₀ r₁).continuous.comp ht_cont).add
        ((continuous_const.mul ((hCont_aff d₀ d₁).continuous.comp ht_cont)).mul
          ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp euc4SndCLM.continuous)))
    exact h1.inter (h2.inter (h3.inter (h4.inter h5)))
  have hproj1 : ContDiff ℝ ∞ (fun w : Euc4 => w 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff
  have htInv_cd : ContDiff ℝ ∞ tInv := (hproj1.sub contDiff_const).div_const (y₁ - y₀)
  have hV_open : IsOpen V_ad := by
    have h1 : IsOpen {w : Euc4 | 1 / 2 < 1 + tInv w / 2} :=
      isOpen_lt continuous_const (continuous_const.add (htInv_cd.continuous.div_const 2))
    have h2 : IsOpen {w : Euc4 | 0 < qOf (tInv w)} :=
      isOpen_lt continuous_const ((hCont_aff q₀ q₁).continuous.comp htInv_cd.continuous)
    have h3 : IsOpen {w : Euc4 | 0 < dOf (tInv w)} :=
      isOpen_lt continuous_const ((hCont_aff d₀ d₁).continuous.comp htInv_cd.continuous)
    have h4 : IsOpen {w : Euc4 | 0 < ‖euc4SndCLM w‖} := isOpen_lt continuous_const euc4SndCLM.continuous.norm
    exact h1.inter (h2.inter (h3.inter h4))
  have hconv_pos : ∀ {t a b : ℝ}, 0 ≤ t → t ≤ 1 → 0 < a → 0 < b → 0 < (1 - t) * a + t * b := by
    intro t a b ht0 ht1 ha hb
    rcases eq_or_lt_of_le ht0 with rfl | ht0'
    · linarith
    · nlinarith
  have hSub : cdx25B_annulus ⊆ U_ad := fun z hz => by
    have hs1 : 1 ≤ ‖euc4FstCLM z‖ := hz.1
    have hs32 : ‖euc4FstCLM z‖ ≤ 3 / 2 := hz.2.1
    have ht0 : 0 ≤ tOf ‖euc4FstCLM z‖ := by dsimp only [tOf]; linarith
    have ht1 : tOf ‖euc4FstCLM z‖ ≤ 1 := by dsimp only [tOf]; linarith
    have hξ1 : |euc4SndCLM z 1| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4SndCLM z) (1 : Fin 2)).trans hz.2.2
    have hq_pos : 0 < qOf (tOf ‖euc4FstCLM z‖) := hconv_pos ht0 ht1 hq₀ hq₁
    have hd_pos : 0 < dOf (tOf ‖euc4FstCLM z‖) := hconv_pos ht0 ht1 hd₀ hd₁
    have hrd_pos : 0 < rOf (tOf ‖euc4FstCLM z‖) - dOf (tOf ‖euc4FstCLM z‖) := by
      have h := hconv_pos ht0 ht1 hr₀ hr₁
      dsimp only [rOf, dOf]; linarith
    have hsig_le : -dOf (tOf ‖euc4FstCLM z‖) ≤ s_sig * dOf (tOf ‖euc4FstCLM z‖) * euc4SndCLM z 1 := by
      cases σ_out <;> simp only [Bool.false_eq_true, ↓reduceIte, s_sig] <;>
        nlinarith [(abs_le.mp hξ1).1, (abs_le.mp hξ1).2, hd_pos]
    exact ⟨by linarith, by linarith, hq_pos, hd_pos, by linarith⟩
  have hF_cd : ContDiffOn ℝ ∞ F_ad U_ad := fun z hz => by
    have hu_ne : euc4FstCLM z ≠ 0 := norm_pos_iff.mp (by linarith [hz.1])
    have hs_cd : ContDiffAt ℝ ∞ (fun x : Euc4 => ‖euc4FstCLM x‖) z :=
      (euc4FstCLM.contDiff.contDiffAt).norm ℝ hu_ne
    have ht_cd : ContDiffAt ℝ ∞ (fun x : Euc4 => tOf ‖euc4FstCLM x‖) z :=
      contDiffAt_const.mul (hs_cd.sub contDiffAt_const)
    have hq_cd := (hCont_aff q₀ q₁).contDiffAt.comp z ht_cd
    have hy_cd := (hCont_aff y₀ y₁).contDiffAt.comp z ht_cd
    have hr_cd := (hCont_aff r₀ r₁).contDiffAt.comp z ht_cd
    have hd_cd := (hCont_aff d₀ d₁).contDiffAt.comp z ht_cd
    have hfst_cd : ContDiffAt ℝ ∞ (fun x : Euc4 =>
        (WithLp.toLp 2 ![qOf (tOf ‖euc4FstCLM x‖) * euc4SndCLM x 0, yOf (tOf ‖euc4FstCLM x‖)] : Euc 2)) z := by
      have hEq : (fun x : Euc4 =>
          (WithLp.toLp 2 ![qOf (tOf ‖euc4FstCLM x‖) * euc4SndCLM x 0, yOf (tOf ‖euc4FstCLM x‖)] : Euc 2)) =
          fun x => (EuclideanSpace.equiv (Fin 2) ℝ).symm
            ![qOf (tOf ‖euc4FstCLM x‖) * euc4SndCLM x 0, yOf (tOf ‖euc4FstCLM x‖)] := rfl
      rw [hEq]
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp z (contDiffAt_pi.mpr fun i => ?_)
      fin_cases i
      · exact hq_cd.mul ((EuclideanSpace.proj (0 : Fin 2)).contDiff.contDiffAt.comp z euc4SndCLM.contDiff.contDiffAt)
      · exact hy_cd
    have hrad_cd : ContDiffAt ℝ ∞ (fun x : Euc4 =>
        rOf (tOf ‖euc4FstCLM x‖) + s_sig * dOf (tOf ‖euc4FstCLM x‖) * euc4SndCLM x 1) z :=
      hr_cd.add ((contDiffAt_const.mul hd_cd).mul
        ((EuclideanSpace.proj (1 : Fin 2)).contDiff.contDiffAt.comp z euc4SndCLM.contDiff.contDiffAt))
    have hdir_cd : ContDiffAt ℝ ∞ (fun x : Euc4 => tgReflX2D isPos (‖euc4FstCLM x‖⁻¹ • euc4FstCLM x)) z :=
      (tgReflX2D isPos).contDiff.contDiffAt.comp z
        ((hs_cd.inv (by linarith [hz.1])).smul euc4FstCLM.contDiff.contDiffAt)
    exact (euc2ProdToEuc4CLM.contDiff.contDiffAt.comp z
      (hfst_cd.prodMk (hrad_cd.smul hdir_cd))).contDiffWithinAt
  have hG_cd : ContDiffOn ℝ ∞ G_ad V_ad := fun w hw => by
    have hv_ne : euc4SndCLM w ≠ 0 := norm_pos_iff.mp hw.2.2.2
    have hρ_cd : ContDiffAt ℝ ∞ (fun x : Euc4 => ‖euc4SndCLM x‖) w :=
      (euc4SndCLM.contDiff.contDiffAt).norm ℝ hv_ne
    have ht_cd : ContDiffAt ℝ ∞ tInv w := htInv_cd.contDiffAt
    have hs_cd : ContDiffAt ℝ ∞ (fun x : Euc4 => 1 + tInv x / 2) w :=
      contDiffAt_const.add (ht_cd.div_const 2)
    have hq_cd := (hCont_aff q₀ q₁).contDiffAt.comp w ht_cd
    have hr_cd := (hCont_aff r₀ r₁).contDiffAt.comp w ht_cd
    have hd_cd := (hCont_aff d₀ d₁).contDiffAt.comp w ht_cd
    have h1_cd : ContDiffAt ℝ ∞ (fun x : Euc4 =>
        (1 + tInv x / 2) • tgReflX2D isPos (‖euc4SndCLM x‖⁻¹ • euc4SndCLM x)) w :=
      hs_cd.smul ((tgReflX2D isPos).contDiff.contDiffAt.comp w
        ((hρ_cd.inv hw.2.2.2.ne').smul euc4SndCLM.contDiff.contDiffAt))
    have h2_cd : ContDiffAt ℝ ∞ (fun x : Euc4 =>
        (WithLp.toLp 2 ![x 0 / qOf (tInv x), s_sig * (‖euc4SndCLM x‖ - rOf (tInv x)) / dOf (tInv x)] : Euc 2)) w := by
      have hEq : (fun x : Euc4 =>
          (WithLp.toLp 2 ![x 0 / qOf (tInv x), s_sig * (‖euc4SndCLM x‖ - rOf (tInv x)) / dOf (tInv x)] : Euc 2)) =
          fun x => (EuclideanSpace.equiv (Fin 2) ℝ).symm
            ![x 0 / qOf (tInv x), s_sig * (‖euc4SndCLM x‖ - rOf (tInv x)) / dOf (tInv x)] := rfl
      rw [hEq]
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.contDiffAt.comp w (contDiffAt_pi.mpr fun i => ?_)
      fin_cases i
      · exact (EuclideanSpace.proj (0 : Fin 4)).contDiff.contDiffAt.div hq_cd hw.2.1.ne'
      · exact (contDiffAt_const.mul (hρ_cd.sub hr_cd)).div hd_cd hw.2.2.1.ne'
    exact (euc2ProdToEuc4CLM.contDiff.contDiffAt.comp w (h1_cd.prodMk h2_cd)).contDiffWithinAt
  have hMap_and_left : ∀ z ∈ U_ad, F_ad z ∈ V_ad ∧ G_ad (F_ad z) = z := fun z hz => by
    have hs_pos : 0 < ‖euc4FstCLM z‖ := by linarith [hz.1]
    have hR_pos : 0 < rOf (tOf ‖euc4FstCLM z‖) + s_sig * dOf (tOf ‖euc4FstCLM z‖) * euc4SndCLM z 1 := hz.2.2.2.2
    have hFw0 : (F_ad z) 0 = qOf (tOf ‖euc4FstCLM z‖) * euc4SndCLM z 0 := rfl
    have hFw1 : (F_ad z) 1 = yOf (tOf ‖euc4FstCLM z‖) := rfl
    have ht_eq : tInv (F_ad z) = tOf ‖euc4FstCLM z‖ := by
      dsimp only [tInv]; rw [hFw1]; dsimp only [yOf]
      have : (1 - tOf ‖euc4FstCLM z‖) * y₀ + tOf ‖euc4FstCLM z‖ * y₁ - y₀ =
          tOf ‖euc4FstCLM z‖ * (y₁ - y₀) := by ring
      rw [this, mul_div_cancel_right₀ _ hy_sub]
    have hFsnd : euc4SndCLM (F_ad z) =
        (rOf (tOf ‖euc4FstCLM z‖) + s_sig * dOf (tOf ‖euc4FstCLM z‖) * euc4SndCLM z 1) •
          tgReflX2D isPos (‖euc4FstCLM z‖⁻¹ • euc4FstCLM z) := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hdir_n : ‖tgReflX2D isPos (‖euc4FstCLM z‖⁻¹ • euc4FstCLM z)‖ = 1 := by
      rw [tgReflX2D_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hs_pos.ne']
    have hρ_eq : ‖euc4SndCLM (F_ad z)‖ =
        rOf (tOf ‖euc4FstCLM z‖) + s_sig * dOf (tOf ‖euc4FstCLM z‖) * euc4SndCLM z 1 := by
      rw [hFsnd, norm_smul, Real.norm_of_nonneg hR_pos.le, hdir_n, mul_one]
    have hs_back : 1 + tOf ‖euc4FstCLM z‖ / 2 = ‖euc4FstCLM z‖ := by dsimp only [tOf]; ring
    refine ⟨⟨by rw [ht_eq, hs_back]; exact hz.1, by rw [ht_eq]; exact hz.2.2.1,
      by rw [ht_eq]; exact hz.2.2.2.1, by rw [hρ_eq]; exact hR_pos⟩, ?_⟩
    dsimp only [G_ad]
    rw [ht_eq, hs_back, hρ_eq, hFsnd, hFw0]
    rw [smul_smul, inv_mul_cancel₀ hR_pos.ne', one_smul, tgReflX2D_invol,
      smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul]
    have h2 : (WithLp.toLp 2 ![qOf (tOf ‖euc4FstCLM z‖) * euc4SndCLM z 0 / qOf (tOf ‖euc4FstCLM z‖),
        s_sig * (rOf (tOf ‖euc4FstCLM z‖) + s_sig * dOf (tOf ‖euc4FstCLM z‖) * euc4SndCLM z 1 -
          rOf (tOf ‖euc4FstCLM z‖)) / dOf (tOf ‖euc4FstCLM z‖)] : Euc 2) = euc4SndCLM z := by
      ext i; fin_cases i
      · change qOf (tOf ‖euc4FstCLM z‖) * euc4SndCLM z 0 / qOf (tOf ‖euc4FstCLM z‖) = euc4SndCLM z 0
        rw [mul_div_cancel_left₀ _ hz.2.2.1.ne']
      · change s_sig * (rOf (tOf ‖euc4FstCLM z‖) + s_sig * dOf (tOf ‖euc4FstCLM z‖) * euc4SndCLM z 1 -
            rOf (tOf ‖euc4FstCLM z‖)) / dOf (tOf ‖euc4FstCLM z‖) = euc4SndCLM z 1
        have hnum : s_sig * (rOf (tOf ‖euc4FstCLM z‖) + s_sig * dOf (tOf ‖euc4FstCLM z‖) * euc4SndCLM z 1 -
            rOf (tOf ‖euc4FstCLM z‖)) = dOf (tOf ‖euc4FstCLM z‖) * euc4SndCLM z 1 := by
          calc s_sig * (rOf (tOf ‖euc4FstCLM z‖) + s_sig * dOf (tOf ‖euc4FstCLM z‖) * euc4SndCLM z 1 -
                rOf (tOf ‖euc4FstCLM z‖))
              = s_sig ^ 2 * (dOf (tOf ‖euc4FstCLM z‖) * euc4SndCLM z 1) := by ring
            _ = dOf (tOf ‖euc4FstCLM z‖) * euc4SndCLM z 1 := by rw [hsig_sq, one_mul]
        rw [hnum, mul_div_cancel_left₀ _ hz.2.2.2.1.ne']
    rw [h2]
    exact euc2ProdToEuc4_euc4ToEuc2Prod z
  have hF_bij : ∀ z ∈ U_ad, Function.Bijective (fderiv ℝ F_ad z) := fun z hz => by
    have hD1 : DifferentiableAt ℝ G_ad (F_ad z) :=
      (hG_cd.contDiffAt (hV_open.mem_nhds (hMap_and_left z hz).1)).differentiableAt (by simp)
    have hD2 : DifferentiableAt ℝ F_ad z :=
      (hF_cd.contDiffAt (hU_open.mem_nhds hz)).differentiableAt (by simp)
    have hev : (G_ad ∘ F_ad) =ᶠ[𝓝 z] id :=
      Filter.eventually_of_mem (hU_open.mem_nhds hz) fun x hx => (hMap_and_left x hx).2
    have hcomp : (fderiv ℝ G_ad (F_ad z)).comp (fderiv ℝ F_ad z) = ContinuousLinearMap.id ℝ Euc4 := by
      rw [← fderiv_comp z hD1 hD2, hev.fderiv_eq, fderiv_id]
    have hinj : Function.Injective (fderiv ℝ F_ad z) := fun a b hab => by
      have ha := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) hcomp
      have hb := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) hcomp
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
      rw [hab] at ha; exact ha.symm.trans hb
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  let A_euc : Cdx25B2RegularAnnulus Euc4 :=
    { U := U_ad
      F := F_ad
      hU := hU_open
      hSub := hSub
      hcd := hF_cd.contMDiffOn
      hbij := fun z hz => by
        change Function.Bijective (fderiv ℝ (id ∘ F_ad) z)
        simpa using hF_bij z hz
      hinj := fun z₁ hz₁ z₂ hz₂ hEq => by
        rw [← (hMap_and_left z₁ (hSub hz₁)).2, ← (hMap_and_left z₂ (hSub hz₂)).2, hEq] }
  refine ⟨A_euc, fun q => ?_, fun q => ?_, fun z hz => ?_⟩
  · have hfst : euc4FstCLM (handleToEuc4 q.1) = q.1.1.1 := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hsnd : euc4SndCLM (handleToEuc4 q.1) = q.1.2.1 := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have h1 : ‖q.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    change F_ad (handleToEuc4 q.1) = _
    dsimp only [F_ad, tOf, qOf, yOf, rOf, dOf]
    rw [hfst, hsnd, h1]; norm_num
  · have hfst : euc4FstCLM (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = (3 / 2 : ℝ) • q.1.1.1 := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hsnd : euc4SndCLM (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = q.1.2.1 := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have h32 : ‖(3 / 2 : ℝ) • q.1.1.1‖ = 3 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2), mem_sphere_zero_iff_norm.mp q.2, mul_one]
    change F_ad (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = _
    dsimp only [F_ad, tOf, qOf, yOf, rOf, dOf]
    rw [hfst, hsnd, h32, smul_smul]; norm_num
  · have hzU := hSub hz
    have hs1 : 1 ≤ ‖euc4FstCLM z‖ := hz.1
    have hs32 : ‖euc4FstCLM z‖ ≤ 3 / 2 := hz.2.1
    have ht0' : 0 ≤ tOf ‖euc4FstCLM z‖ := by dsimp only [tOf]; linarith
    have ht1' : tOf ‖euc4FstCLM z‖ ≤ 1 := by dsimp only [tOf]; linarith
    have ht0 : 0 ≤ 2 * (‖(euc4ToEuc2Prod z).1‖ - 1) := ht0'
    have ht1 : 2 * (‖(euc4ToEuc2Prod z).1‖ - 1) ≤ 1 := ht1'
    have hξ0 : |euc4SndCLM z 0| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4SndCLM z) (0 : Fin 2)).trans hz.2.2
    have hξ1 : |euc4SndCLM z 1| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (euc4SndCLM z) (1 : Fin 2)).trans hz.2.2
    have hs_pos : 0 < ‖euc4FstCLM z‖ := by linarith
    have hR_pos : 0 < rOf (tOf ‖euc4FstCLM z‖) + s_sig * dOf (tOf ‖euc4FstCLM z‖) * euc4SndCLM z 1 := hzU.2.2.2.2
    have hFsnd : euc4SndCLM (F_ad z) =
        (rOf (tOf ‖euc4FstCLM z‖) + s_sig * dOf (tOf ‖euc4FstCLM z‖) * euc4SndCLM z 1) •
          tgReflX2D isPos (‖euc4FstCLM z‖⁻¹ • euc4FstCLM z) := by
      change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).2 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    have hdir_n : ‖tgReflX2D isPos (‖euc4FstCLM z‖⁻¹ • euc4FstCLM z)‖ = 1 := by
      rw [tgReflX2D_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hs_pos.ne']
    have hρ_eq : ‖euc4SndCLM (F_ad z)‖ =
        rOf (tOf ‖euc4FstCLM z‖) + s_sig * dOf (tOf ‖euc4FstCLM z‖) * euc4SndCLM z 1 := by
      rw [hFsnd, norm_smul, Real.norm_of_nonneg hR_pos.le, hdir_n, mul_one]
    have hq_bd : qOf (tOf ‖euc4FstCLM z‖) ≤ max q₀ q₁ := by
      dsimp only [qOf]; nlinarith [le_max_left q₀ q₁, le_max_right q₀ q₁]
    have hd_pos : 0 < dOf (tOf ‖euc4FstCLM z‖) := hzU.2.2.2.1
    have hsig_ge : -dOf (tOf ‖euc4FstCLM z‖) ≤ s_sig * dOf (tOf ‖euc4FstCLM z‖) * euc4SndCLM z 1 := by
      cases σ_out <;> simp only [Bool.false_eq_true, ↓reduceIte, s_sig] <;>
        nlinarith [(abs_le.mp hξ1).1, (abs_le.mp hξ1).2, hd_pos]
    have hsig_le : s_sig * dOf (tOf ‖euc4FstCLM z‖) * euc4SndCLM z 1 ≤ dOf (tOf ‖euc4FstCLM z‖) := by
      cases σ_out <;> simp only [Bool.false_eq_true, ↓reduceIte, s_sig] <;>
        nlinarith [(abs_le.mp hξ1).1, (abs_le.mp hξ1).2, hd_pos]
    refine ⟨?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change |qOf (tOf ‖euc4FstCLM z‖) * euc4SndCLM z 0| ≤ max q₀ q₁
      rw [abs_mul, abs_of_pos hzU.2.2.1]; nlinarith [abs_nonneg (euc4SndCLM z 0), hzU.2.2.1]
    · change min y₀ y₁ ≤ (1 - 2 * (‖(euc4ToEuc2Prod z).1‖ - 1)) * y₀ +
          (2 * (‖(euc4ToEuc2Prod z).1‖ - 1)) * y₁
      nlinarith [min_le_left y₀ y₁, min_le_right y₀ y₁]
    · change (1 - 2 * (‖(euc4ToEuc2Prod z).1‖ - 1)) * y₀ +
          (2 * (‖(euc4ToEuc2Prod z).1‖ - 1)) * y₁ ≤ max y₀ y₁
      nlinarith [le_max_left y₀ y₁, le_max_right y₀ y₁]
    · change min (r₀ - d₀) (r₁ - d₁) ≤ ‖euc4SndCLM (F_ad z)‖
      rw [hρ_eq]
      have hmin : min (r₀ - d₀) (r₁ - d₁) ≤ rOf (tOf ‖euc4FstCLM z‖) - dOf (tOf ‖euc4FstCLM z‖) := by
        dsimp only [rOf, dOf]
        nlinarith [min_le_left (r₀ - d₀) (r₁ - d₁), min_le_right (r₀ - d₀) (r₁ - d₁)]
      linarith
    · change ‖euc4SndCLM (F_ad z)‖ ≤ max (r₀ + d₀) (r₁ + d₁)
      rw [hρ_eq]
      have hmax : rOf (tOf ‖euc4FstCLM z‖) + dOf (tOf ‖euc4FstCLM z‖) ≤ max (r₀ + d₀) (r₁ + d₁) := by
        dsimp only [rOf, dOf]
        nlinarith [le_max_left (r₀ + d₀) (r₁ + d₁), le_max_right (r₀ + d₀) (r₁ + d₁)]
      linarith
    · intro h1 hEq
      change (1 - 2 * (‖(euc4ToEuc2Prod z).1‖ - 1)) * y₀ +
          (2 * (‖(euc4ToEuc2Prod z).1‖ - 1)) * y₁ = y₀ at hEq
      have hmul : (2 * (‖(euc4ToEuc2Prod z).1‖ - 1)) * (y₁ - y₀) = 0 := by linarith
      rcases mul_eq_zero.mp hmul with h0 | h0
      · linarith
      · exact hy_sub h0
    · intro h32 hEq
      change (1 - 2 * (‖(euc4ToEuc2Prod z).1‖ - 1)) * y₀ +
          (2 * (‖(euc4ToEuc2Prod z).1‖ - 1)) * y₁ = y₁ at hEq
      have hmul : (1 - 2 * (‖(euc4ToEuc2Prod z).1‖ - 1)) * (y₁ - y₀) = 0 := by linarith
      rcases mul_eq_zero.mp hmul with h0 | h0
      · linarith
      · exact hy_sub h0

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- **Manifold Lift of `A_adapt` Inside `Φ_sub '' U_sub` (Unified A- & B-Partner)**:
Lifts `swFinalSeamAB_euc4_bendToWire_adapter` through `Φ_sub`, matching `SwMultiGlue_05`'s `s = 3/2`
exit rim at `s = 1` and `SwP1Wire_03B`'s precomposed `A_ext` `s = 1` rim at `s = 3/2` verbatim for
ALL 4 cases (`A+, A-, B+, B-`), while staying strictly inside
`Φ_sub '' {|w 0| < 3/16, 3/8 < |w 1| < 5/8, 1 < ‖snd w‖ < 17/16}`! -/
theorem swFinalSeamAB_lift_bendToWire_adapter_manifold
    (Φ_sub T_map : Euc4 → M) (isB isPos σ_out : Bool)
    {t_p lam c_tot scale_out R_v δ_wire q_wire : ℝ}
    (hlam0 : 0 < lam) (hctot0 : 0 < c_tot)
    (hscale0 : 0 < scale_out) (hscale_hi : scale_out ≤ 1 / 8192)
    (hqw0 : 0 < q_wire) (hqw_hi : q_wire / lam < 3 / 16)
    (hδw0 : 0 < δ_wire)
    (hRv_lo : 1 < R_v - δ_wire) (hRv_hi : R_v + δ_wire < 1 + c_tot * (1 / 16))
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_sub
      {z : Euc4 | |z 0| < 3 / 16 ∧ |z 1| < 11 / 16 ∧ ‖euc4SndCLM z‖ < 2})
    (hΦ_bij : ∀ z ∈ {z : Euc4 | |z 0| < 3 / 16 ∧ |z 1| < 11 / 16 ∧ ‖euc4SndCLM z‖ < 2},
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_sub z) ∘ Φ_sub) z))
    (hΦ_inj : Set.InjOn Φ_sub {z : Euc4 | |z 0| < 3 / 16 ∧ |z 1| < 11 / 16 ∧ ‖euc4SndCLM z‖ < 2})
    (hΦ_eval : ∀ (s₁ s₂ r_v : ℝ) (u : Euc 2), 3 / 4 ≤ r_v → ‖u‖ = 1 →
      Φ_sub (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • u)) =
        T_map (if isB then
          torusThickMap (rotAngle2D (swV3BGlue06ThetaAng s₂) torusAntiE0)
            (rotAngle2D (lam * s₁) (rotAngle2D t_p torusBaseE0))
            ((1 + c_tot * (r_v - 1)) • tgReflX2D false u)
        else
          torusThickMap (rotAngle2D (lam * s₁) (rotAngle2D t_p torusBaseE0))
            (rotAngle2D s₂ torusAntiE0)
            ((1 + c_tot * (r_v - 1)) • u))) :
    let U_sub : Set Euc4 := {z : Euc4 | |z 0| < 3 / 16 ∧ |z 1| < 11 / 16 ∧ ‖euc4SndCLM z‖ < 2}
    let s_sig : ℝ := if σ_out then 1 else -1
    let s_dir : ℝ := if isPos then 1 else -1
    let b_u := swFinalSeamAB_flankRefl isB isPos
    let θ_exit := swFinalSeamAB_thetaExit isB isPos t_p
    let φ_exit := swFinalSeamAB_phiExit isB isPos t_p
    ∃ A_adapt : Cdx25B2RegularAnnulus M,
      (∀ q : attachingRegion,
        A_adapt.F (handleToEuc4 q.1) = Φ_sub (euc2ProdToEuc4
          (WithLp.toLp 2 ![scale_out * q.1.2.1 0, swFinalSeamAB_s2Bend isPos],
           (67 / 64 + s_sig * ((1 / 512 : ℝ) * (scale_out / 9)) * q.1.2.1 1) •
             tgReflX2D isPos q.1.1.1))) ∧
      (∀ q : attachingRegion,
        A_adapt.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
          T_map (if isB then
            torusThickMap (rotAngle2D θ_exit torusBaseE0)
              (rotAngle2D (q_wire * q.1.2.1 0) (rotAngle2D φ_exit torusBaseE0))
              ((R_v + s_sig * δ_wire * q.1.2.1 1) • tgReflX2D b_u q.1.1.1)
          else
            torusThickMap (rotAngle2D (q_wire * q.1.2.1 0) (rotAngle2D θ_exit torusBaseE0))
              (rotAngle2D φ_exit torusBaseE0)
              ((R_v + s_sig * δ_wire * q.1.2.1 1) • tgReflX2D b_u q.1.1.1))) ∧
      (∀ z ∈ cdx25B_annulus, ∃ w ∈ U_sub, A_adapt.F z = Φ_sub w ∧
        3 / 8 < |w 1| ∧ |w 1| < 5 / 8 ∧
        1 < ‖euc4SndCLM w‖ ∧ ‖euc4SndCLM w‖ < 17 / 16 ∧
        0 ≤ s_dir * (w 1 - swFinalSeamAB_s2Bend isPos) ∧
        s_dir * (w 1 - swFinalSeamAB_s2Wire isPos) ≤ 0 ∧
        (1 < ‖(euc4ToEuc2Prod z).1‖ → 0 < s_dir * (w 1 - swFinalSeamAB_s2Bend isPos)) ∧
        (‖(euc4ToEuc2Prod z).1‖ < 3 / 2 → s_dir * (w 1 - swFinalSeamAB_s2Wire isPos) < 0)) := by
  intro U_sub s_sig s_dir b_u θ_exit φ_exit
  let δ₀ : ℝ := (1 / 512 : ℝ) * (scale_out / 9)
  let r₁ : ℝ := 1 + (R_v - 1) / c_tot
  let d₁ : ℝ := δ_wire / c_tot
  let q₁ : ℝ := q_wire / lam
  have hδ₀0 : 0 < δ₀ := by positivity
  have hd₁0 : 0 < d₁ := div_pos hδw0 hctot0
  have hq₁0 : 0 < q₁ := div_pos hqw0 hlam0
  have hr₀_gt1 : 1 < (67 / 64 : ℝ) - δ₀ := by dsimp only [δ₀]; linarith
  have hr₀_lt : (67 / 64 : ℝ) + δ₀ < 17 / 16 := by dsimp only [δ₀]; linarith
  have hr₁_gt1 : 1 < r₁ - d₁ := by
    dsimp only [r₁, d₁]
    rw [show 1 + (R_v - 1) / c_tot - δ_wire / c_tot = 1 + (R_v - δ_wire - 1) / c_tot by ring]
    linarith [div_pos (sub_pos.mpr hRv_lo) hctot0]
  have hr₁_lt : r₁ + d₁ < 17 / 16 := by
    dsimp only [r₁, d₁]
    rw [show 1 + (R_v - 1) / c_tot + δ_wire / c_tot = 1 + (R_v + δ_wire - 1) / c_tot by ring]
    have hlt : (R_v + δ_wire - 1) / c_tot < 1 / 16 := (div_lt_iff₀ hctot0).mpr (by linarith)
    linarith
  have hy_ne : swFinalSeamAB_s2Bend isPos ≠ swFinalSeamAB_s2Wire isPos := by
    cases isPos <;> norm_num [swFinalSeamAB_s2Bend, swFinalSeamAB_s2Wire]
  obtain ⟨A_euc, hE_in, hE_out, hE_bd⟩ := swFinalSeamAB_euc4_bendToWire_adapter isPos σ_out
    (q₀ := scale_out) (q₁ := q₁)
    (y₀ := swFinalSeamAB_s2Bend isPos) (y₁ := swFinalSeamAB_s2Wire isPos)
    (r₀ := (67 / 64 : ℝ)) (r₁ := r₁) (d₀ := δ₀) (d₁ := d₁)
    hscale0 hq₁0 hy_ne hδ₀0 hd₁0 (by linarith) (by linarith)
  have hUsub_open : IsOpen U_sub :=
    (isOpen_lt (EuclideanSpace.proj (0 : Fin 4)).continuous.abs continuous_const).inter
      ((isOpen_lt (EuclideanSpace.proj (1 : Fin 4)).continuous.abs continuous_const).inter
        (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
  have hAnn_in_Usub : ∀ z ∈ cdx25B_annulus, A_euc.F z ∈ U_sub := fun z hz => by
    obtain ⟨hw0, _, hylo, hyhi, hrlo, hrhi, _, _⟩ := hE_bd z hz
    have hq_lt : max scale_out q₁ < 3 / 16 := max_lt (by linarith) hqw_hi
    have hw1_lt : |A_euc.F z 1| < 11 / 16 := by
      cases isPos <;> simp only [swFinalSeamAB_s2Bend, swFinalSeamAB_s2Wire, Bool.false_eq_true, ↓reduceIte] at hylo hyhi
      · rw [abs_lt]; constructor <;> linarith [min_eq_right (by norm_num : -(133 / 256 : ℝ) ≤ -(33 / 64)),
          max_eq_left (by norm_num : -(133 / 256 : ℝ) ≤ -(33 / 64))]
      · rw [abs_lt]; constructor <;> linarith [min_eq_left (by norm_num : (33 / 64 : ℝ) ≤ 133 / 256),
          max_eq_right (by norm_num : (33 / 64 : ℝ) ≤ 133 / 256)]
    have hrmax : max ((67 / 64 : ℝ) + δ₀) (r₁ + d₁) < 17 / 16 := max_lt hr₀_lt hr₁_lt
    exact ⟨hw0.trans_lt hq_lt, hw1_lt, hrhi.trans_lt (hrmax.trans (by norm_num : (17 / 16 : ℝ) < 2))⟩
  obtain ⟨hU_lift, hcd_lift, hbij_lift⟩ :=
    cdx25B2_precomp_regular A_euc.hU hUsub_open hΦ_cd hΦ_bij
      (contMDiffOn_iff_contDiffOn.mp A_euc.hcd) (fun z hz => by
        simpa using A_euc.hbij z hz)
  let A_adapt : Cdx25B2RegularAnnulus M :=
    { U := A_euc.U ∩ A_euc.F ⁻¹' U_sub
      F := Φ_sub ∘ A_euc.F
      hU := hU_lift
      hSub := fun z hz => ⟨A_euc.hSub hz, hAnn_in_Usub z hz⟩
      hcd := hcd_lift
      hbij := hbij_lift
      hinj := fun z₁ hz₁ z₂ hz₂ hEq =>
        A_euc.hinj hz₁ hz₂ (hΦ_inj (hAnn_in_Usub z₁ hz₁) (hAnn_in_Usub z₂ hz₂) hEq) }
  refine ⟨A_adapt, fun q => ?_, fun q => ?_, fun z hz => ?_⟩
  · change Φ_sub (A_euc.F (handleToEuc4 q.1)) = _; rw [hE_in q]
  · change Φ_sub (A_euc.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1))) = _
    rw [hE_out q]
    have hξ1 : |q.1.2.1 1| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 (1 : Fin 2)).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hr_ge : 3 / 4 ≤ r₁ + s_sig * d₁ * q.1.2.1 1 := by
      have hd1_le : |s_sig * d₁ * q.1.2.1 1| ≤ d₁ := by
        rw [abs_mul, abs_mul, show |s_sig| = 1 by cases σ_out <;> simp [s_sig], one_mul,
          abs_of_pos hd₁0]
        nlinarith [hξ1]
      linarith [(abs_le.mp hd1_le).1, hr₁_gt1]
    have hu_n : ‖tgReflX2D isPos q.1.1.1‖ = 1 := by
      rw [tgReflX2D_norm, mem_sphere_zero_iff_norm.mp q.2]
    change Φ_sub (euc2ProdToEuc4
      (WithLp.toLp 2 ![q₁ * q.1.2.1 0, swFinalSeamAB_s2Wire isPos],
       (r₁ + s_sig * d₁ * q.1.2.1 1) • tgReflX2D isPos q.1.1.1)) = _
    rw [hΦ_eval (q₁ * q.1.2.1 0) (swFinalSeamAB_s2Wire isPos) (r₁ + s_sig * d₁ * q.1.2.1 1)
        (tgReflX2D isPos q.1.1.1) hr_ge hu_n]
    have hlam_q : lam * (q₁ * q.1.2.1 0) = q_wire * q.1.2.1 0 := by
      dsimp only [q₁]; rw [← mul_assoc, mul_div_cancel₀ _ hlam0.ne']
    have hrad_c : 1 + c_tot * (r₁ + s_sig * d₁ * q.1.2.1 1 - 1) = R_v + s_sig * δ_wire * q.1.2.1 1 := by
      dsimp only [r₁, d₁]
      have h1 : c_tot * ((R_v - 1) / c_tot) = R_v - 1 := mul_div_cancel₀ _ hctot0.ne'
      have h2 : c_tot * (δ_wire / c_tot) = δ_wire := mul_div_cancel₀ _ hctot0.ne'
      calc 1 + c_tot * (1 + (R_v - 1) / c_tot + s_sig * (δ_wire / c_tot) * q.1.2.1 1 - 1)
          = 1 + c_tot * ((R_v - 1) / c_tot) + s_sig * (c_tot * (δ_wire / c_tot)) * q.1.2.1 1 := by ring
        _ = R_v + s_sig * δ_wire * q.1.2.1 1 := by rw [h1, h2]; ring
    have hreflB : tgReflX2D false (tgReflX2D isPos q.1.1.1) = tgReflX2D (swFinalSeamAB_flankRefl true isPos) q.1.1.1 := by
      cases isPos <;> (ext i; fin_cases i <;> simp [tgReflX2D, swFinalSeamAB_flankRefl])
    have hreflA : tgReflX2D isPos q.1.1.1 = tgReflX2D (swFinalSeamAB_flankRefl false isPos) q.1.1.1 := by
      cases isPos <;> rfl
    cases isB <;> cases isPos
    · simp only [Bool.false_eq_true, ↓reduceIte, θ_exit, φ_exit, b_u,
        swFinalSeamAB_thetaExit, swFinalSeamAB_phiExit, swFinalSeamAB_s2Wire]
      rw [hlam_q, hrad_c, hreflA, swFinalSeamAB_rotAnti_eq_rotBase_add_pi]
      congr 2; ring_nf
    · simp only [Bool.false_eq_true, ↓reduceIte, θ_exit, φ_exit, b_u,
        swFinalSeamAB_thetaExit, swFinalSeamAB_phiExit, swFinalSeamAB_s2Wire]
      rw [hlam_q, hrad_c, hreflA, swFinalSeamAB_rotAnti_eq_rotBase_sub_pi]
    · simp only [Bool.false_eq_true, ↓reduceIte, θ_exit, φ_exit, b_u,
        swFinalSeamAB_thetaExit, swFinalSeamAB_phiExit, swFinalSeamAB_s2Wire]
      rw [hlam_q, hrad_c, hreflB, swFinalSeamAB_rotAnti_eq_rotBase_add_pi]
    · simp only [↓reduceIte, θ_exit, φ_exit, b_u,
        swFinalSeamAB_thetaExit, swFinalSeamAB_phiExit, swFinalSeamAB_s2Wire]
      rw [hlam_q, hrad_c, hreflB, swFinalSeamAB_rotAnti_eq_rotBase_sub_pi]
  · obtain ⟨_, hw1_eq, hylo, hyhi, hrlo, hrhi, hne0, hne1⟩ := hE_bd z hz
    have hgt1 : 1 < min ((67 / 64 : ℝ) - δ₀) (r₁ - d₁) := lt_min hr₀_gt1 hr₁_gt1
    have hlt17 : max ((67 / 64 : ℝ) + δ₀) (r₁ + d₁) < 17 / 16 := max_lt hr₀_lt hr₁_lt
    refine ⟨A_euc.F z, hAnn_in_Usub z hz, rfl, ?_, ?_, hgt1.trans_le hrlo, hrhi.trans_lt hlt17, ?_, ?_, ?_, ?_⟩
    · cases isPos <;> simp only [swFinalSeamAB_s2Bend, swFinalSeamAB_s2Wire, Bool.false_eq_true, ↓reduceIte] at hylo hyhi
      · rw [abs_of_neg (by linarith [max_eq_left (by norm_num : -(133 / 256 : ℝ) ≤ -(33 / 64))])]
        linarith [max_eq_left (by norm_num : -(133 / 256 : ℝ) ≤ -(33 / 64))]
      · rw [abs_of_pos (by linarith [min_eq_left (by norm_num : (33 / 64 : ℝ) ≤ 133 / 256)])]
        linarith [min_eq_left (by norm_num : (33 / 64 : ℝ) ≤ 133 / 256)]
    · cases isPos <;> simp only [swFinalSeamAB_s2Bend, swFinalSeamAB_s2Wire, Bool.false_eq_true, ↓reduceIte] at hylo hyhi
      · rw [abs_of_neg (by linarith [max_eq_left (by norm_num : -(133 / 256 : ℝ) ≤ -(33 / 64))])]
        linarith [min_eq_right (by norm_num : -(133 / 256 : ℝ) ≤ -(33 / 64))]
      · rw [abs_of_pos (by linarith [min_eq_left (by norm_num : (33 / 64 : ℝ) ≤ 133 / 256)])]
        linarith [max_eq_right (by norm_num : (33 / 64 : ℝ) ≤ 133 / 256)]
    · cases isPos <;> simp only [s_dir, swFinalSeamAB_s2Bend, swFinalSeamAB_s2Wire, Bool.false_eq_true, ↓reduceIte] at hylo hyhi ⊢
      · linarith [max_eq_left (by norm_num : -(133 / 256 : ℝ) ≤ -(33 / 64))]
      · linarith [min_eq_left (by norm_num : (33 / 64 : ℝ) ≤ 133 / 256)]
    · cases isPos <;> simp only [s_dir, swFinalSeamAB_s2Bend, swFinalSeamAB_s2Wire, Bool.false_eq_true, ↓reduceIte] at hylo hyhi ⊢
      · linarith [min_eq_right (by norm_num : -(133 / 256 : ℝ) ≤ -(33 / 64))]
      · linarith [max_eq_right (by norm_num : (33 / 64 : ℝ) ≤ 133 / 256)]
    · intro h1
      have hne := hne0 h1
      cases isPos <;> simp only [s_dir, swFinalSeamAB_s2Bend, swFinalSeamAB_s2Wire, Bool.false_eq_true, ↓reduceIte] at hylo hyhi hne ⊢
      · have hle : A_euc.F z 1 ≤ -(33 / 64 : ℝ) := hyhi.trans_eq (max_eq_left (by norm_num))
        linarith [lt_of_le_of_ne hle hne]
      · have hge : (33 / 64 : ℝ) ≤ A_euc.F z 1 := (min_eq_left (by norm_num)).symm.trans_le hylo
        linarith [lt_of_le_of_ne hge hne.symm]
    · intro h32
      have hne := hne1 h32
      cases isPos <;> simp only [s_dir, swFinalSeamAB_s2Bend, swFinalSeamAB_s2Wire, Bool.false_eq_true, ↓reduceIte] at hylo hyhi hne ⊢
      · have hge : -(133 / 256 : ℝ) ≤ A_euc.F z 1 := (min_eq_right (by norm_num)).symm.trans_le hylo
        linarith [lt_of_le_of_ne hge hne.symm]
      · have hle : A_euc.F z 1 ≤ 133 / 256 := hyhi.trans_eq (max_eq_right (by norm_num))
        linarith [lt_of_le_of_ne hle hne]

end SeamAdapter

/-! ## Section 4: Ledger Fields `#17` (`hRim_in`) & `#21` (`hIn_disj_ownBase`) Master Closers -/

section Fields17And21

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-- **Own-Base Radial-Separation Lemma (`swFinalSeamAB_ownBaseClear_of_dockStrip`)**:
Proves `Disjoint (A_seg.F '' S_dom) (swFinalBasePunc C u δ x)` directly from `SwFinal_GroupA0`'s
`17/16 ≤ ‖euc4SndCLM w‖` kept-base bound inside `Φ_sub '' U_sub` and `‖euc4SndCLM w‖ < 17/16` on `A_seg`! -/
theorem swFinalSeamAB_ownBaseClear_of_dockStrip
    {oc : Sub24OutwardCaps Qv hLift} {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G}
    (C : ∀ x : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅},
      SmoothCap4D (extra05E_sub25_parBdry x.1))
    {g : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅} → ℕ}
    (u : ∀ x, Fin (g x) → Euc 2) (δ : ∀ x, Fin (g x) → ℝ)
    (x : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅})
    (Φ_sub : Euc4 → M) {U_sub : Set Euc4}
    (hBase_ge : ∀ w ∈ U_sub, Φ_sub w ∈ swFinalBasePunc C u δ x → (17 / 16 : ℝ) ≤ ‖euc4SndCLM w‖)
    {A_seg : Cdx25B2RegularAnnulus M} {S_dom : Set Euc4}
    (hSeg_lt : ∀ z ∈ S_dom, ∃ w ∈ U_sub, A_seg.F z = Φ_sub w ∧ ‖euc4SndCLM w‖ < 17 / 16) :
    Disjoint (A_seg.F '' S_dom) (swFinalBasePunc C u δ x) := by
  rw [Set.disjoint_left]
  rintro y ⟨z, hz, rfl⟩ hB
  obtain ⟨w, hwU, hEq, hlt⟩ := hSeg_lt z hz
  rw [hEq] at hB
  have hge := hBase_ge w hwU hB
  linarith

/-- **3-Stage Seam-AB Splice Closing Verbatim Ledger Fields `#17` (`hRim_in`) & `#21` (`hIn_disj_ownBase`)**:
Joins `A_bend → A_adapt` inside an automatic `BasePunc`-free open room (using `swFinalSeamAB_ownBaseClear_of_dockStrip`
for both `A_bend '' {1 < ‖fst z‖}` and `A_adapt '' cdx25B_annulus`!) and then splices onto `A_ext`
via `SwFinal_GroupB.swFinalGroupB_join_annulus_family`, preserving verbatim pole rims (`#26` ready for
`SwFinal_SeamBC`), compatible with `SwFinal_GroupE2`'s `P_keep` normal-thinning upgrade, and discharging:
- Verbatim **`#17` (`hRim_in`)**,
- Verbatim **`#21` (`hIn_disj_ownBase`)**,
- Pole-rim equality `A_in i (3/2) = A_ext i (3/2)`,
- Full room containment `A_in i ⊆ W_in i` and open-annulus split (for Group D `#36`)! -/
theorem swFinalSeamAB_exact_hRim_in_and_ownBaseClear
    {oc : Sub24OutwardCaps Qv hLift} {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G}
    (C : ∀ x : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅},
      SmoothCap4D (extra05E_sub25_parBdry x.1))
    {g : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅} → ℕ}
    (u : ∀ x, Fin (g x) → Euc 2) (δ : ∀ x, Fin (g x) → ℝ)
    (slot : ∀ x, Fin (g x) → Bool × S2BPuncIdx Sel)
    (hSlot_inj : Function.Injective (fun p : (x : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅}) × Fin (g x) =>
      slot p.1 p.2))
    {Z_glob : Set M} (hZglob_cl : IsClosed Z_glob)
    (Obs_x : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅} → Set M)
    (hObsx_cl : ∀ x, IsClosed (Obs_x x))
    (N_br : {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅} → Set M)
    (hN_open : ∀ x, IsOpen (N_br x))
    (W_in W_ba W_seam : Bool × S2BPuncIdx Sel → Set M)
    (hWin_open : ∀ i, IsOpen (W_in i)) (hWba_open : ∀ i, IsOpen (W_ba i))
    (hWseam_open : ∀ i, IsOpen (W_seam i))
    (A_bend A_adapt A_ext : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M)
    (hRim_bend : ∀ x (j : Fin (g x)) (q : attachingRegion),
      (A_bend (slot x j)).F (handleToEuc4 q.1) =
        (C x).disc.extMap (euc2ProdToEuc4 (u x j + δ x j • q.1.1.1, q.1.2.1)))
    (hSeam_ba : ∀ (i : Bool × S2BPuncIdx Sel) (q : attachingRegion),
      (A_bend i).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = (A_adapt i).F (handleToEuc4 q.1))
    (hSeam_ae : ∀ (i : Bool × S2BPuncIdx Sel) (q : attachingRegion),
      (A_adapt i).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = (A_ext i).F (handleToEuc4 q.1))
    (hBend_open_ownAdapt : ∀ i, Disjoint ((A_bend i).F '' cdx25B_openAnnulus) ((A_adapt i).F '' cdx25B_annulus))
    (hAdapt_open_ownExt : ∀ i, Disjoint ((A_adapt i).F '' cdx25B_openAnnulus) ((A_ext i).F '' cdx25B_annulus))
    (hBend_ownExt : ∀ i, Disjoint ((A_bend i).F '' cdx25B_annulus) ((A_ext i).F '' cdx25B_annulus))
    (hWin_pw : Pairwise (Disjoint on W_in)) (hWin_lf : LocallyFinite W_in)
    (hBend_W : ∀ i, (A_bend i).F '' cdx25B_annulus ⊆ W_in i)
    (hAdapt_W : ∀ i, (A_adapt i).F '' cdx25B_annulus ⊆ W_in i)
    (hExt_W : ∀ i, (A_ext i).F '' cdx25B_annulus ⊆ W_in i)
    (hBase_lf : LocallyFinite (swFinalBasePunc C u δ))
    (hBend_ownBase : ∀ x (j : Fin (g x)),
      Disjoint ((A_bend (slot x j)).F '' {z ∈ cdx25B_annulus | 1 < ‖(euc4ToEuc2Prod z).1‖})
        (swFinalBasePunc C u δ x))
    (hAdapt_allBase : ∀ i x, Disjoint ((A_adapt i).F '' cdx25B_annulus) (swFinalBasePunc C u δ x))
    (hExt_allBase : ∀ i x, Disjoint ((A_ext i).F '' cdx25B_annulus) (swFinalBasePunc C u δ x))
    (hAdapt_Z : ∀ i, Disjoint ((A_adapt i).F '' cdx25B_annulus) Z_glob)
    (hExt_Z : ∀ i, Disjoint ((A_ext i).F '' cdx25B_annulus) Z_glob)
    (hAdapt_obs : ∀ x j, Disjoint ((A_adapt (slot x j)).F '' cdx25B_annulus) (Obs_x x))
    (hExt_obs : ∀ x j, Disjoint ((A_ext (slot x j)).F '' cdx25B_annulus) (Obs_x x))
    (hAdapt_N : ∀ x j, (A_adapt (slot x j)).F '' cdx25B_annulus ⊆ N_br x)
    (hExt_N : ∀ x j, (A_ext (slot x j)).F '' cdx25B_annulus ⊆ N_br x)
    (hRim_ba_Wba : ∀ i (q : attachingRegion), (A_adapt i).F (handleToEuc4 q.1) ∈ W_ba i)
    (hRim_ae_Wseam : ∀ i (q : attachingRegion), (A_ext i).F (handleToEuc4 q.1) ∈ W_seam i) :
    ∃ A_in : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M,
      -- Verbatim Ledger Field `#17` (`hRim_in`)
      (∀ x (j : Fin (g x)) (q : attachingRegion),
        (A_in (slot x j)).F (handleToEuc4 q.1) =
          (C x).disc.extMap (euc2ProdToEuc4 (u x j + δ x j • q.1.1.1, q.1.2.1))) ∧
      -- Verbatim Pole Rim (`#26` input for `SwFinal_SeamBC`)
      (∀ (i : Bool × S2BPuncIdx Sel) (q : attachingRegion),
        (A_in i).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
          (A_ext i).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1))) ∧
      -- Verbatim Ledger Field `#21` (`hIn_disj_ownBase`)
      (∀ x (j : Fin (g x)),
        Disjoint ((A_in (slot x j)).F '' {z ∈ cdx25B_annulus | 1 < ‖(euc4ToEuc2Prod z).1‖})
          (swFinalBasePunc C u δ x)) ∧
      -- Pairwise, LF, room & open-annulus bounds
      Pairwise (Disjoint on fun i => (A_in i).F '' cdx25B_annulus) ∧
      LocallyFinite (fun i => (A_in i).F '' cdx25B_annulus) ∧
      (∀ i, (A_in i).F '' cdx25B_annulus ⊆ W_in i) ∧
      (∀ i, (A_in i).F '' cdx25B_annulus ⊆
        (A_bend i).F '' cdx25B_annulus ∪ (A_adapt i).F '' cdx25B_annulus ∪
          (A_ext i).F '' cdx25B_annulus ∪ (W_in i ∩ (Z_glob ∪ ⋃ x, swFinalBasePunc C u δ x)ᶜ)) ∧
      (∀ x j, (A_bend (slot x j)).F '' cdx25B_annulus ⊆ N_br x →
        (A_in (slot x j)).F '' cdx25B_annulus ⊆ N_br x) ∧
      (∀ x j, Disjoint ((A_bend (slot x j)).F '' cdx25B_annulus) (Obs_x x) →
        Disjoint ((A_in (slot x j)).F '' cdx25B_annulus) (Obs_x x)) ∧
      (∀ i, (A_in i).F '' cdx25B_openAnnulus ⊆
        (A_bend i).F '' cdx25B_annulus ∪ (A_adapt i).F '' cdx25B_annulus ∪
          (W_in i ∩ (W_ba i ∪ W_seam i)) ∪ (A_ext i).F '' cdx25B_openAnnulus) := by
  classical
  let Ipos := {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P x ≠ ∅}
  let J := Bool × S2BPuncIdx Sel
  let P_idx := (x : Ipos) × Fin (g x)
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let _ : CompactSpace StandardHandle := instCompactSpaceProd
  let BaseAll : Set M := ⋃ x, swFinalBasePunc C u δ x
  have hBase_cl : ∀ x, IsClosed (swFinalBasePunc C u δ x) := fun x => by
    have hS : IsClosed {p : StandardHandle | ∀ j : Fin (g x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖} := by
      rw [show {p : StandardHandle | ∀ j : Fin (g x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖} =
          ⋂ j : Fin (g x), {p : StandardHandle | δ x j ≤ ‖(p.1 : Euc 2) - u x j‖} by ext p; simp]
      exact isClosed_iInter fun j => isClosed_le continuous_const
        (((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm)
    exact (hS.isCompact.image (C x).disc.framing.continuous).isClosed
  have hBaseAll_cl : IsClosed BaseAll := hBase_lf.isClosed_iUnion hBase_cl
  let Z_big : Set M := Z_glob ∪ BaseAll
  have hZbig_cl : IsClosed Z_big := hZglob_cl.union hBaseAll_cl
  let V₁ (i : J) : Set M :=
    if h : ∃ p : P_idx, slot p.1 p.2 = i then
      W_in i ∩ W_ba i ∩ Z_bigᶜ ∩ ((A_ext i).F '' cdx25B_annulus)ᶜ ∩ N_br h.choose.1 ∩ (Obs_x h.choose.1)ᶜ
    else
      W_in i ∩ W_ba i ∩ Z_bigᶜ ∩ ((A_ext i).F '' cdx25B_annulus)ᶜ
  let V₂ (i : J) : Set M :=
    if h : ∃ p : P_idx, slot p.1 p.2 = i then
      W_in i ∩ W_seam i ∩ Z_bigᶜ ∩ N_br h.choose.1 ∩ (Obs_x h.choose.1)ᶜ
    else
      W_in i ∩ W_seam i ∩ Z_bigᶜ
  have hV₁_open (i : J) : IsOpen (V₁ i) := by
    have hEc : IsClosed ((A_ext i).F '' cdx25B_annulus) := (cdx25B_regular_annulus_compact (A_ext i)).isClosed
    dsimp only [V₁]; split_ifs with h
    · exact (((((hWin_open i).inter (hWba_open i)).inter hZbig_cl.isOpen_compl).inter
        hEc.isOpen_compl).inter (hN_open h.choose.1)).inter (hObsx_cl h.choose.1).isOpen_compl
    · exact (((hWin_open i).inter (hWba_open i)).inter hZbig_cl.isOpen_compl).inter hEc.isOpen_compl
  have hV₂_open (i : J) : IsOpen (V₂ i) := by
    dsimp only [V₂]; split_ifs with h
    · exact ((((hWin_open i).inter (hWseam_open i)).inter hZbig_cl.isOpen_compl).inter
        (hN_open h.choose.1)).inter (hObsx_cl h.choose.1).isOpen_compl
    · exact ((hWin_open i).inter (hWseam_open i)).inter hZbig_cl.isOpen_compl
  have hV₁_sub (i : J) : V₁ i ⊆ W_in i ∩ W_ba i ∩ Z_bigᶜ ∩ ((A_ext i).F '' cdx25B_annulus)ᶜ := by
    dsimp only [V₁]
    split_ifs
    · exact fun _ h => h.1.1
    · exact Subset.rfl
  have hV₂_sub (i : J) : V₂ i ⊆ W_in i ∩ W_seam i ∩ Z_bigᶜ := by
    dsimp only [V₂]
    split_ifs
    · exact fun _ h => h.1.1
    · exact Subset.rfl
  have hV₁_slot (x : Ipos) (j : Fin (g x)) :
      V₁ (slot x j) = W_in (slot x j) ∩ W_ba (slot x j) ∩ Z_bigᶜ ∩
        ((A_ext (slot x j)).F '' cdx25B_annulus)ᶜ ∩ N_br x ∩ (Obs_x x)ᶜ := by
    dsimp only [V₁]
    have hex : ∃ p : P_idx, slot p.1 p.2 = slot x j := ⟨⟨x, j⟩, rfl⟩
    have hch : hex.choose = ⟨x, j⟩ := hSlot_inj hex.choose_spec
    simp only [hex, ↓reduceDIte, hch]
  have hV₂_slot (x : Ipos) (j : Fin (g x)) :
      V₂ (slot x j) = W_in (slot x j) ∩ W_seam (slot x j) ∩ Z_bigᶜ ∩ N_br x ∩ (Obs_x x)ᶜ := by
    dsimp only [V₂]
    have hex : ∃ p : P_idx, slot p.1 p.2 = slot x j := ⟨⟨x, j⟩, rfl⟩
    have hch : hex.choose = ⟨x, j⟩ := hSlot_inj hex.choose_spec
    simp only [hex, ↓reduceDIte, hch]
  have hRim₁ (i : J) (q : attachingRegion) : (A_adapt i).F (handleToEuc4 q.1) ∈ V₁ i := by
    have hq1 : handleToEuc4 q.1 ∈ cdx25B_annulus := by
      simpa [handleToEuc4, one_smul] using cdx25B2_param_mem le_rfl (by norm_num) q
    have hq32 : euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1) ∈ cdx25B_annulus :=
      cdx25B2_param_mem (by norm_num) le_rfl q
    have hmA : (A_adapt i).F (handleToEuc4 q.1) ∈ (A_adapt i).F '' cdx25B_annulus := ⟨_, hq1, rfl⟩
    have hmB : (A_adapt i).F (handleToEuc4 q.1) ∈ (A_bend i).F '' cdx25B_annulus :=
      ⟨_, hq32, hSeam_ba i q⟩
    have hnotZ : (A_adapt i).F (handleToEuc4 q.1) ∉ Z_big := by
      rintro (hZ | hB)
      · exact Set.disjoint_left.mp (hAdapt_Z i) hmA hZ
      · rcases Set.mem_iUnion.mp hB with ⟨x, hx⟩
        exact Set.disjoint_left.mp (hAdapt_allBase i x) hmA hx
    have hnotE : (A_adapt i).F (handleToEuc4 q.1) ∉ (A_ext i).F '' cdx25B_annulus :=
      Set.disjoint_left.mp (hBend_ownExt i) hmB
    have h4 : (A_adapt i).F (handleToEuc4 q.1) ∈ W_in i ∩ W_ba i ∩ Z_bigᶜ ∩ ((A_ext i).F '' cdx25B_annulus)ᶜ :=
      ⟨⟨⟨hAdapt_W i hmA, hRim_ba_Wba i q⟩, hnotZ⟩, hnotE⟩
    dsimp only [V₁]; split_ifs with h
    · have hs := h.choose_spec
      have hN := hAdapt_N h.choose.1 h.choose.2
      have hO := hAdapt_obs h.choose.1 h.choose.2
      rw [hs] at hN hO
      exact ⟨⟨h4, hN hmA⟩, Set.disjoint_left.mp hO hmA⟩
    · exact h4
  have hRim₂ (i : J) (q : attachingRegion) : (A_ext i).F (handleToEuc4 q.1) ∈ V₂ i := by
    have hq1 : handleToEuc4 q.1 ∈ cdx25B_annulus := by
      simpa [handleToEuc4, one_smul] using cdx25B2_param_mem le_rfl (by norm_num) q
    have hmE : (A_ext i).F (handleToEuc4 q.1) ∈ (A_ext i).F '' cdx25B_annulus := ⟨_, hq1, rfl⟩
    have hnotZ : (A_ext i).F (handleToEuc4 q.1) ∉ Z_big := by
      rintro (hZ | hB)
      · exact Set.disjoint_left.mp (hExt_Z i) hmE hZ
      · rcases Set.mem_iUnion.mp hB with ⟨x, hx⟩
        exact Set.disjoint_left.mp (hExt_allBase i x) hmE hx
    have h3 : (A_ext i).F (handleToEuc4 q.1) ∈ W_in i ∩ W_seam i ∩ Z_bigᶜ :=
      ⟨⟨hExt_W i hmE, hRim_ae_Wseam i q⟩, hnotZ⟩
    dsimp only [V₂]; split_ifs with h
    · have hs := h.choose_spec
      have hN := hExt_N h.choose.1 h.choose.2
      have hO := hExt_obs h.choose.1 h.choose.2
      rw [hs] at hN hO
      exact ⟨⟨h3, hN hmE⟩, Set.disjoint_left.mp hO hmE⟩
    · exact h3
  choose A_ba hba_in hba_out hba_sub hba_open hba_strict using fun i : J =>
    sub24_08D_join_two_regular_annuli (A_bend i) (A_adapt i) (hV₁_open i) (hSeam_ba i)
      (hBend_open_ownAdapt i) (hRim₁ i)
  have hba_open_disj_ext (i : J) : Disjoint ((A_ba i).F '' cdx25B_openAnnulus) ((A_ext i).F '' cdx25B_annulus) :=
    Disjoint.mono_left (hba_open i)
      (Disjoint.union_left (Disjoint.union_left (hBend_ownExt i)
        (disjoint_compl_left.mono_left ((hV₁_sub i).trans inter_subset_right)))
        (hAdapt_open_ownExt i))
  choose A_in hin_in hin_out hin_sub hin_open hin_strict using fun i : J =>
    sub24_08D_join_two_regular_annuli (A_ba i) (A_ext i) (hV₂_open i)
      (fun q => (hba_out i q).trans (hSeam_ae i q)) (hba_open_disj_ext i) (hRim₂ i)
  have hIn_W (i : J) : (A_in i).F '' cdx25B_annulus ⊆ W_in i :=
    (hin_sub i).trans (Set.union_subset
      (Set.union_subset ((hba_sub i).trans (Set.union_subset
        (Set.union_subset (hBend_W i) ((hV₁_sub i).trans (inter_subset_left.trans (inter_subset_left.trans inter_subset_left))))
        (hAdapt_W i)))
        ((hV₂_sub i).trans (inter_subset_left.trans inter_subset_left)))
      (hExt_W i))
  refine ⟨A_in, fun x j q => (hin_in (slot x j) q).trans ((hba_in (slot x j) q).trans (hRim_bend x j q)),
    hin_out, fun x j => ?_, fun i j hij => (hWin_pw hij).mono (hIn_W i) (hIn_W j),
    hWin_lf.subset hIn_W, hIn_W, fun i => ?_, fun x j hBN => ?_, fun x j hBO => ?_, fun i => ?_⟩
  · refine Disjoint.mono_left (hin_strict (slot x j)) (Disjoint.union_left (Disjoint.union_left ?_ ?_) (hExt_allBase (slot x j) x))
    · exact Disjoint.mono_left (hba_strict (slot x j)) (Disjoint.union_left (Disjoint.union_left (hBend_ownBase x j)
        (Set.disjoint_left.mpr fun _ hV hB => (hV₁_sub (slot x j) hV).1.2 (Or.inr (Set.mem_iUnion.mpr ⟨x, hB⟩))))
        (hAdapt_allBase (slot x j) x))
    · exact Set.disjoint_left.mpr fun _ hV hB => (hV₂_sub (slot x j) hV).2 (Or.inr (Set.mem_iUnion.mpr ⟨x, hB⟩))
  · intro y hy
    rcases hin_sub i hy with (hBA | hV2) | hE
    · rcases hba_sub i hBA with (hB | hV1) | hA
      · exact Or.inl (Or.inl (Or.inl hB))
      · have h1 := hV₁_sub i hV1
        exact Or.inr ⟨h1.1.1.1, h1.1.2⟩
      · exact Or.inl (Or.inl (Or.inr hA))
    · have h2 := hV₂_sub i hV2
      exact Or.inr ⟨h2.1.1, h2.2⟩
    · exact Or.inl (Or.inr hE)
  · exact (hin_sub (slot x j)).trans (Set.union_subset (Set.union_subset
      ((hba_sub (slot x j)).trans (Set.union_subset (Set.union_subset hBN
        fun _ hV => by rw [hV₁_slot x j] at hV; exact hV.1.2) (hAdapt_N x j)))
      (fun _ hV => by rw [hV₂_slot x j] at hV; exact hV.1.2)) (hExt_N x j))
  · exact Disjoint.mono_left (hin_sub (slot x j)) (Disjoint.union_left (Disjoint.union_left
      (Disjoint.mono_left (hba_sub (slot x j)) (Disjoint.union_left (Disjoint.union_left hBO
        (Set.disjoint_left.mpr fun _ hV hO => by rw [hV₁_slot x j] at hV; exact hV.2 hO)) (hAdapt_obs x j)))
      (Set.disjoint_left.mpr fun _ hV hO => by rw [hV₂_slot x j] at hV; exact hV.2 hO)) (hExt_obs x j))
  · intro y hy
    rcases hin_open i hy with (hBA | hV2) | hEo
    · rcases hba_sub i hBA with (hB | hV1) | hA
      · exact Or.inl (Or.inl (Or.inl hB))
      · have h1 := hV₁_sub i hV1
        exact Or.inl (Or.inr ⟨h1.1.1.1, Or.inl h1.1.1.2⟩)
      · exact Or.inl (Or.inl (Or.inr hA))
    · have h2 := hV₂_sub i hV2
      exact Or.inl (Or.inr ⟨h2.1.1, Or.inr h2.1.2⟩)
    · exact Or.inr hEo

end Fields17And21

#print axioms Poincare4DModern.Core.swFinalSeamAB_exitAngles_W2_and_antiEq
#print axioms Poincare4DModern.Core.swFinalSeamAB_precomp_wire_scaleAndFlank
#print axioms Poincare4DModern.Core.swFinalSeamAB_euc4_bendToWire_adapter
#print axioms Poincare4DModern.Core.swFinalSeamAB_lift_bendToWire_adapter_manifold
#print axioms Poincare4DModern.Core.swFinalSeamAB_ownBaseClear_of_dockStrip
#print axioms Poincare4DModern.Core.swFinalSeamAB_exact_hRim_in_and_ownBaseClear

end Poincare4DModern.Core
