import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildBWire_04A1B_TopUnpinchAndJoin4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_48_TorusCorridorReserve4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_50A2_Torus3DCornerTubes4D

/-!
# Slot 3 Middle Connector Co-Closer (`SwMidJ2`) — Module 02: Complete Wide-Twisted Torus Connector
(`BKKPR15_16Stage4_SwarmP1AF3_SwMidJ2_02_WideTorusConnector4D`)

Built strictly on already-compiled `.olean`s (`ChildBWire_04A1B`, `Cdx25B2_48`, `Cdx25B2_50A1`,
`Cdx25B2_50A2`):
1. `swMidJ2_torusOpenBox` & `swMidJ2_merTube_coords`: open smoothing boxes on `(0, π) × (-1/2, 1/2) × (0, 2)`.
2. `swMidJ2_seamFrameCLM`: isometric seam frame `w ↦ ![childBWireSgnVal sgn * w 1, w 0]`.
3. `swMidJ2_farStaircase_4D`: joins `S1..S5` from `(α_exit + sgnVal * δ_w * w 1, δ_w * w 0, r_end • u)`
   through `Box4 ∪ L_far` to `(α₅, δ_w * w 0, (1 + 3μ/16 + sgn_u * δ_w * w 1) • u)`.
4. `swMidJ2_torus_connector4D`: joins `S1..S5`, `S6..S8`, and compiled
   `ChildBWire_04A1B.childBWire_torus_topAdapter4D` into ONE `Cdx25B2RegularAnnulus Euc4`.
5. `swMidJ2_wide_torus_connector4D`: post-composes with
   `cdxUltra25_radialTaperTwist (π/2 + 1/8) (1 + μ/4) (1 + μ/2)` via `cdx25B2_postcomp_regular`,
   fixing the bottom seam and all low-radius torus boxes pointwise while matching
   `cdxUltra25_widePinchedA` (i.e. `cdx25p1_nativeExit`) at the top boundary and collar.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: Open Torus Smoothing Boxes & Coordinate Recovery on `(0, π)` -/

section TorusOpenBox

/-- Open coordinate box in `s31cMerTubeChart4D false` for `α ∈ (α_lo, α_hi) ⊂ (0, π)`,
`|ψ| < ψ_lim ≤ 1/2`, `‖v‖ ∈ (r_lo, r_hi) ⊂ (0, 2)`. -/
def swMidJ2_torusOpenBox (α_lo α_hi ψ_lim r_lo r_hi : ℝ) : Set Euc4 :=
  torusThickOpenDom ∩
    {z : Euc4 |
      (torusThickInvTheta z) 1 < 0 ∧
      0 < (torusThickInvPhi z) 0 ∧
      α_lo < Real.arccos (-(torusThickInvTheta z) 0) ∧
      Real.arccos (-(torusThickInvTheta z) 0) < α_hi ∧
      |Real.arcsin ((torusThickInvPhi z) 1)| < ψ_lim ∧
      r_lo < ‖torusThickInvV z‖ ∧ ‖torusThickInvV z‖ < r_hi}

lemma swMidJ2_torusOpenBox_isOpen (α_lo α_hi ψ_lim r_lo r_hi : ℝ) :
    IsOpen (swMidJ2_torusOpenBox α_lo α_hi ψ_lim r_lo r_hi) := by
  have hθ : ContinuousOn torusThickInvTheta torusThickOpenDom :=
    (contDiff_fst.comp_contDiffOn contDiffOn_torusThickInv).continuousOn
  have hφ : ContinuousOn torusThickInvPhi torusThickOpenDom :=
    ((contDiff_fst.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).continuousOn
  have hv : ContinuousOn torusThickInvV torusThickOpenDom :=
    ((contDiff_snd.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).continuousOn
  have hθ0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn hθ
  have hθ1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp_continuousOn hθ
  have hφ0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn hφ
  have hφ1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp_continuousOn hφ
  have hα : ContinuousOn (fun z => Real.arccos (-(torusThickInvTheta z) 0)) torusThickOpenDom :=
    Real.continuous_arccos.comp_continuousOn hθ0.neg
  have hψ : ContinuousOn (fun z => |Real.arcsin ((torusThickInvPhi z) 1)|) torusThickOpenDom :=
    (Real.continuous_arcsin.comp_continuousOn hφ1).abs
  have hvn : ContinuousOn (fun z => ‖torusThickInvV z‖) torusThickOpenDom := hv.norm
  have h1 := hθ1.isOpen_inter_preimage isOpen_torusThickOpenDom (isOpen_Iio (a := (0 : ℝ)))
  have h2 := hφ0.isOpen_inter_preimage isOpen_torusThickOpenDom (isOpen_Ioi (a := (0 : ℝ)))
  have h3 := hα.isOpen_inter_preimage isOpen_torusThickOpenDom (isOpen_Ioo (a := α_lo) (b := α_hi))
  have h4 := hψ.isOpen_inter_preimage isOpen_torusThickOpenDom (isOpen_Iio (a := ψ_lim))
  have h5 := hvn.isOpen_inter_preimage isOpen_torusThickOpenDom (isOpen_Ioo (a := r_lo) (b := r_hi))
  have hEq : swMidJ2_torusOpenBox α_lo α_hi ψ_lim r_lo r_hi =
      (torusThickOpenDom ∩ (fun z => (torusThickInvTheta z) 1) ⁻¹' Iio 0) ∩
      (torusThickOpenDom ∩ (fun z => (torusThickInvPhi z) 0) ⁻¹' Ioi 0) ∩
      (torusThickOpenDom ∩ (fun z => Real.arccos (-(torusThickInvTheta z) 0)) ⁻¹' Ioo α_lo α_hi) ∩
      (torusThickOpenDom ∩ (fun z => |Real.arcsin ((torusThickInvPhi z) 1)|) ⁻¹' Iio ψ_lim) ∩
      (torusThickOpenDom ∩ (fun z => ‖torusThickInvV z‖) ⁻¹' Ioo r_lo r_hi) := by
    ext z; simp only [swMidJ2_torusOpenBox, mem_inter_iff, mem_ofPred_eq, mem_preimage,
      mem_Iio, mem_Ioi, mem_Ioo]; tauto
  rw [hEq]
  exact (((h1.inter h2).inter h3).inter h4).inter h5

/-- Exact coordinate recovery on `s31cMerTubeChart4D false` for `α ∈ (0, π)`, `|ψ| ≤ 1/2`, `‖v‖ < 2`. -/
lemma swMidJ2_merTube_coords {α ψ : ℝ} {v : Euc 2}
    (hα0 : 0 < α) (hαpi : α < Real.pi) (hψ : |ψ| ≤ 1 / 2) (hv2 : ‖v‖ < 2) :
    let z := s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v))
    z ∈ torusThickOpenDom ∧
    (torusThickInvTheta z) 1 < 0 ∧
    0 < (torusThickInvPhi z) 0 ∧
    Real.arccos (-(torusThickInvTheta z) 0) = α ∧
    Real.arcsin ((torusThickInvPhi z) 1) = ψ ∧
    ‖torusThickInvV z‖ = ‖v‖ := by
  intro z
  have h1 : ‖rotAngle2D α torusAntiE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
  have h2 : ‖rotAngle2D ψ torusBaseE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
  have hv (i : Fin 2) : |v i| < 2 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v i).trans_lt hv2
  have hz_eq : z = torusThickMap (rotAngle2D α torusAntiE0) (rotAngle2D ψ torusBaseE0) v := by
    dsimp only [z]; rw [s31cMerTubeChart4D_apply]; rfl
  rw [hz_eq]
  have hI := torusThickInv_leftInverse_open h1 h2 (hv 0) (hv 1)
  have hpi := Real.two_le_pi
  have hsin_pos : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 hαpi
  have hcos_pos : 0 < Real.cos ψ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_le.mp hψ).1], by linarith [(abs_le.mp hψ).2]⟩
  refine ⟨hI.2.2.2, ?_, ?_, ?_, ?_, by rw [hI.2.2.1]⟩
  · rw [hI.1, rotAngle2D_torusAntiE0]; change -Real.sin α < 0; linarith
  · rw [hI.2.1, rotAngle2D_torusBaseE0]; exact hcos_pos
  · rw [hI.1, rotAngle2D_torusAntiE0]
    change Real.arccos (-(-Real.cos α)) = α
    rw [neg_neg, Real.arccos_cos hα0.le hαpi.le]
  · rw [hI.2.1, rotAngle2D_torusBaseE0]
    change Real.arcsin (Real.sin ψ) = ψ
    exact Real.arcsin_sin (by linarith [(abs_le.mp hψ).1]) (by linarith [(abs_le.mp hψ).2])

lemma swMidJ2_merTube_mem_torusOpenBox {α_lo α_hi ψ_lim r_lo r_hi α ψ : ℝ} {v : Euc 2}
    (hαlo0 : 0 ≤ α_lo) (hαhipi : α_hi ≤ Real.pi) (hψlim : ψ_lim ≤ 1 / 2) (hrhi2 : r_hi ≤ 2)
    (hα1 : α_lo < α) (hα2 : α < α_hi) (hψ : |ψ| < ψ_lim) (hr1 : r_lo < ‖v‖) (hr2 : ‖v‖ < r_hi) :
    s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v)) ∈
      swMidJ2_torusOpenBox α_lo α_hi ψ_lim r_lo r_hi := by
  have hc := swMidJ2_merTube_coords (hαlo0.trans_lt hα1) (hα2.trans_le hαhipi)
    (hψ.le.trans hψlim) (hr2.trans_le hrhi2)
  refine ⟨hc.1, hc.2.1, hc.2.2.1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hc.2.2.2.1]; exact hα1
  · rw [hc.2.2.2.1]; exact hα2
  · rw [hc.2.2.2.2.1]; exact hψ
  · rw [hc.2.2.2.2.2]; exact hr1
  · rw [hc.2.2.2.2.2]; exact hr2

lemma swMidJ2_torusOpenBox_coords {α_lo α_hi ψ_lim r_lo r_hi : ℝ}
    (hαlo0 : 0 ≤ α_lo) (hαhipi : α_hi ≤ Real.pi) {z : Euc4}
    (hz : z ∈ swMidJ2_torusOpenBox α_lo α_hi ψ_lim r_lo r_hi) :
    ∃ (α ψ : ℝ) (v : Euc 2),
      α_lo < α ∧ α < α_hi ∧ |ψ| < ψ_lim ∧ r_lo < ‖v‖ ∧ ‖v‖ < r_hi ∧
      Real.arccos (-(torusThickInvTheta z) 0) = α ∧
      ‖torusThickInvV z‖ = ‖v‖ ∧
      z = s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v)) := by
  rcases hz with ⟨hdom, hθ1, hφ0, hα1, hα2, hψ, hr1, hr2⟩
  obtain ⟨hnθ, hnφ⟩ := s2b_torusThickInv_unit hdom
  let α : ℝ := Real.arccos (-(torusThickInvTheta z) 0)
  let ψ : ℝ := Real.arcsin ((torusThickInvPhi z) 1)
  have hθ_sq : (torusThickInvTheta z 0) ^ 2 + (torusThickInvTheta z 1) ^ 2 = 1 := by
    have := EuclideanSpace.norm_sq_eq (torusThickInvTheta z)
    rw [hnθ, one_pow, Fin.sum_univ_two] at this
    simp only [Real.norm_eq_abs, sq_abs] at this; exact this.symm
  have hφ_sq : (torusThickInvPhi z 0) ^ 2 + (torusThickInvPhi z 1) ^ 2 = 1 := by
    have := EuclideanSpace.norm_sq_eq (torusThickInvPhi z)
    rw [hnφ, one_pow, Fin.sum_univ_two] at this
    simp only [Real.norm_eq_abs, sq_abs] at this; exact this.symm
  have hθ0_le : |(torusThickInvTheta z) 0| ≤ 1 := by
    have := PiLp.norm_apply_le (torusThickInvTheta z) (0 : Fin 2)
    rwa [hnθ, Real.norm_eq_abs] at this
  have hφ1_le : |(torusThickInvPhi z) 1| ≤ 1 := by
    have := PiLp.norm_apply_le (torusThickInvPhi z) (1 : Fin 2)
    rwa [hnφ, Real.norm_eq_abs] at this
  have hsin_pos : 0 < Real.sin α :=
    Real.sin_pos_of_pos_of_lt_pi (hαlo0.trans_lt hα1) (hα2.trans_le hαhipi)
  have hcos_α : Real.cos α = -(torusThickInvTheta z) 0 := by
    dsimp only [α]
    exact Real.cos_arccos (by linarith [(abs_le.mp hθ0_le).2]) (by linarith [(abs_le.mp hθ0_le).1])
  have hθ_eq : torusThickInvTheta z = rotAngle2D α torusAntiE0 := by
    rw [rotAngle2D_torusAntiE0]
    ext i; fin_cases i
    · change torusThickInvTheta z 0 = -Real.cos α; linarith
    · change torusThickInvTheta z 1 = -Real.sin α
      have hsq : (torusThickInvTheta z 1) ^ 2 = (Real.sin α) ^ 2 := by
        have hsc := Real.sin_sq_add_cos_sq α
        rw [hcos_α, neg_sq] at hsc; linarith
      nlinarith [hsin_pos, hθ1]
  have hφ_eq : torusThickInvPhi z = rotAngle2D ψ torusBaseE0 := by
    rw [rotAngle2D_torusBaseE0]
    ext i; fin_cases i
    · change torusThickInvPhi z 0 = Real.cos ψ
      simp only [ψ, Real.cos_arcsin]
      have hsq : (torusThickInvPhi z 0) ^ 2 = 1 - (torusThickInvPhi z 1) ^ 2 := by linarith
      have hsq2 : (Real.sqrt (1 - (torusThickInvPhi z 1) ^ 2)) ^ 2 = 1 - (torusThickInvPhi z 1) ^ 2 :=
        Real.sq_sqrt (by nlinarith [sq_abs (torusThickInvPhi z 1), hφ1_le])
      nlinarith [Real.sqrt_nonneg (1 - (torusThickInvPhi z 1) ^ 2), hφ0]
    · change torusThickInvPhi z 1 = Real.sin ψ
      exact (Real.sin_arcsin (abs_le.mp hφ1_le).1 (abs_le.mp hφ1_le).2).symm
  refine ⟨α, ψ, torusThickInvV z, hα1, hα2, hψ, hr1, hr2, rfl, rfl, ?_⟩
  rw [s31cMerTubeChart4D_apply]
  change z = torusThickMap (rotAngle2D α torusAntiE0) (rotAngle2D ψ torusBaseE0) (torusThickInvV z)
  rw [← hθ_eq, ← hφ_eq, torusThickMap_torusThickInv hdom]

lemma swMidJ2_mem_torusBox4D_of_merTube {α_lo α_hi ψ_lim r_lo r_hi α ψ : ℝ} {v : Euc 2}
    (h1 : α_lo ≤ α) (h2 : α ≤ α_hi) (h3 : |ψ| ≤ ψ_lim) (h4 : r_lo ≤ ‖v‖) (h5 : ‖v‖ ≤ r_hi) :
    s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v)) ∈
      cdx25B2_torusBox4D α_lo α_hi ψ_lim r_lo r_hi := by
  rw [cdx25B2_torusBox4D_mem_iff]
  exact ⟨α, ψ, v, h1, h2, h3, h4, h5, by rw [s31cMerTubeChart4D_apply]; rfl⟩

private lemma swMidJ2_torusMap_openDom_and_norm (α ψ : ℝ) {v : Euc 2} (hv2 : ‖v‖ < 2) :
    torusThickMap (rotAngle2D α torusAntiE0) (rotAngle2D ψ torusBaseE0) v ∈ torusThickOpenDom ∧
    ‖torusThickInvV (torusThickMap (rotAngle2D α torusAntiE0) (rotAngle2D ψ torusBaseE0) v)‖ = ‖v‖ := by
  have h1 : ‖rotAngle2D α torusAntiE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
  have h2 : ‖rotAngle2D ψ torusBaseE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
  have hv (i : Fin 2) : |v i| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v i).trans_lt hv2
  have hI := torusThickInv_leftInverse_open h1 h2 (hv 0) (hv 1)
  exact ⟨hI.2.2.2, by rw [hI.2.2.1]⟩

end TorusOpenBox

/-! ## Section 2: Isometric Seam Frame & Far-Torus Staircase (`S1..S5`) -/

section FarStaircase

/-- Explicit isometric seam frame map `w ↦ ![childBWireSgnVal sgn * w 1, w 0]`. -/
def swMidJ2_seamFrameCLM (sgn : Bool) : Euc 2 →L[ℝ] Euc 2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => WithLp.toLp 2 ![childBWireSgnVal sgn * w 1, w 0]
      map_add' := fun x y => by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun c x => by ext i; fin_cases i <;> simp [mul_left_comm] }

lemma swMidJ2_seamFrameCLM_apply (sgn : Bool) (w : Euc 2) :
    swMidJ2_seamFrameCLM sgn w = WithLp.toLp 2 ![childBWireSgnVal sgn * w 1, w 0] := rfl

lemma swMidJ2_seamFrameCLM_norm (sgn : Bool) (w : Euc 2) :
    ‖swMidJ2_seamFrameCLM sgn w‖ = ‖w‖ := by
  have hsq : ‖swMidJ2_seamFrameCLM sgn w‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [swMidJ2_seamFrameCLM_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs]
    have hs := childBWireSgnVal_sq sgn
    linear_combination (w 1 ^ 2) * hs
  nlinarith only [hsq, norm_nonneg (swMidJ2_seamFrameCLM sgn w), norm_nonneg w]

lemma swMidJ2_seamFrameCLM_bijective (sgn : Bool) :
    Function.Bijective (swMidJ2_seamFrameCLM sgn) := by
  refine ⟨fun x y h => ?_, fun y => ⟨WithLp.toLp 2 ![y 1, childBWireSgnVal sgn * y 0], ?_⟩⟩
  · have h0 := congrArg (fun v : Euc 2 => v 0) h
    have h1 := congrArg (fun v : Euc 2 => v 1) h
    simp only [swMidJ2_seamFrameCLM_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    ext i; fin_cases i
    · exact h1
    · exact mul_left_cancel₀ (childBWireSgnVal_ne_zero sgn) h0
  · ext i; fin_cases i
    · change childBWireSgnVal sgn * (childBWireSgnVal sgn * y 0) = y 0
      rw [← mul_assoc, ← sq, childBWireSgnVal_sq, one_mul]
    · rfl

/-- **First Half of Staircase (`S1..S5`, `swMidJ2_farStaircase_4D`)**:
Connects `(α_exit + sgnVal * δ_w * w 1, δ_w * w 0, r_end • u)` through `Box4 ∪ L_far`
to `(α₅, δ_w * w 0, (1 + 3μ/16 + sgn_u * δ_w * w 1) • u)` with `1 < α₅ < 3/2`. -/
theorem swMidJ2_farStaircase_4D
    {μ e_seam α_exit r_end δ_w_max : ℝ} (sgn : Bool)
    (hμ0 : 0 < μ) (hμ16 : μ ≤ 1 / 16)
    (he0 : 0 < e_seam) (he_hi : 4 * e_seam < μ / 8)
    (hα_lo : (5 / 2 : ℝ) ≤ α_exit) (hα_hi : α_exit < Real.pi - 1 / 16)
    (hr_lo : 1 + (3 / 2 : ℝ) * e_seam ≤ r_end) (hr_hi : r_end ≤ 1 + 2 * e_seam)
    (hδwmax0 : 0 < δ_w_max) :
    let sgn_u : ℝ := -(childBWireSgnVal sgn)
    let r_horiz : ℝ := 1 + (3 / 16 : ℝ) * μ
    ∃ δ_far_lim : ℝ, 0 < δ_far_lim ∧ δ_far_lim ≤ δ_w_max ∧ δ_far_lim ≤ e_seam / 8 ∧ δ_far_lim ≤ μ / 128 ∧
      ∀ {δ_w : ℝ}, 0 < δ_w → δ_w ≤ δ_far_lim →
        ∃ (α₅ : ℝ) (A15 : Cdx25B2RegularAnnulus Euc4),
          1 < α₅ ∧ α₅ < 3 / 2 ∧
          (∀ q : attachingRegion,
            A15.F (handleToEuc4 q.1) =
              s31cMerTubeChart4D false (euc2ProdToEuc4
                (WithLp.toLp 2 ![α_exit, 0] + δ_w • swMidJ2_seamFrameCLM sgn q.1.2.1,
                 r_end • q.1.1.1))) ∧
          (∀ q : attachingRegion,
            A15.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
              s31cMerTubeChart4D false (euc2ProdToEuc4
                (WithLp.toLp 2 ![α₅, 0 + δ_w * q.1.2.1 0],
                 (r_horiz + sgn_u * δ_w * q.1.2.1 1) • q.1.1.1))) ∧
          (∀ z ∈ A15.F '' cdx25B_annulus,
            (z ∈ cdx25B2_torusBox4D (1 / 4) 2 (1 / 8) (1 + e_seam / 2) (1 + μ / 4) ∨
             z ∈ cdx25B2_torusBox4D 2 (α_exit + δ_w) (2 * δ_w) (1 + e_seam / 2) r_end) ∧
            1 < Real.arccos (-(torusThickInvTheta z) 0) ∧
            ‖torusThickInvV z‖ ≤ 1 + μ / 4) ∧
          (∀ z ∈ A15.F '' cdx25B_openAnnulus,
            α₅ < Real.arccos (-(torusThickInvTheta z) 0) ∨ ‖torusThickInvV z‖ < r_horiz - δ_w) := by
  intro sgn_u r_horiz
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hLq1 : 0 < e_seam / 2 := half_pos he0
  have hLq2 : 0 < μ / 32 := by positivity
  obtain ⟨Q₁⟩ := cdx25B2_exists_quarterTurnData hLq1
  obtain ⟨Q₂⟩ := cdx25B2_exists_quarterTurnData hLq2
  let δ_far_lim : ℝ :=
    min δ_w_max (min (e_seam / 8) (min (μ / 128)
      (min (1 / (4 * Q₁.M_q)) (min (1 / (4 * Q₂.M_q)) (min (Q₁.α₁ / 4) (Q₂.α₁ / 4))))))
  have hδlim0 : 0 < δ_far_lim := by
    have := Q₁.hMq; have := Q₂.hMq; have := Q₁.hα1_pos; have := Q₂.hα1_pos
    exact lt_min hδwmax0 (lt_min (by positivity) (lt_min (by positivity)
      (lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity))))))
  refine ⟨δ_far_lim, hδlim0, min_le_left _ _,
    (min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)), ?_⟩
  intro δ_w hδw0 hδw_le
  have hδ_e : δ_w ≤ e_seam / 8 := hδw_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_μ : δ_w ≤ μ / 128 := hδw_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδ_M1 : δ_w ≤ 1 / (4 * Q₁.M_q) :=
    hδw_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hδ_M2 : δ_w ≤ 1 / (4 * Q₂.M_q) :=
    hδw_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))))
  have hδ_a1 : δ_w ≤ Q₁.α₁ / 4 :=
    hδw_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))))
  have hδ_a2 : δ_w ≤ Q₂.α₁ / 4 :=
    hδw_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))))
  have hsgn_u : |sgn_u| = 1 := by dsimp only [sgn_u]; rw [abs_neg, childBWireSgnVal_abs]
  have hQ1_a := Q₁.hα1_pos; have hQ1_a_le := Q₁.hα1_le; have hQ1_r0 := Q₁.hr1_nonneg; have hQ1_r_le := Q₁.hr1_le
  have hQ2_a := Q₂.hα1_pos; have hQ2_a_le := Q₂.hα1_le; have hQ2_r0 := Q₂.hr1_nonneg; have hQ2_r_le := Q₂.hr1_le
  let α₁ : ℝ := α_exit - (Q₁.r₁ + 2 * δ_w)
  let r₁ : ℝ := r_end - Q₁.α₁
  let α₃ : ℝ := 3 / 2 - Q₂.α₁
  let r₃ : ℝ := r₁ + (Q₂.r₁ + 2 * δ_w)
  let r₄ : ℝ := r_horiz - Q₂.α₁
  let α₅ : ℝ := α₃ - (Q₂.r₁ + 2 * δ_w)
  have hα1_eq : α₁ = α_exit - (Q₁.r₁ + 2 * δ_w) := rfl
  have hr1_eq : r₁ = r_end - Q₁.α₁ := rfl
  have hα3_eq : α₃ = 3 / 2 - Q₂.α₁ := rfl
  have hr3_eq : r₃ = r₁ + (Q₂.r₁ + 2 * δ_w) := rfl
  have hr_horiz_eq : r_horiz = 1 + (3 / 16 : ℝ) * μ := rfl
  have hr4_eq : r₄ = r_horiz - Q₂.α₁ := rfl
  have hα5_eq : α₅ = α₃ - (Q₂.r₁ + 2 * δ_w) := rfl
  have hα1_gt2 : 2 + δ_w < α₁ := by linarith
  have hr1_lo : 1 + e_seam / 2 < r₁ - δ_w := by linarith
  have hr1_hi : r₁ + δ_w < r_end := by linarith
  have hr3_lt_r4 : r₃ + δ_w < r₄ := by linarith
  have hα5_gt1 : 1 < α₅ := by linarith
  have hα5_lt : α₅ < 3 / 2 := by linarith
  -- Build S1..S5:
  obtain ⟨S1, hS1_in, hS1_out, hS1_bd⟩ :=
    cdx25B2_corner_tube4D .downToLeft Q₁ (α_start := α_exit) (ψ₀ := 0) (r_start := r_end)
      (δ_w := δ_w) (sgn_u := sgn_u) hδw0 hδ_M1 hsgn_u
      (by rw [abs_zero, zero_add]; linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  obtain ⟨S2, hS2_in, hS2_out, hS2_bd⟩ :=
    cdx25B2_horiz_tube4D (α_start := α₁) (α_end := 3 / 2) (ψ_start := 0) (ψ_end := 0)
      (r₀ := r₁) (δ_w := δ_w) (sgn_r := sgn_u) (by linarith) hδw0 hsgn_u
      (by norm_num) (by linarith) (by rw [abs_zero, max_self, zero_add]; linarith) (by linarith) (by linarith)
  obtain ⟨S3, hS3_in, hS3_out, hS3_bd⟩ :=
    cdx25B2_corner_tube4D .leftToUp Q₂ (α_start := 3 / 2) (ψ₀ := 0) (r_start := r₁)
      (δ_w := δ_w) (sgn_u := sgn_u) hδw0 hδ_M2 hsgn_u
      (by rw [abs_zero, zero_add]; linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  obtain ⟨S4, hS4_in, hS4_out, hS4_bd⟩ :=
    cdx25B2_vert_tube4D 0 false (α₀ := α₃) (ψ₀ := 0) (r_start := r₃) (r_end := r₄)
      (δ_1 := δ_w) (δ_2 := δ_w) (sgn_α := sgn_u) (by linarith) hδw0 hδw0 hsgn_u
      (by rw [max_self]; linarith) (by rw [max_self]; linarith)
      (by rw [max_self, abs_zero, zero_add]; linarith) (by linarith) (by linarith)
  obtain ⟨S5, hS5_in, hS5_out, hS5_bd⟩ :=
    cdx25B2_corner_tube4D .upToLeft Q₂ (α_start := α₃) (ψ₀ := 0) (r_start := r₄)
      (δ_w := δ_w) (sgn_u := sgn_u) hδw0 hδ_M2 hsgn_u
      (by rw [abs_zero, zero_add]; linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  have hcoord : ∀ (α ψ : ℝ) (v : Euc 2), 0 < α → α < Real.pi → |ψ| ≤ 1 / 2 → ‖v‖ < 2 →
      Real.arccos (-(torusThickInvTheta (s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v)))) 0) = α ∧
      ‖torusThickInvV (s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v)))‖ = ‖v‖ :=
    fun _ _ _ h1 h2 h3 h4 => let hc := swMidJ2_merTube_coords h1 h2 h3 h4; ⟨hc.2.2.2.1, hc.2.2.2.2.2⟩
  -- Join S1 ++ S2:
  let V12 := swMidJ2_torusOpenBox (α₁ - δ_w / 2) (α₁ + δ_w / 2) (2 * δ_w) (1 + e_seam / 2) r_end
  have hSep12 : Disjoint (S1.F '' cdx25B_openAnnulus) (S2.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]; rintro _ ⟨z1, hz1, rfl⟩ ⟨z2, hz2, hEq⟩
    obtain ⟨a1, p1, v1, hp1, ⟨ha1_lo, ha1_hi, hr1_a, hr1_b, hgt1⟩, hF1⟩ := hS1_bd z1 ⟨hz1.1, hz1.2.1.le, hz1.2.2⟩
    obtain ⟨a2, p2, v2, ha2_lo, ha2_hi, _, hp2_lo, hp2_hi, hr2_a, hr2_b, hF2⟩ := hS2_bd z2 hz2
    have hc1 := hcoord a1 p1 v1 (by linarith) (by linarith) (by rw [sub_zero] at hp1; linarith) (by linarith)
    have hc2 := hcoord a2 p2 v2 (by linarith) (by linarith)
      (by simp only [min_self, max_self] at hp2_lo hp2_hi; exact abs_le.mpr ⟨by linarith, by linarith⟩) (by linarith)
    rw [← hF1] at hc1; rw [← hF2, hEq] at hc2
    linarith [hgt1 hz1, hc1.1, hc2.1]
  have hSeam12 : ∀ q : attachingRegion, S2.F (handleToEuc4 q.1) ∈ V12 := fun q => by
    rw [hS2_in q]
    have hw0 : |q.1.2.1 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 0).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hw1 : |q.1.2.1 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 1).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hterm : |sgn_u * δ_w * q.1.2.1 1| ≤ δ_w := by
      rw [abs_mul, abs_mul, hsgn_u, one_mul, abs_of_pos hδw0]; exact mul_le_of_le_one_right hδw0.le hw1
    have hrn : ‖(r₁ + sgn_u * δ_w * q.1.2.1 1) • q.1.1.1‖ = r₁ + sgn_u * δ_w * q.1.2.1 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith [(abs_le.mp hterm).1]), mem_sphere_zero_iff_norm.mp q.2, mul_one]
    refine swMidJ2_merTube_mem_torusOpenBox (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) ?_ (by rw [hrn]; linarith [(abs_le.mp hterm).1])
      (by rw [hrn]; linarith [(abs_le.mp hterm).2])
    rw [zero_add, abs_mul, abs_of_pos hδw0]; nlinarith
  obtain ⟨A12, hA12_in, hA12_out, hA12_ann, hA12_open⟩ :=
    cdx25B2_join_annuli S1 S2 (swMidJ2_torusOpenBox_isOpen _ _ _ _ _)
      (fun q => by rw [hS1_out q, hS2_in q]) hSep12 hSeam12
  -- Join A12 ++ S3:
  let V23 := swMidJ2_torusOpenBox (3 / 2 - δ_w / 2) (3 / 2 + δ_w / 2) (1 / 8) (1 + e_seam / 2) (r₁ + 2 * δ_w)
  have hSep23 : Disjoint (A12.F '' cdx25B_openAnnulus) (S3.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]; rintro z hz1 ⟨z3, hz3, rfl⟩
    obtain ⟨a3, p3, v3, hp3, ⟨ha3_lo, ha3_hi, hr3_a, hr3_b, _⟩, hF3⟩ := hS3_bd z3 hz3
    have hc3 := hcoord a3 p3 v3 (by linarith) (by linarith) (by rw [sub_zero] at hp3; linarith) (by linarith)
    rw [← hF3] at hc3
    rcases hA12_open hz1 with (⟨z1, hz1', hEq⟩ | hzV) | ⟨z2, hz2', hEq⟩
    · obtain ⟨a1, p1, v1, hp1, ⟨ha1_lo, ha1_hi, hr1_a, hr1_b, _⟩, hF1⟩ := hS1_bd z1 hz1'
      have hc1 := hcoord a1 p1 v1 (by linarith) (by linarith) (by rw [sub_zero] at hp1; linarith) (by linarith)
      rw [← hF1, hEq] at hc1; linarith [hc1.1, hc3.1]
    · obtain ⟨aV, _, _, haV_lo, _, _, _, _, haV_eq, _, _⟩ :=
        swMidJ2_torusOpenBox_coords (by linarith) (by linarith) hzV
      linarith [haV_eq, hc3.1]
    · obtain ⟨a2, p2, v2, ha2_lo, ha2_hi, hgt2, hp2_lo, hp2_hi, hr2_a, hr2_b, hF2⟩ :=
        hS2_bd z2 ⟨hz2'.1, hz2'.2.1.le, hz2'.2.2⟩
      have hc2 := hcoord a2 p2 v2 (by linarith) (by linarith)
        (by simp only [min_self, max_self] at hp2_lo hp2_hi; exact abs_le.mpr ⟨by linarith, by linarith⟩) (by linarith)
      rw [← hF2, hEq] at hc2; linarith [hgt2 hz2', hc2.1, hc3.1]
  have hSeam23 : ∀ q : attachingRegion, S3.F (handleToEuc4 q.1) ∈ V23 := fun q => by
    rw [hS3_in q]
    have hw0 : |q.1.2.1 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 0).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hw1 : |q.1.2.1 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 1).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hterm : |sgn_u * δ_w * q.1.2.1 1| ≤ δ_w := by
      rw [abs_mul, abs_mul, hsgn_u, one_mul, abs_of_pos hδw0]; exact mul_le_of_le_one_right hδw0.le hw1
    have hrn : ‖(r₁ + sgn_u * δ_w * q.1.2.1 1) • q.1.1.1‖ = r₁ + sgn_u * δ_w * q.1.2.1 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith [(abs_le.mp hterm).1]), mem_sphere_zero_iff_norm.mp q.2, mul_one]
    refine swMidJ2_merTube_mem_torusOpenBox (by linarith) (by linarith) (by norm_num) (by linarith)
      (by linarith) (by linarith) ?_ (by rw [hrn]; linarith [(abs_le.mp hterm).1])
      (by rw [hrn]; linarith [(abs_le.mp hterm).2])
    rw [zero_add, abs_mul, abs_of_pos hδw0]; linarith [mul_le_of_le_one_right hδw0.le hw0]
  obtain ⟨A13, hA13_in, hA13_out, hA13_ann, hA13_open⟩ :=
    cdx25B2_join_annuli A12 S3 (swMidJ2_torusOpenBox_isOpen _ _ _ _ _)
      (fun q => by rw [hA12_out q, hS2_out q, hS3_in q]) hSep23 hSeam23
  -- Join A13 ++ S4:
  let V34 := swMidJ2_torusOpenBox (α₃ - 2 * δ_w) (α₃ + 2 * δ_w) (1 / 8) (r₃ - δ_w) (r₃ + δ_w)
  have hSep34 : Disjoint (A13.F '' cdx25B_openAnnulus) (S4.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]; rintro z hz1 ⟨z4, hz4, rfl⟩
    obtain ⟨a4, p4, v4, ha4, hp4, hr4_lo, hr4_hi, _, hF4⟩ := hS4_bd z4 hz4
    rw [max_self] at ha4 hp4
    have hc4 := hcoord a4 p4 v4 (by linarith [(abs_le.mp ha4).1]) (by linarith [(abs_le.mp ha4).2])
      (by rw [sub_zero] at hp4; linarith) (by linarith)
    rw [← hF4] at hc4
    rcases hA13_open hz1 with (hz12 | hzV23) | ⟨z3, hz3', hEq⟩
    · rcases hA12_ann hz12 with (⟨z1, hz1', hEq⟩ | hzV12) | ⟨z2, hz2', hEq⟩
      · obtain ⟨a1, p1, v1, hp1, ⟨ha1_lo, ha1_hi, hr1_a, hr1_b, _⟩, hF1⟩ := hS1_bd z1 hz1'
        have hc1 := hcoord a1 p1 v1 (by linarith) (by linarith) (by rw [sub_zero] at hp1; linarith) (by linarith)
        rw [← hF1, hEq] at hc1; linarith [(abs_le.mp ha4).2, hc1.1, hc4.1]
      · obtain ⟨aV, _, _, haV_lo, _, _, _, _, haV_eq, _, _⟩ :=
          swMidJ2_torusOpenBox_coords (by linarith) (by linarith) hzV12
        linarith [(abs_le.mp ha4).2, haV_eq, hc4.1]
      · obtain ⟨a2, p2, v2, ha2_lo, ha2_hi, _, hp2_lo, hp2_hi, hr2_a, hr2_b, hF2⟩ := hS2_bd z2 hz2'
        have hc2 := hcoord a2 p2 v2 (by linarith) (by linarith)
          (by simp only [min_self, max_self] at hp2_lo hp2_hi; exact abs_le.mpr ⟨by linarith, by linarith⟩) (by linarith)
        rw [← hF2, hEq] at hc2; linarith [(abs_le.mp ha4).2, hc2.1, hc4.1]
    · obtain ⟨_, _, vV, _, _, _, _, hvV_hi, _, hvV_eq, _⟩ :=
        swMidJ2_torusOpenBox_coords (by linarith) (by linarith) hzV23
      linarith [hvV_eq, hc4.2]
    · obtain ⟨a3, p3, v3, hp3, ⟨ha3_lo, ha3_hi, hr3_a, hr3_b, hlt3⟩, hF3⟩ :=
        hS3_bd z3 ⟨hz3'.1, hz3'.2.1.le, hz3'.2.2⟩
      have hc3 := hcoord a3 p3 v3 (by linarith) (by linarith) (by rw [sub_zero] at hp3; linarith) (by linarith)
      rw [← hF3, hEq] at hc3; linarith [hlt3 hz3', hc3.2, hc4.2]
  have hSeam34 : ∀ q : attachingRegion, S4.F (handleToEuc4 q.1) ∈ V34 := fun q => by
    rw [hS4_in q]
    have hw0 : |q.1.2.1 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 0).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hw1 : |q.1.2.1 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 1).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hterm : |sgn_u * δ_w * q.1.2.1 1| ≤ δ_w := by
      rw [abs_mul, abs_mul, hsgn_u, one_mul, abs_of_pos hδw0]; exact mul_le_of_le_one_right hδw0.le hw1
    have hrn : ‖r₃ • q.1.1.1‖ = r₃ := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith), mem_sphere_zero_iff_norm.mp q.2, mul_one]
    refine swMidJ2_merTube_mem_torusOpenBox (by linarith) (by linarith) (by norm_num) (by linarith)
      (by linarith [(abs_le.mp hterm).1]) (by linarith [(abs_le.mp hterm).2]) ?_
      (by rw [hrn]; linarith) (by rw [hrn]; linarith)
    rw [zero_add, abs_mul, abs_of_pos hδw0]; linarith [mul_le_of_le_one_right hδw0.le hw0]
  obtain ⟨A14, hA14_in, hA14_out, hA14_ann, hA14_open⟩ :=
    cdx25B2_join_annuli A13 S4 (swMidJ2_torusOpenBox_isOpen _ _ _ _ _)
      (fun q => by rw [hA13_out q, hS3_out q, hS4_in q]) hSep34 hSeam34
  -- Join A14 ++ S5:
  let V45 := swMidJ2_torusOpenBox (α₃ - 2 * δ_w) (α₃ + 2 * δ_w) (1 / 8) (r₄ - δ_w) (r₄ + δ_w)
  have hSep45 : Disjoint (A14.F '' cdx25B_openAnnulus) (S5.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]; rintro z hz1 ⟨z5, hz5, rfl⟩
    obtain ⟨a5, p5, v5, hp5, ⟨ha5_lo, ha5_hi, hr5_lo, hr5_hi, _⟩, hF5⟩ := hS5_bd z5 hz5
    have hc5 := hcoord a5 p5 v5 (by linarith) (by linarith) (by rw [sub_zero] at hp5; linarith) (by linarith)
    rw [← hF5] at hc5
    rcases hA14_open hz1 with (hz13 | hzV34) | ⟨z4, hz4', hEq⟩
    · rcases hA13_ann hz13 with (hz12 | hzV23) | ⟨z3, hz3', hEq⟩
      · rcases hA12_ann hz12 with (⟨z1, hz1', hEq⟩ | hzV12) | ⟨z2, hz2', hEq⟩
        · obtain ⟨a1, p1, v1, hp1, ⟨ha1_lo, ha1_hi, hr1_a, hr1_b, _⟩, hF1⟩ := hS1_bd z1 hz1'
          have hc1 := hcoord a1 p1 v1 (by linarith) (by linarith) (by rw [sub_zero] at hp1; linarith) (by linarith)
          rw [← hF1, hEq] at hc1; linarith [hc1.1, hc5.1]
        · obtain ⟨aV, _, _, haV_lo, _, _, _, _, haV_eq, _, _⟩ :=
            swMidJ2_torusOpenBox_coords (by linarith) (by linarith) hzV12
          linarith [haV_eq, hc5.1]
        · obtain ⟨a2, p2, v2, ha2_lo, ha2_hi, _, hp2_lo, hp2_hi, hr2_a, hr2_b, hF2⟩ := hS2_bd z2 hz2'
          have hc2 := hcoord a2 p2 v2 (by linarith) (by linarith)
            (by simp only [min_self, max_self] at hp2_lo hp2_hi; exact abs_le.mpr ⟨by linarith, by linarith⟩) (by linarith)
          rw [← hF2, hEq] at hc2; linarith [hc2.1, hc5.1]
      · obtain ⟨_, _, vV, _, _, _, _, hvV_hi, _, hvV_eq, _⟩ :=
          swMidJ2_torusOpenBox_coords (by linarith) (by linarith) hzV23
        linarith [hvV_eq, hc5.2]
      · obtain ⟨a3, p3, v3, hp3, ⟨ha3_lo, ha3_hi, hr3_a, hr3_b, _⟩, hF3⟩ := hS3_bd z3 hz3'
        have hc3 := hcoord a3 p3 v3 (by linarith) (by linarith) (by rw [sub_zero] at hp3; linarith) (by linarith)
        rw [← hF3, hEq] at hc3; linarith [hc3.2, hc5.2]
    · obtain ⟨_, _, vV, _, _, _, _, hvV_hi, _, hvV_eq, _⟩ :=
        swMidJ2_torusOpenBox_coords (by linarith) (by linarith) hzV34
      linarith [hvV_eq, hc5.2]
    · obtain ⟨a4, p4, v4, ha4, hp4, hr4_lo, hr4_hi, hlt4, hF4⟩ :=
        hS4_bd z4 ⟨hz4'.1, hz4'.2.1.le, hz4'.2.2⟩
      rw [max_self] at ha4 hp4
      have hc4 := hcoord a4 p4 v4 (by linarith [(abs_le.mp ha4).1]) (by linarith [(abs_le.mp ha4).2])
        (by rw [sub_zero] at hp4; linarith) (by linarith)
      rw [← hF4, hEq] at hc4; linarith [hlt4 hz4', hc4.2, hc5.2]
  have hSeam45 : ∀ q : attachingRegion, S5.F (handleToEuc4 q.1) ∈ V45 := fun q => by
    rw [hS5_in q]
    have hw0 : |q.1.2.1 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 0).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hw1 : |q.1.2.1 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 1).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hterm : |sgn_u * δ_w * q.1.2.1 1| ≤ δ_w := by
      rw [abs_mul, abs_mul, hsgn_u, one_mul, abs_of_pos hδw0]; exact mul_le_of_le_one_right hδw0.le hw1
    have hrn : ‖r₄ • q.1.1.1‖ = r₄ := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith), mem_sphere_zero_iff_norm.mp q.2, mul_one]
    refine swMidJ2_merTube_mem_torusOpenBox (by linarith) (by linarith) (by norm_num) (by linarith)
      (by linarith [(abs_le.mp hterm).1]) (by linarith [(abs_le.mp hterm).2]) ?_
      (by rw [hrn]; linarith) (by rw [hrn]; linarith)
    rw [zero_add, abs_mul, abs_of_pos hδw0]; linarith [mul_le_of_le_one_right hδw0.le hw0]
  obtain ⟨A15, hA15_in, hA15_out, hA15_ann, hA15_open⟩ :=
    cdx25B2_join_annuli A14 S5 (swMidJ2_torusOpenBox_isOpen _ _ _ _ _)
      (fun q => by rw [hA14_out q, hS4_out q, hS5_in q]; simp only [Bool.false_eq_true, ↓reduceIte]) hSep45 hSeam45
  refine ⟨α₅, A15, hα5_gt1, hα5_lt, ?_, ?_, ?_, ?_⟩
  · intro q
    rw [hA15_in q, hA14_in q, hA13_in q, hA12_in q, hS1_in q]
    refine congrArg (s31cMerTubeChart4D false ∘ euc2ProdToEuc4) (Prod.ext ?_ rfl)
    ext i; fin_cases i
    · change α_exit - -(childBWireSgnVal sgn) * δ_w * q.1.2.1 1 =
        α_exit + δ_w * (childBWireSgnVal sgn * q.1.2.1 1); ring
    · change 0 + δ_w * q.1.2.1 0 = 0 + δ_w * q.1.2.1 0; rfl
  · intro q
    rw [hA15_out q, hS5_out q]
    dsimp only [α₅, r₄]
    exact congrArg (s31cMerTubeChart4D false ∘ euc2ProdToEuc4)
      (Prod.ext rfl (congrArg (· • q.1.1.1) (by ring)))
  · intro z hz
    rcases hA15_ann hz with (hz14 | hzV45) | ⟨z5, hz5', rfl⟩
    · rcases hA14_ann hz14 with (hz13 | hzV34) | ⟨z4, hz4', rfl⟩
      · rcases hA13_ann hz13 with (hz12 | hzV23) | ⟨z3, hz3', rfl⟩
        · rcases hA12_ann hz12 with (⟨z1, hz1', rfl⟩ | hzV12) | ⟨z2, hz2', rfl⟩
          · obtain ⟨a1, p1, v1, hp1, ⟨ha1_lo, ha1_hi, hr1_a, hr1_b, _⟩, hF1⟩ := hS1_bd z1 hz1'
            rw [sub_zero] at hp1
            have hc1 := hcoord a1 p1 v1 (by linarith) (by linarith) (by linarith) (by linarith)
            rw [hF1]
            exact ⟨Or.inr (swMidJ2_mem_torusBox4D_of_merTube (by linarith) ha1_hi (by linarith) (by linarith) hr1_b),
              by rw [hc1.1]; linarith, by rw [hc1.2]; linarith⟩
          · obtain ⟨aV, pV, vV, ha1, ha2, hpV, hr1, hr2, ha_eq, hv_eq, hEq⟩ :=
              swMidJ2_torusOpenBox_coords (by linarith) (by linarith) hzV12
            refine ⟨Or.inr ?_, by rw [ha_eq]; linarith, by rw [hv_eq]; linarith⟩
            rw [hEq]
            exact swMidJ2_mem_torusBox4D_of_merTube (by linarith) (by linarith) hpV.le hr1.le hr2.le
          · obtain ⟨a2, p2, v2, ha2_lo, ha2_hi, _, hp2_lo, hp2_hi, hr2_a, hr2_b, hF2⟩ := hS2_bd z2 hz2'
            simp only [min_self, max_self] at hp2_lo hp2_hi
            have hp2_abs : |p2| ≤ δ_w := abs_le.mpr ⟨by linarith, by linarith⟩
            have hc2 := hcoord a2 p2 v2 (by linarith) (by linarith) (by linarith) (by linarith)
            rw [hF2]
            refine ⟨?_, by rw [hc2.1]; linarith, by rw [hc2.2]; linarith⟩
            by_cases h2 : 2 ≤ a2
            · exact Or.inr (swMidJ2_mem_torusBox4D_of_merTube h2 (by linarith) (by linarith) (by linarith) (by linarith))
            · exact Or.inl (swMidJ2_mem_torusBox4D_of_merTube (by linarith) (by linarith) (by linarith) (by linarith) (by linarith))
        · obtain ⟨aV, pV, vV, ha1, ha2, hpV, hr1, hr2, ha_eq, hv_eq, hEq⟩ :=
            swMidJ2_torusOpenBox_coords (by linarith) (by linarith) hzV23
          refine ⟨Or.inl ?_, by rw [ha_eq]; linarith, by rw [hv_eq]; linarith⟩
          rw [hEq]
          exact swMidJ2_mem_torusBox4D_of_merTube (by linarith) (by linarith) hpV.le hr1.le (by linarith)
        · obtain ⟨a3, p3, v3, hp3, ⟨ha3_lo, ha3_hi, hr3_a, hr3_b, _⟩, hF3⟩ := hS3_bd z3 hz3'
          rw [sub_zero] at hp3
          have hc3 := hcoord a3 p3 v3 (by linarith) (by linarith) (by linarith) (by linarith)
          rw [hF3]
          exact ⟨Or.inl (swMidJ2_mem_torusBox4D_of_merTube (by linarith) (by linarith)
            (by linarith) (by linarith) (by linarith)), by rw [hc3.1]; linarith, by rw [hc3.2]; linarith⟩
      · obtain ⟨aV, pV, vV, ha1, ha2, hpV, hr1, hr2, ha_eq, hv_eq, hEq⟩ :=
          swMidJ2_torusOpenBox_coords (by linarith) (by linarith) hzV34
        refine ⟨Or.inl ?_, by rw [ha_eq]; linarith, by rw [hv_eq]; linarith⟩
        rw [hEq]
        exact swMidJ2_mem_torusBox4D_of_merTube (by linarith) (by linarith) hpV.le (by linarith) (by linarith)
      · obtain ⟨a4, p4, v4, ha4, hp4, hr4_lo, hr4_hi, _, hF4⟩ := hS4_bd z4 hz4'
        rw [max_self] at ha4 hp4; rw [sub_zero] at hp4
        have hc4 := hcoord a4 p4 v4 (by linarith [(abs_le.mp ha4).1]) (by linarith [(abs_le.mp ha4).2]) (by linarith) (by linarith)
        rw [hF4]
        exact ⟨Or.inl (swMidJ2_mem_torusBox4D_of_merTube (by linarith [(abs_le.mp ha4).1])
          (by linarith [(abs_le.mp ha4).2]) (by linarith) (by linarith) (by linarith)),
          by rw [hc4.1]; linarith [(abs_le.mp ha4).1], by rw [hc4.2]; linarith⟩
    · obtain ⟨aV, pV, vV, ha1, ha2, hpV, hr1, hr2, ha_eq, hv_eq, hEq⟩ :=
        swMidJ2_torusOpenBox_coords (by linarith) (by linarith) hzV45
      refine ⟨Or.inl ?_, by rw [ha_eq]; linarith, by rw [hv_eq]; linarith⟩
      rw [hEq]
      exact swMidJ2_mem_torusBox4D_of_merTube (by linarith) (by linarith) hpV.le (by linarith) (by linarith)
    · obtain ⟨a5, p5, v5, hp5, ⟨ha5_lo, ha5_hi, hr5_lo, hr5_hi, _⟩, hF5⟩ := hS5_bd z5 hz5'
      rw [sub_zero] at hp5
      have hc5 := hcoord a5 p5 v5 (by linarith) (by linarith) (by linarith) (by linarith)
      rw [hF5]
      exact ⟨Or.inl (swMidJ2_mem_torusBox4D_of_merTube (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith)), by rw [hc5.1]; linarith, by rw [hc5.2]; linarith⟩
  · intro z hz
    rcases hA15_open hz with (hz14 | hzV45) | ⟨z5, hz5', rfl⟩
    · rcases hA14_ann hz14 with (hz13 | hzV34) | ⟨z4, hz4', rfl⟩
      · rcases hA13_ann hz13 with (hz12 | hzV23) | ⟨z3, hz3', rfl⟩
        · rcases hA12_ann hz12 with (⟨z1, hz1', rfl⟩ | hzV12) | ⟨z2, hz2', rfl⟩
          · obtain ⟨a1, p1, v1, hp1, ⟨ha1_lo, ha1_hi, hr1_a, hr1_b, _⟩, hF1⟩ := hS1_bd z1 hz1'
            have hc1 := hcoord a1 p1 v1 (by linarith) (by linarith) (by rw [sub_zero] at hp1; linarith) (by linarith)
            left; rw [hF1, hc1.1]; linarith
          · obtain ⟨aV, _, _, haV_lo, _, _, _, _, haV_eq, _, _⟩ :=
              swMidJ2_torusOpenBox_coords (by linarith) (by linarith) hzV12
            left; rw [haV_eq]; linarith
          · obtain ⟨a2, p2, v2, ha2_lo, ha2_hi, _, hp2_lo, hp2_hi, hr2_a, hr2_b, hF2⟩ := hS2_bd z2 hz2'
            have hc2 := hcoord a2 p2 v2 (by linarith) (by linarith)
              (by simp only [min_self, max_self] at hp2_lo hp2_hi; exact abs_le.mpr ⟨by linarith, by linarith⟩) (by linarith)
            left; rw [hF2, hc2.1]; linarith
        · obtain ⟨_, _, vV, _, _, _, _, hvV_hi, _, hvV_eq, _⟩ :=
            swMidJ2_torusOpenBox_coords (by linarith) (by linarith) hzV23
          right; rw [hvV_eq]; linarith
        · obtain ⟨a3, p3, v3, hp3, ⟨ha3_lo, ha3_hi, hr3_a, hr3_b, _⟩, hF3⟩ := hS3_bd z3 hz3'
          have hc3 := hcoord a3 p3 v3 (by linarith) (by linarith) (by rw [sub_zero] at hp3; linarith) (by linarith)
          right; rw [hF3, hc3.2]; linarith
      · obtain ⟨_, _, vV, _, _, _, _, hvV_hi, _, hvV_eq, _⟩ :=
          swMidJ2_torusOpenBox_coords (by linarith) (by linarith) hzV34
        right; rw [hvV_eq]; linarith
      · obtain ⟨a4, p4, v4, ha4, hp4, hr4_lo, hr4_hi, _, hF4⟩ := hS4_bd z4 hz4'
        rw [max_self] at ha4 hp4
        have hc4 := hcoord a4 p4 v4 (by linarith [(abs_le.mp ha4).1]) (by linarith [(abs_le.mp ha4).2])
          (by rw [sub_zero] at hp4; linarith) (by linarith)
        left; rw [hF4, hc4.1]; linarith [(abs_le.mp ha4).1]
    · obtain ⟨aV, _, _, haV_lo, _, _, _, _, haV_eq, _, _⟩ :=
        swMidJ2_torusOpenBox_coords (by linarith) (by linarith) hzV45
      left; rw [haV_eq]; linarith
    · obtain ⟨a5, p5, v5, hp5, ⟨ha5_lo, ha5_hi, hr5_lo, hr5_hi, hgt5⟩, hF5⟩ :=
        hS5_bd z5 ⟨hz5'.1, hz5'.2.1.le, hz5'.2.2⟩
      have hc5 := hcoord a5 p5 v5 (by linarith) (by linarith) (by rw [sub_zero] at hp5; linarith) (by linarith)
      left; rw [hF5, hc5.1]; linarith [hgt5 hz5']

end FarStaircase

/-! ## Section 3: Untwisted & Wide-Twisted Complete Torus Middle Connectors -/

section TorusStaircaseConnector

/-- **Complete Stage-1 Untwisted Torus Connector (`swMidJ2_torus_connector4D`)**:
Joins `S1..S5`, `S6..S8`, and compiled `ChildBWire_04A1B.childBWire_torus_topAdapter4D`
into ONE `Cdx25B2RegularAnnulus Euc4` for ANY `α_exit ∈ [5/2, π - 1/16)` and ANY `0 < δ_w ≤ δ_w_lim`. -/
theorem swMidJ2_torus_connector4D
    {τ φ s ε_s ε_t0 ε_t1 μ τ_m d σ δ_desc e_seam α_exit r_end δ_w_max : ℝ}
    (hp : S2BShellParams τ φ s ε_s ε_t0 ε_t1) (sgn : Bool)
    (hμ0 : 0 < μ) (hμ_le : μ ≤ ε_s)
    (hτm0 : 0 < τ_m) (hτm64 : τ_m ≤ 1 / 64)
    (hτ_lo : (3 / 4 : ℝ) * τ_m ≤ τ) (hτ_hi : |τ| ≤ 1 / 32)
    (hφ_hi : |φ| ≤ 1 / 64)
    (hd0 : 0 < d) (hd16 : d ≤ 1 / 16)
    (hσ0 : 0 < σ) (hσ1 : σ ≤ 1)
    (hδdesc0 : 0 < δ_desc) (hδdesc_le : δ_desc ≤ τ_m / 64)
    (hAng : ε_t1 * (1 + (5 / 4 : ℝ) * d) * (σ / 8) < δ_desc)
    (hPhi : σ / 8 < δ_desc)
    (hCos : (σ / 8) ^ 2 / 2 < d / 16)
    (he0 : 0 < e_seam) (he_hi : 4 * e_seam < μ / 8)
    (hα_lo : (5 / 2 : ℝ) ≤ α_exit) (hα_hi : α_exit < Real.pi - 1 / 16)
    (hr_lo : 1 + (3 / 2 : ℝ) * e_seam ≤ r_end) (hr_hi : r_end ≤ 1 + 2 * e_seam)
    (hδwmax0 : 0 < δ_w_max) :
    let R_bot : ℝ := 1 + (5 / 4 : ℝ) * d
    ∃ δ_w_lim : ℝ, 0 < δ_w_lim ∧ δ_w_lim ≤ δ_w_max ∧ δ_w_lim < δ_desc ∧ δ_w_lim ≤ e_seam / 8 ∧
      ∀ {δ_w : ℝ}, 0 < δ_w → δ_w ≤ δ_w_lim →
        ∃ T : Cdx25B2RegularAnnulus Euc4,
          (∀ q : attachingRegion,
            T.F (handleToEuc4 q.1) =
              s31cMerTubeChart4D false (euc2ProdToEuc4
                (WithLp.toLp 2 ![α_exit, 0] + δ_w • swMidJ2_seamFrameCLM sgn q.1.2.1,
                 r_end • q.1.1.1))) ∧
          (∀ q : attachingRegion,
            T.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
              s2bShellPinched false τ φ s ε_s ε_t0 ε_t1 sgn
                (torusThickMap (rotAngle2D ((1 / 8 : ℝ) * (σ • (q.1.2 : Euc 2)) 0) torusAntiE0)
                  q.1.1.1 ((1 + d) • rotAngle2D ((1 / 8 : ℝ) * (σ • (q.1.2 : Euc 2)) 1) torusAntiE0))) ∧
          (∀ z ∈ T.F '' cdx25B_annulus,
            z ∈ cdxUltra25_radialDescentBand τ φ δ_desc (1 + μ / 4) (1 + ε_s - ε_t0) ∨
            z ∈ cdx25B2_torusBox4D (τ_m / 2) (1 / 2) (1 / 8) (1 + μ / 8) (1 + μ / 4) ∨
            z ∈ cdx25B2_torusBox4D (1 / 4) 2 (1 / 8) (1 + e_seam / 2) (1 + μ / 4) ∨
            z ∈ cdx25B2_torusBox4D 2 (α_exit + δ_w) (2 * δ_w) (1 + e_seam / 2) r_end) ∧
          (∀ z ∈ T.F '' cdx25B_openAnnulus,
            (z ∈ cdxUltra25_radialDescentBand τ φ δ_desc (1 + μ / 4) (1 + ε_s - ε_t0) ∧
              ‖torusThickInvV z‖ < 1 + ε_s - (1 + d) * ε_t0) ∨
            z ∈ cdx25B2_torusBox4D (τ_m / 2) (1 / 2) (1 / 8) (1 + μ / 8) (1 + μ / 4) ∨
            z ∈ cdx25B2_torusBox4D (1 / 4) 2 (1 / 8) (1 + e_seam / 2) (1 + μ / 4) ∨
            z ∈ cdx25B2_torusBox4D 2 (α_exit + δ_w) (2 * δ_w) (1 + e_seam / 2) r_end ∨
            ∃ (u w : Euc 2) (R : ℝ), ‖u‖ = 1 ∧ ‖w‖ ≤ 1 ∧ 1 + d < R ∧ R ≤ R_bot ∧
              z = s2bShellPinched false τ φ s ε_s ε_t0 ε_t1 sgn
                (torusThickMap (rotAngle2D ((σ / 8) * w 0) torusAntiE0) u
                  (R • rotAngle2D ((σ / 8) * w 1) torusAntiE0))) := by
  intro R_bot
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hμ16 : μ ≤ 1 / 16 := hμ_le.trans (by linarith [hp.hεs_le])
  have hδdesc16 : δ_desc ≤ 1 / 16 := by linarith
  have hRbot_eq : 1 + (1 + (1 / 4 : ℝ)) * d = R_bot := by dsimp only [R_bot]; ring
  have hRbot_le : R_bot ≤ 2 := by dsimp only [R_bot]; linarith
  have hεt0_le : ε_t0 ≤ ε_s / 16 := by linarith [hp.hεt0_le, hp.hεt1_le]
  have hgap : 1 + μ / 2 < 1 + ε_s - ε_t0 * R_bot := by
    have hprod : ε_t0 * R_bot ≤ ε_s / 8 := by
      have h1 := mul_le_mul hεt0_le hRbot_le (by dsimp only [R_bot]; positivity) (by linarith [hp.hεs0])
      linarith
    linarith [hp.hεs0]
  let r_flat : ℝ := (1 + μ / 2 + (1 + ε_s - ε_t0 * R_bot)) / 2
  have hrflat_lo : 1 + μ / 2 < r_flat := by dsimp only [r_flat]; linarith
  have hrflat_hi : r_flat < 1 + ε_s - ε_t0 * R_bot := by dsimp only [r_flat]; linarith
  have hrflat_lt32 : r_flat < 3 / 2 := by
    have hnn : 0 ≤ ε_t0 * R_bot := by have := hp.hεt0_pos; dsimp only [R_bot]; positivity
    dsimp only [r_flat]; linarith [hp.hεs_le, hμ_le]
  have hrflat_lt_top : r_flat < 1 + ε_s - (1 + d) * ε_t0 := by
    have h1 : (1 + d) * ε_t0 < ε_t0 * R_bot := by dsimp only [R_bot]; nlinarith only [hp.hεt0_pos, hd0]
    linarith
  obtain ⟨δ_far_lim, hδfar0, hδfar_max, hδfar_e, hδfar_μ, hFar⟩ :=
    swMidJ2_farStaircase_4D sgn hμ0 hμ16 he0 he_hi hα_lo hα_hi hr_lo hr_hi hδwmax0
  let L_q3 : ℝ := min (μ / 64) (δ_desc / 4)
  have hLq3 : 0 < L_q3 := lt_min (by positivity) (by positivity)
  obtain ⟨Q₃⟩ := cdx25B2_exists_quarterTurnData hLq3
  let δ_w_lim : ℝ := min δ_far_lim (min (δ_desc / 4) (min (1 / (4 * Q₃.M_q)) (Q₃.α₁ / 4)))
  have hδlim0 : 0 < δ_w_lim := by
    have := Q₃.hMq; have := Q₃.hα1_pos
    exact lt_min hδfar0 (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  refine ⟨δ_w_lim, hδlim0, (min_le_left _ _).trans hδfar_max,
    ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by linarith),
    (min_le_left _ _).trans hδfar_e, ?_⟩
  intro δ_w hδw0 hδw_le
  have hδ_far : δ_w ≤ δ_far_lim := hδw_le.trans (min_le_left _ _)
  have hδ_μ : δ_w ≤ μ / 128 := hδ_far.trans hδfar_μ
  have hδ_desc : δ_w ≤ δ_desc / 4 := hδw_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_M3 : δ_w ≤ 1 / (4 * Q₃.M_q) :=
    hδw_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδ_a3 : δ_w ≤ Q₃.α₁ / 4 :=
    hδw_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hδw_desc : δ_w < δ_desc := by linarith
  let sgn_u : ℝ := -(childBWireSgnVal sgn)
  have hsgn_u : |sgn_u| = 1 := by dsimp only [sgn_u]; rw [abs_neg, childBWireSgnVal_abs]
  let r_horiz : ℝ := 1 + (3 / 16 : ℝ) * μ
  have hr_horiz_eq : r_horiz = 1 + (3 / 16 : ℝ) * μ := rfl
  have hL3_μ : L_q3 ≤ μ / 64 := min_le_left _ _
  have hL3_desc : L_q3 ≤ δ_desc / 4 := min_le_right _ _
  have hQ3_a := Q₃.hα1_pos; have hQ3_a_le := Q₃.hα1_le; have hQ3_r0 := Q₃.hr1_nonneg; have hQ3_r_le := Q₃.hr1_le
  have hmin0φ : -(1 / 64 : ℝ) ≤ min 0 φ := le_min (by norm_num) (abs_le.mp hφ_hi).1
  have hmax0φ : max 0 φ ≤ 1 / 64 := max_le (by norm_num) (abs_le.mp hφ_hi).2
  obtain ⟨α₅, A15, hα5_gt1, hα5_lt, hA15_in, hA15_out, hA15_ann, hA15_open⟩ := hFar hδw0 hδ_far
  let α₆ : ℝ := τ + Q₃.α₁
  let r₇ : ℝ := r_horiz + (Q₃.r₁ + 2 * δ_w)
  have hα6_eq : α₆ = τ + Q₃.α₁ := rfl
  have hr7_eq : r₇ = r_horiz + (Q₃.r₁ + 2 * δ_w) := rfl
  have hα6_lt : α₆ + δ_w < 1 / 2 := by linarith [(abs_le.mp hτ_hi).2]
  have hr7_lt : r₇ < 1 + μ / 4 := by linarith
  -- Build S6, S7, S8 (`doIso := false`!), and compiled `ChildBWire_04A1B.childBWire_torus_topAdapter4D`:
  obtain ⟨S6, hS6_in, hS6_out, hS6_bd⟩ :=
    cdx25B2_horiz_tube4D (α_start := α₅) (α_end := α₆) (ψ_start := 0) (ψ_end := φ)
      (r₀ := r_horiz) (δ_w := δ_w) (sgn_r := sgn_u) (by linarith) hδw0 hsgn_u
      (by linarith) (by linarith)
      (by simp only [abs_zero, max_eq_right (abs_nonneg φ)]; linarith)
      (by linarith) (by linarith)
  obtain ⟨S7, hS7_in, hS7_out, hS7_bd⟩ :=
    cdx25B2_corner_tube4D .leftToUp Q₃ (α_start := α₆) (ψ₀ := φ) (r_start := r_horiz)
      (δ_w := δ_w) (sgn_u := sgn_u) hδw0 hδ_M3 hsgn_u
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  obtain ⟨S8, hS8_in, hS8_out, hS8_bd⟩ :=
    cdx25B2_vert_tube4D 0 false (α₀ := τ) (ψ₀ := φ) (r_start := r₇) (r_end := r_flat)
      (δ_1 := δ_w) (δ_2 := δ_w) (sgn_α := sgn_u) (by linarith) hδw0 hδw0 hsgn_u
      (by rw [max_self]; linarith) (by rw [max_self]; linarith [(abs_le.mp hτ_hi).2])
      (by rw [max_self]; linarith) (by linarith) (by linarith)
  have hCos' : (σ / 8) ^ 2 / 2 < min (d / 4) ((1 / 4 : ℝ) * d / 4) := by
    rw [min_eq_right (by linarith)]; linarith
  obtain ⟨A_top, hTop_in, hTop_out, hTop_ann, hTop_open⟩ :=
    childBWire_torus_topAdapter4D (d_ex := 1 / 4) hp sgn hμ0
      (hτ_hi.trans (by norm_num)) (hφ_hi.trans (by norm_num)) hd0 hd16 hσ0 hσ1
      (by norm_num) le_rfl hδdesc0 hδdesc16 hδw0 hδw_desc hrflat_lo
      (by rw [hRbot_eq]; exact hrflat_hi) (by rw [hRbot_eq]; exact hAng) hPhi hCos'
  have hcoord : ∀ (α ψ : ℝ) (v : Euc 2), 0 < α → α < Real.pi → |ψ| ≤ 1 / 2 → ‖v‖ < 2 →
      Real.arccos (-(torusThickInvTheta (s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v)))) 0) = α ∧
      ‖torusThickInvV (s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v)))‖ = ‖v‖ :=
    fun _ _ _ h1 h2 h3 h4 => let hc := swMidJ2_merTube_coords h1 h2 h3 h4; ⟨hc.2.2.2.1, hc.2.2.2.2.2⟩
  -- Join A15 ++ S6 in V56:
  let V56 := swMidJ2_torusOpenBox (α₅ - δ_w / 2) (α₅ + δ_w / 2) (1 / 8) (1 + μ / 8) (1 + μ / 4)
  have hSep56 : Disjoint (A15.F '' cdx25B_openAnnulus) (S6.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]; rintro z hz1 ⟨z6, hz6, rfl⟩
    obtain ⟨a6, p6, v6, ha6_lo, ha6_hi, _, hp6_lo, hp6_hi, hr6_lo, hr6_hi, hF6⟩ := hS6_bd z6 hz6
    have hp6_abs : |p6| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hc6 := hcoord a6 p6 v6 (by linarith) (by linarith) hp6_abs (by linarith)
    rw [← hF6] at hc6
    rcases hA15_open _ hz1 with hα | hr
    · linarith [hc6.1]
    · linarith [hc6.2]
  have hSeam56 : ∀ q : attachingRegion, S6.F (handleToEuc4 q.1) ∈ V56 := fun q => by
    rw [hS6_in q]
    have hw0 : |q.1.2.1 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 0).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hw1 : |q.1.2.1 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 1).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hterm : |sgn_u * δ_w * q.1.2.1 1| ≤ δ_w := by
      rw [abs_mul, abs_mul, hsgn_u, one_mul, abs_of_pos hδw0]; exact mul_le_of_le_one_right hδw0.le hw1
    have hrn : ‖(r_horiz + sgn_u * δ_w * q.1.2.1 1) • q.1.1.1‖ = r_horiz + sgn_u * δ_w * q.1.2.1 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith [(abs_le.mp hterm).1]), mem_sphere_zero_iff_norm.mp q.2, mul_one]
    refine swMidJ2_merTube_mem_torusOpenBox (by linarith) (by linarith) (by norm_num) (by linarith)
      (by linarith) (by linarith) ?_ (by rw [hrn]; linarith [(abs_le.mp hterm).1])
      (by rw [hrn]; linarith [(abs_le.mp hterm).2])
    rw [zero_add, abs_mul, abs_of_pos hδw0]; linarith [mul_le_of_le_one_right hδw0.le hw0]
  obtain ⟨A16, hA16_in, hA16_out, hA16_ann, hA16_open⟩ :=
    cdx25B2_join_annuli A15 S6 (swMidJ2_torusOpenBox_isOpen _ _ _ _ _)
      (fun q => by rw [hA15_out q, hS6_in q]) hSep56 hSeam56
  -- Join A16 ++ S7 in V67:
  let V67 := swMidJ2_torusOpenBox (α₆ - δ_w / 2) (α₆ + δ_w / 2) (1 / 8) (1 + μ / 8) (r_horiz + 2 * δ_w)
  have hSep67 : Disjoint (A16.F '' cdx25B_openAnnulus) (S7.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]; rintro z hz1 ⟨z7, hz7, rfl⟩
    obtain ⟨a7, p7, v7, hp7, ⟨ha7_lo, ha7_hi, hr7_lo, hr7_hi, _⟩, hF7⟩ := hS7_bd z7 hz7
    have hp7_abs : |p7| ≤ 1 / 2 := by have := abs_add_le (p7 - φ) φ; rw [sub_add_cancel] at this; linarith
    have hc7 := hcoord a7 p7 v7 (by linarith) (by linarith) hp7_abs (by linarith)
    rw [← hF7] at hc7
    rcases hA16_open hz1 with (hz15 | hzV56) | ⟨z6, hz6', hEq⟩
    · linarith [(hA15_ann _ hz15).2.1, hc7.1]
    · obtain ⟨aV, _, _, haV_lo, _, _, _, _, haV_eq, _, _⟩ :=
        swMidJ2_torusOpenBox_coords (by linarith) (by linarith) hzV56
      linarith [haV_eq, hc7.1]
    · obtain ⟨a6, p6, v6, ha6_lo, ha6_hi, hgt6, hp6_lo, hp6_hi, hr6_lo, hr6_hi, hF6⟩ :=
        hS6_bd z6 ⟨hz6'.1, hz6'.2.1.le, hz6'.2.2⟩
      have hp6_abs : |p6| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hc6 := hcoord a6 p6 v6 (by linarith) (by linarith) hp6_abs (by linarith)
      rw [← hF6, hEq] at hc6; linarith [hgt6 hz6', hc6.1, hc7.1]
  have hSeam67 : ∀ q : attachingRegion, S7.F (handleToEuc4 q.1) ∈ V67 := fun q => by
    rw [hS7_in q]
    have hw0 : |q.1.2.1 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 0).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hw1 : |q.1.2.1 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 1).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hterm : |sgn_u * δ_w * q.1.2.1 1| ≤ δ_w := by
      rw [abs_mul, abs_mul, hsgn_u, one_mul, abs_of_pos hδw0]; exact mul_le_of_le_one_right hδw0.le hw1
    have hrn : ‖(r_horiz + sgn_u * δ_w * q.1.2.1 1) • q.1.1.1‖ = r_horiz + sgn_u * δ_w * q.1.2.1 1 := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith [(abs_le.mp hterm).1]), mem_sphere_zero_iff_norm.mp q.2, mul_one]
    have hψ_lt : |φ + δ_w * q.1.2.1 0| < 1 / 8 := by
      have h1 : |δ_w * q.1.2.1 0| ≤ δ_w := by rw [abs_mul, abs_of_pos hδw0]; exact mul_le_of_le_one_right hδw0.le hw0
      have := abs_add_le φ (δ_w * q.1.2.1 0); linarith
    refine swMidJ2_merTube_mem_torusOpenBox (by linarith) (by linarith) (by norm_num) (by linarith)
      (by linarith) (by linarith) hψ_lt (by rw [hrn]; linarith [(abs_le.mp hterm).1])
      (by rw [hrn]; linarith [(abs_le.mp hterm).2])
  obtain ⟨A17, hA17_in, hA17_out, hA17_ann, hA17_open⟩ :=
    cdx25B2_join_annuli A16 S7 (swMidJ2_torusOpenBox_isOpen _ _ _ _ _)
      (fun q => by rw [hA16_out q, hS6_out q, hS7_in q]) hSep67 hSeam67
  -- Join A17 ++ S8 in V78:
  let V78 := swMidJ2_torusOpenBox (τ - 2 * δ_w) (τ + 2 * δ_w) (1 / 8) (r₇ - δ_w) (1 + μ / 4)
  have hSep78 : Disjoint (A17.F '' cdx25B_openAnnulus) (S8.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]; rintro z hz1 ⟨z8, hz8, rfl⟩
    obtain ⟨a8, p8, v8, ha8, hp8, hr8_lo, hr8_hi, _, hF8⟩ := hS8_bd z8 hz8
    rw [max_self] at ha8 hp8
    have hp8_abs : |p8| ≤ 1 / 2 := by have := abs_add_le (p8 - φ) φ; rw [sub_add_cancel] at this; linarith
    have hc8 := hcoord a8 p8 v8 (by linarith [(abs_le.mp ha8).1]) (by linarith [(abs_le.mp ha8).2, (abs_le.mp hτ_hi).2])
      hp8_abs (by linarith)
    rw [← hF8] at hc8
    rcases hA17_open hz1 with (hz16 | hzV67) | ⟨z7, hz7', hEq⟩
    · rcases hA16_ann hz16 with (hz15 | hzV56) | ⟨z6, hz6', hEq⟩
      · linarith [(hA15_ann _ hz15).2.1, hc8.1, (abs_le.mp ha8).2, (abs_le.mp hτ_hi).2]
      · obtain ⟨aV, _, _, haV_lo, _, _, _, _, haV_eq, _, _⟩ :=
          swMidJ2_torusOpenBox_coords (by linarith) (by linarith) hzV56
        linarith [haV_eq, hc8.1, (abs_le.mp ha8).2, (abs_le.mp hτ_hi).2]
      · obtain ⟨a6, p6, v6, ha6_lo, ha6_hi, _, hp6_lo, hp6_hi, hr6_lo, hr6_hi, hF6⟩ := hS6_bd z6 hz6'
        have hp6_abs : |p6| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
        have hc6 := hcoord a6 p6 v6 (by linarith) (by linarith) hp6_abs (by linarith)
        rw [← hF6, hEq] at hc6; linarith [hc6.2, hc8.2]
    · obtain ⟨_, _, vV, _, _, _, _, hvV_hi, _, hvV_eq, _⟩ :=
        swMidJ2_torusOpenBox_coords (by linarith) (by linarith) hzV67
      linarith [hvV_eq, hc8.2]
    · obtain ⟨a7, p7, v7, hp7, ⟨ha7_lo, ha7_hi, hr7_lo, hr7_hi, hlt7⟩, hF7⟩ :=
        hS7_bd z7 ⟨hz7'.1, hz7'.2.1.le, hz7'.2.2⟩
      have hp7_abs : |p7| ≤ 1 / 2 := by have := abs_add_le (p7 - φ) φ; rw [sub_add_cancel] at this; linarith
      have hc7 := hcoord a7 p7 v7 (by linarith) (by linarith) hp7_abs (by linarith)
      rw [← hF7, hEq] at hc7; linarith [hlt7 hz7', hc7.2, hc8.2]
  have hSeam78 : ∀ q : attachingRegion, S8.F (handleToEuc4 q.1) ∈ V78 := fun q => by
    rw [hS8_in q]
    have hw0 : |q.1.2.1 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 0).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hw1 : |q.1.2.1 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 1).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hterm : |sgn_u * δ_w * q.1.2.1 1| ≤ δ_w := by
      rw [abs_mul, abs_mul, hsgn_u, one_mul, abs_of_pos hδw0]; exact mul_le_of_le_one_right hδw0.le hw1
    have hrn : ‖r₇ • q.1.1.1‖ = r₇ := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith), mem_sphere_zero_iff_norm.mp q.2, mul_one]
    have hψ_lt : |φ + δ_w * q.1.2.1 0| < 1 / 8 := by
      have h1 : |δ_w * q.1.2.1 0| ≤ δ_w := by rw [abs_mul, abs_of_pos hδw0]; exact mul_le_of_le_one_right hδw0.le hw0
      have := abs_add_le φ (δ_w * q.1.2.1 0); linarith
    refine swMidJ2_merTube_mem_torusOpenBox (by linarith) (by linarith [(abs_le.mp hτ_hi).2])
      (by norm_num) (by linarith) (by linarith [(abs_le.mp hterm).1]) (by linarith [(abs_le.mp hterm).2])
      hψ_lt (by rw [hrn]; linarith) (by rw [hrn]; exact hr7_lt)
  obtain ⟨A_st, hSt_in, hSt_out, hSt_ann, hSt_open⟩ :=
    cdx25B2_join_annuli A17 S8 (swMidJ2_torusOpenBox_isOpen _ _ _ _ _)
      (fun q => by
        rw [hA17_out q, hS7_out q, hS8_in q]
        dsimp only [α₆, r₇]
        refine congrArg (s31cMerTubeChart4D false ∘ euc2ProdToEuc4) (Prod.ext ?_ rfl)
        ext i; fin_cases i
        · change (τ + Q₃.α₁) - Q₃.α₁ + sgn_u * δ_w * q.1.2.1 1 = τ + sgn_u * δ_w * q.1.2.1 1; ring
        · rfl) hSep78 hSeam78
  -- Classify `A17`:
  have hA17_class : ∀ z ∈ A17.F '' cdx25B_annulus,
      (z ∈ cdx25B2_torusBox4D (τ_m / 2) (1 / 2) (1 / 8) (1 + μ / 8) (1 + μ / 4) ∨
       z ∈ cdx25B2_torusBox4D (1 / 4) 2 (1 / 8) (1 + e_seam / 2) (1 + μ / 4) ∨
       z ∈ cdx25B2_torusBox4D 2 (α_exit + δ_w) (2 * δ_w) (1 + e_seam / 2) r_end) ∧
      ‖torusThickInvV z‖ ≤ 1 + μ / 4 := by
    intro z hz
    rcases hA17_ann hz with (hz16 | hzV67) | ⟨z7, hz7', rfl⟩
    · rcases hA16_ann hz16 with (hz15 | hzV56) | ⟨z6, hz6', rfl⟩
      · obtain ⟨hbox, _, hrv⟩ := hA15_ann z hz15
        exact ⟨hbox.elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr), hrv⟩
      · obtain ⟨aV, pV, vV, ha1, ha2, hpV, hr1, hr2, _, hv_eq, hEq⟩ :=
          swMidJ2_torusOpenBox_coords (by linarith) (by linarith) hzV56
        refine ⟨Or.inr (Or.inl ?_), by rw [hv_eq]; exact hr2.le⟩
        rw [hEq]
        exact swMidJ2_mem_torusBox4D_of_merTube (by linarith) (by linarith) hpV.le (by linarith) hr2.le
      · obtain ⟨a6, p6, v6, ha6_lo, ha6_hi, _, hp6_lo, hp6_hi, hr6_lo, hr6_hi, hF6⟩ := hS6_bd z6 hz6'
        have hp6_abs : |p6| ≤ 1 / 8 := abs_le.mpr ⟨by linarith, by linarith⟩
        have hc6 := hcoord a6 p6 v6 (by linarith) (by linarith) (by linarith) (by linarith)
        rw [hF6]
        refine ⟨?_, by rw [hc6.2]; linarith⟩
        by_cases hhalf : a6 ≤ 1 / 2
        · exact Or.inl (swMidJ2_mem_torusBox4D_of_merTube (by linarith) hhalf hp6_abs (by linarith) (by linarith))
        · exact Or.inr (Or.inl (swMidJ2_mem_torusBox4D_of_merTube (by linarith) (by linarith) hp6_abs (by linarith) (by linarith)))
    · obtain ⟨aV, pV, vV, ha1, ha2, hpV, hr1, hr2, _, hv_eq, hEq⟩ :=
        swMidJ2_torusOpenBox_coords (by linarith) (by linarith) hzV67
      refine ⟨Or.inl ?_, by rw [hv_eq]; linarith⟩
      rw [hEq]
      exact swMidJ2_mem_torusBox4D_of_merTube (by linarith) (by linarith) hpV.le hr1.le (by linarith)
    · obtain ⟨a7, p7, v7, hp7, ⟨ha7_lo, ha7_hi, hr7_lo, hr7_hi, _⟩, hF7⟩ := hS7_bd z7 hz7'
      have hp7_abs : |p7| ≤ 1 / 8 := by have := abs_add_le (p7 - φ) φ; rw [sub_add_cancel] at this; linarith
      have hc7 := hcoord a7 p7 v7 (by linarith) (by linarith) (by linarith) (by linarith)
      rw [hF7]
      exact ⟨Or.inl (swMidJ2_mem_torusBox4D_of_merTube (by linarith) (by linarith) hp7_abs (by linarith) (by linarith)),
        by rw [hc7.2]; linarith⟩
  -- Join `A_st ++ A_top` inside `V_join`:
  let V_join : Set Euc4 := childBWire_descentOpenBox τ φ δ_desc (1 + μ / 4) (1 + ε_s - (1 + d) * ε_t0)
  have hSep_top : Disjoint (A_st.F '' cdx25B_openAnnulus) (A_top.F '' cdx25B_annulus) := by
    rw [Set.disjoint_left]; intro z hz1 hz2
    have htop := (hTop_ann z hz2).2
    rcases hSt_open hz1 with (hz17 | hzV78) | ⟨z8, hz8', rfl⟩
    · linarith [(hA17_class z hz17).2]
    · obtain ⟨_, _, _, _, _, _, _, hr2, _, hv_eq, _⟩ :=
        swMidJ2_torusOpenBox_coords (by linarith) (by linarith [(abs_le.mp hτ_hi).2]) hzV78
      linarith [hv_eq]
    · obtain ⟨a8, p8, v8, ha8, hp8, hr8_lo, hr8_hi, hlt8, hF8⟩ := hS8_bd z8 ⟨hz8'.1, hz8'.2.1.le, hz8'.2.2⟩
      rw [max_self] at ha8 hp8
      have hp8_abs : |p8| ≤ 1 / 2 := by have := abs_add_le (p8 - φ) φ; rw [sub_add_cancel] at this; linarith
      have hc8 := hcoord a8 p8 v8 (by linarith [(abs_le.mp ha8).1]) (by linarith [(abs_le.mp ha8).2, (abs_le.mp hτ_hi).2])
        hp8_abs (by linarith)
      rw [hF8] at htop; rw [hc8.2] at htop; linarith [hlt8 hz8']
  have hSeam_top : ∀ q : attachingRegion, A_top.F (handleToEuc4 q.1) ∈ V_join := fun q => by
    rw [hTop_in q]
    have hw0_abs : |q.1.2.1 0| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 (0 : Fin 2)).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hw1_abs : |q.1.2.1 1| ≤ 1 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 (1 : Fin 2)).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hα_lt : |(τ - childBWireSgnVal sgn * δ_w * q.1.2.1 1) - τ| < δ_desc := by
      rw [sub_sub_cancel_left, abs_neg, abs_mul, abs_mul, childBWireSgnVal_abs, one_mul, abs_of_pos hδw0]
      exact (mul_le_of_le_one_right hδw0.le hw1_abs).trans_lt hδw_desc
    have hψ_lt : |(φ + δ_w * q.1.2.1 0) - φ| < δ_desc := by
      rw [add_sub_cancel_left, abs_mul, abs_of_pos hδw0]
      exact (mul_le_of_le_one_right hδw0.le hw0_abs).trans_lt hδw_desc
    have hα_abs : |τ - childBWireSgnVal sgn * δ_w * q.1.2.1 1| ≤ 1 / 2 := by
      have := abs_add_le ((τ - childBWireSgnVal sgn * δ_w * q.1.2.1 1) - τ) τ
      rw [sub_add_cancel] at this; linarith
    have hψ_abs : |φ + δ_w * q.1.2.1 0| ≤ 1 / 2 := by
      have := abs_add_le ((φ + δ_w * q.1.2.1 0) - φ) φ
      rw [sub_add_cancel] at this; linarith
    have htop2 : 1 + ε_s - (1 + d) * ε_t0 ≤ 2 := by nlinarith only [hp.hεs_le, hp.hεt0_pos, hd0]
    exact childBWire_merTubeChart4D_mem_descentOpenBox (mem_sphere_zero_iff_norm.mp q.2)
      hα_abs hψ_abs hα_lt hψ_lt (by linarith) (by linarith) hrflat_lt_top htop2
  have hMatch_top : ∀ q : attachingRegion,
      A_st.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = A_top.F (handleToEuc4 q.1) := fun q => by
    rw [hSt_out q, hS8_out q, hTop_in q]
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine congrArg (s31cMerTubeChart4D false ∘ euc2ProdToEuc4) (Prod.ext ?_ rfl)
    ext i; fin_cases i
    · change τ + -(childBWireSgnVal sgn) * δ_w * q.1.2.1 1 = τ - childBWireSgnVal sgn * δ_w * q.1.2.1 1; ring
    · rfl
  obtain ⟨T, hTin, hTout, hTann, hTopen⟩ :=
    cdx25B2_join_annuli A_st A_top (childBWire_descentOpenBox_isOpen _ _ _ _ _) hMatch_top hSep_top hSeam_top
  have hBand_mono : ∀ {a' b' : ℝ}, 1 + μ / 4 ≤ a' → b' ≤ 1 + ε_s - ε_t0 →
      cdxUltra25_radialDescentBand τ φ δ_desc a' b' ⊆
        cdxUltra25_radialDescentBand τ φ δ_desc (1 + μ / 4) (1 + ε_s - ε_t0) :=
    fun ha hb z ⟨α, ψ, v, h1, h2, h3, h4, h5⟩ => ⟨α, ψ, v, h1, h2, ha.trans h3, h4.trans hb, h5⟩
  have hTop_lt_sh : 1 + ε_s - (1 + d) * ε_t0 ≤ 1 + ε_s - ε_t0 := by nlinarith only [hp.hεt0_pos, hd0]
  have hSt_class : ∀ z ∈ A_st.F '' cdx25B_annulus,
      (z ∈ cdxUltra25_radialDescentBand τ φ δ_desc (1 + μ / 4) (1 + ε_s - ε_t0) ∧
        ‖torusThickInvV z‖ < 1 + ε_s - (1 + d) * ε_t0) ∨
      z ∈ cdx25B2_torusBox4D (τ_m / 2) (1 / 2) (1 / 8) (1 + μ / 8) (1 + μ / 4) ∨
      z ∈ cdx25B2_torusBox4D (1 / 4) 2 (1 / 8) (1 + e_seam / 2) (1 + μ / 4) ∨
      z ∈ cdx25B2_torusBox4D 2 (α_exit + δ_w) (2 * δ_w) (1 + e_seam / 2) r_end := by
    intro z hz
    rcases hSt_ann hz with (hz17 | hzV78) | ⟨z8, hz8', rfl⟩
    · exact Or.inr (hA17_class z hz17).1
    · obtain ⟨aV, pV, vV, ha1, ha2, hpV, hr1, hr2, _, _, hEq⟩ :=
        swMidJ2_torusOpenBox_coords (by linarith) (by linarith [(abs_le.mp hτ_hi).2]) hzV78
      rw [hEq]
      exact Or.inr (Or.inl (swMidJ2_mem_torusBox4D_of_merTube
        (by linarith) (by linarith [(abs_le.mp hτ_hi).2]) hpV.le (by linarith) hr2.le))
    · obtain ⟨a8, p8, v8, ha8, hp8, hr8_lo, hr8_hi, _, hF8⟩ := hS8_bd z8 hz8'
      rw [max_self] at ha8 hp8; rw [hF8]
      by_cases hr : 1 + μ / 4 ≤ ‖v8‖
      · left
        have hp8_abs : |p8| ≤ 1 / 2 := by have := abs_add_le (p8 - φ) φ; rw [sub_add_cancel] at this; linarith
        have hc8 := hcoord a8 p8 v8 (by linarith [(abs_le.mp ha8).1]) (by linarith [(abs_le.mp ha8).2, (abs_le.mp hτ_hi).2])
          hp8_abs (by linarith)
        have hRbot_ge1 : ε_t0 ≤ ε_t0 * R_bot := by dsimp only [R_bot]; nlinarith only [hp.hεt0_pos, hd0]
        exact ⟨⟨a8, p8, v8, by linarith, by linarith, hr, by linarith, by rw [s31cMerTubeChart4D_apply]; rfl⟩,
          by rw [hc8.2]; linarith⟩
      · have hp8_abs : |p8| ≤ 1 / 8 := by have := abs_add_le (p8 - φ) φ; rw [sub_add_cancel] at this; linarith
        exact Or.inr (Or.inl (swMidJ2_mem_torusBox4D_of_merTube
          (by linarith [(abs_le.mp ha8).1]) (by linarith [(abs_le.mp ha8).2, (abs_le.mp hτ_hi).2])
          hp8_abs (by linarith) (by linarith)))
  refine ⟨T, fun q => (hTin q).trans ((hSt_in q).trans ((hA17_in q).trans ((hA16_in q).trans (hA15_in q)))),
    fun q => (hTout q).trans (hTop_out q), ?_, ?_⟩
  · intro z hz
    rcases hTann hz with (hzSt | hzV) | hzTop
    · rcases hSt_class z hzSt with ⟨h1, _⟩ | h2 | h3 | h4
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl h3))
      · exact Or.inr (Or.inr (Or.inr h4))
    · exact Or.inl (hBand_mono le_rfl hTop_lt_sh (childBWire_descentOpenBox_subset hzV).1)
    · exact Or.inl (hBand_mono (by linarith) le_rfl (hTop_ann z hzTop).1)
  · intro z hz
    rcases hTopen hz with (hzSt | hzV) | hzTop
    · rcases hSt_class z hzSt with h1 | h2 | h3 | h4
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl h3))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
    · left
      obtain ⟨hb, _, hhi⟩ := childBWire_descentOpenBox_subset hzV
      exact ⟨hBand_mono le_rfl hTop_lt_sh hb, hhi⟩
    · rcases hTop_open z hzTop with hlt | hpol
      · have hzTop_ann : z ∈ A_top.F '' cdx25B_annulus := by
          rcases hzTop with ⟨x, hx, rfl⟩
          exact ⟨x, ⟨hx.1, hx.2.1.le, hx.2.2⟩, rfl⟩
        exact Or.inl ⟨hBand_mono (by linarith) le_rfl (hTop_ann z hzTop_ann).1, hlt⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (by rw [hRbot_eq] at hpol; exact hpol))))

/-- **Complete Wide-Twisted Stage-1 Torus Middle Connector (`swMidJ2_wide_torus_connector4D`)**:
Post-composes `swMidJ2_torus_connector4D` with `cdxUltra25_radialTaperTwist (π/2 + 1/8) (1 + μ/4) (1 + μ/2)`
via `cdx25B2_postcomp_regular`, keeping the bottom seam & all three low-radius torus boxes **fixed pointwise**
while matching `cdxUltra25_widePinchedA` (i.e. `cdx25p1_nativeExit`) at the top boundary and collar. -/
theorem swMidJ2_wide_torus_connector4D
    {τ φ s ε_s ε_t0 ε_t1 μ τ_m d σ δ_desc e_seam α_exit r_end δ_w_max : ℝ}
    (hp : S2BShellParams τ φ s ε_s ε_t0 ε_t1) (sgn : Bool)
    (hμ0 : 0 < μ) (hμ_le : μ ≤ ε_s)
    (hτm0 : 0 < τ_m) (hτm64 : τ_m ≤ 1 / 64)
    (hτ_lo : (3 / 4 : ℝ) * τ_m ≤ τ) (hτ_hi : |τ| ≤ 1 / 32)
    (hφ_hi : |φ| ≤ 1 / 64)
    (hd0 : 0 < d) (hd16 : d ≤ 1 / 16)
    (hσ0 : 0 < σ) (hσ1 : σ ≤ 1)
    (hδdesc0 : 0 < δ_desc) (hδdesc_le : δ_desc ≤ τ_m / 64)
    (hAng : ε_t1 * (1 + (5 / 4 : ℝ) * d) * (σ / 8) < δ_desc)
    (hPhi : σ / 8 < δ_desc)
    (hCos : (σ / 8) ^ 2 / 2 < d / 16)
    (he0 : 0 < e_seam) (he_hi : 4 * e_seam < μ / 8)
    (hα_lo : (5 / 2 : ℝ) ≤ α_exit) (hα_hi : α_exit < Real.pi - 1 / 16)
    (hr_lo : 1 + (3 / 2 : ℝ) * e_seam ≤ r_end) (hr_hi : r_end ≤ 1 + 2 * e_seam)
    (hδwmax0 : 0 < δ_w_max) :
    let R_bot : ℝ := 1 + (5 / 4 : ℝ) * d
    let tw : Euc4 → Euc4 := cdxUltra25_radialTaperTwist (Real.pi / 2 + 1 / 8) (1 + μ / 4) (1 + μ / 2)
    ∃ δ_w_lim : ℝ, 0 < δ_w_lim ∧ δ_w_lim ≤ δ_w_max ∧ δ_w_lim < δ_desc ∧ δ_w_lim ≤ e_seam / 8 ∧
      ∀ {δ_w : ℝ}, 0 < δ_w → δ_w ≤ δ_w_lim →
        ∃ T_tw : Cdx25B2RegularAnnulus Euc4,
          (∀ q : attachingRegion,
            T_tw.F (handleToEuc4 q.1) =
              s31cMerTubeChart4D false (euc2ProdToEuc4
                (WithLp.toLp 2 ![α_exit, 0] + δ_w • swMidJ2_seamFrameCLM sgn q.1.2.1,
                 r_end • q.1.1.1))) ∧
          (∀ q : attachingRegion,
            T_tw.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
              cdxUltra25_widePinchedA τ φ s ε_s ε_t0 ε_t1 sgn
                (torusThickMap (rotAngle2D ((1 / 8 : ℝ) * (σ • (q.1.2 : Euc 2)) 0) torusAntiE0)
                  q.1.1.1 ((1 + d) • rotAngle2D ((1 / 8 : ℝ) * (σ • (q.1.2 : Euc 2)) 1) torusAntiE0))) ∧
          (∀ z ∈ T_tw.F '' cdx25B_annulus,
            z ∈ tw '' cdxUltra25_radialDescentBand τ φ δ_desc (1 + μ / 4) (1 + ε_s - ε_t0) ∨
            z ∈ cdx25B2_torusBox4D (τ_m / 2) (1 / 2) (1 / 8) (1 + μ / 8) (1 + μ / 4) ∨
            z ∈ cdx25B2_torusBox4D (1 / 4) 2 (1 / 8) (1 + e_seam / 2) (1 + μ / 4) ∨
            z ∈ cdx25B2_torusBox4D 2 (α_exit + δ_w) (2 * δ_w) (1 + e_seam / 2) r_end) ∧
          (∀ z ∈ T_tw.F '' cdx25B_openAnnulus,
            z ∈ tw '' cdxUltra25_radialDescentBand τ φ δ_desc (1 + μ / 4) (1 + ε_s - (1 + d) * ε_t0) ∨
            z ∈ cdx25B2_torusBox4D (τ_m / 2) (1 / 2) (1 / 8) (1 + μ / 8) (1 + μ / 4) ∨
            z ∈ cdx25B2_torusBox4D (1 / 4) 2 (1 / 8) (1 + e_seam / 2) (1 + μ / 4) ∨
            z ∈ cdx25B2_torusBox4D 2 (α_exit + δ_w) (2 * δ_w) (1 + e_seam / 2) r_end ∨
            ∃ (u w : Euc 2) (R : ℝ), ‖u‖ = 1 ∧ ‖w‖ ≤ 1 ∧ 1 + d < R ∧ R ≤ R_bot ∧
              z = cdxUltra25_widePinchedA τ φ s ε_s ε_t0 ε_t1 sgn
                (torusThickMap (rotAngle2D ((σ / 8) * w 0) torusAntiE0) u
                  (R • rotAngle2D ((σ / 8) * w 1) torusAntiE0))) := by
  intro R_bot tw
  have hμ16 : μ ≤ 1 / 16 := hμ_le.trans (by linarith [hp.hεs_le])
  have hRbot_le : R_bot ≤ 2 := by dsimp only [R_bot]; linarith
  have hεt0_le : ε_t0 ≤ ε_s / 16 := by linarith [hp.hεt0_le, hp.hεt1_le]
  have hprod : ε_t0 * R_bot ≤ ε_s / 8 := by
    have h1 := mul_le_mul hεt0_le hRbot_le (by dsimp only [R_bot]; positivity) (by linarith [hp.hεs0])
    linarith
  have hgap : 1 + μ / 2 < 1 + ε_s - ε_t0 * R_bot := by linarith [hp.hεs0]
  have hlo0 : (0 : ℝ) ≤ 1 + μ / 4 := by linarith
  have hlohi : (1 + μ / 4 : ℝ) < 1 + μ / 2 := by linarith
  have hsh_hi : ∀ {u : Euc 2} {R θ₀ θ₁ : ℝ}, ‖u‖ = 1 → 0 ≤ R → R ≤ R_bot →
      1 + μ / 2 ≤ ‖torusThickInvV (s2bShellPinched false τ φ s ε_s ε_t0 ε_t1 sgn
        (torusThickMap (rotAngle2D θ₀ torusAntiE0) u (R • rotAngle2D θ₁ torusAntiE0)))‖ := by
    intro u R θ₀ θ₁ hu hR0 hRle
    rw [childBWire_shellPinched_exit_eq τ φ s ε_s ε_t0 ε_t1 sgn hu hR0 (by dsimp only [R_bot] at hRle; linarith)]
    have hiso : ‖s31cCircleIso false s 1 u‖ = 1 := (s31cCircleIso_norm false s 1 u).trans hu
    have hrad_ge : 1 + μ / 2 ≤ 1 + ε_s - ε_t0 * R * Real.cos θ₁ := by
      have h1 : R * Real.cos θ₁ ≤ R_bot := by nlinarith only [Real.cos_le_one θ₁, hR0, hRle]
      have h2 : ε_t0 * R * Real.cos θ₁ ≤ ε_t0 * R_bot := by nlinarith only [h1, hp.hεt0_pos]
      linarith
    have hrad_lt2 : 1 + ε_s - ε_t0 * R * Real.cos θ₁ < 2 := by
      have h1 : -R_bot ≤ R * Real.cos θ₁ := by nlinarith only [Real.neg_one_le_cos θ₁, hR0, hRle]
      have h2 : -(ε_t0 * R_bot) ≤ ε_t0 * R * Real.cos θ₁ := by nlinarith only [h1, hp.hεt0_pos]
      linarith [hp.hεs_le]
    have hv_norm : ‖(1 + ε_s - ε_t0 * R * Real.cos θ₁) • s31cCircleIso false s 1 u‖ =
        1 + ε_s - ε_t0 * R * Real.cos θ₁ := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith), hiso, mul_one]
    rw [s31cMerTubeChart4D_apply]
    change 1 + μ / 2 ≤ ‖torusThickInvV (torusThickMap
      (rotAngle2D (τ - childBWireSgnVal sgn * ε_t1 * R * Real.sin θ₁) torusAntiE0)
      (rotAngle2D (φ + θ₀) torusBaseE0)
      ((1 + ε_s - ε_t0 * R * Real.cos θ₁) • s31cCircleIso false s 1 u))‖
    rw [(swMidJ2_torusMap_openDom_and_norm
      (τ - childBWireSgnVal sgn * ε_t1 * R * Real.sin θ₁) (φ + θ₀) (by rw [hv_norm]; exact hrad_lt2)).2, hv_norm]
    exact hrad_ge
  obtain ⟨δ_w_lim, hδlim0, hδmax, hδdesc, hδe, hRaw⟩ :=
    swMidJ2_torus_connector4D hp sgn hμ0 hμ_le hτm0 hτm64 hτ_lo hτ_hi hφ_hi hd0 hd16
      hσ0 hσ1 hδdesc0 hδdesc_le hAng hPhi hCos he0 he_hi hα_lo hα_hi hr_lo hr_hi hδwmax0
  refine ⟨δ_w_lim, hδlim0, hδmax, hδdesc, hδe, ?_⟩
  intro δ_w hδw0 hδw_le
  obtain ⟨T, hTin, hTout, hTann, hTopen⟩ := hRaw hδw0 hδw_le
  have hBox_dom_id : ∀ {α_lo α_hi ψ_lim r_lo r_hi : ℝ} {z : Euc4},
      r_hi ≤ 1 + μ / 4 → z ∈ cdx25B2_torusBox4D α_lo α_hi ψ_lim r_lo r_hi →
      z ∈ torusThickOpenDom ∧ tw z = z := by
    intro α_lo α_hi ψ_lim r_lo r_hi z hrhi hz
    rw [cdx25B2_torusBox4D_mem_iff] at hz
    rcases hz with ⟨α, ψ, v, _, _, _, _, hvr, rfl⟩
    have hI := swMidJ2_torusMap_openDom_and_norm α ψ (by linarith : ‖v‖ < 2)
    exact ⟨hI.1, cdxUltra25_radialTaperTwist_eq_id _ hlo0 hlohi (by rw [hI.2]; linarith)⟩
  have hSub_dom : T.F '' cdx25B_annulus ⊆ torusThickOpenDom := by
    intro z hz
    rcases hTann z hz with hband | h1 | h2 | h3
    · rcases hband with ⟨α, ψ, v, _, _, _, hrhi, rfl⟩
      exact (swMidJ2_torusMap_openDom_and_norm α ψ
        (by linarith [hp.hεs_le, hp.hεt0_pos] : ‖v‖ < 2)).1
    · exact (hBox_dom_id le_rfl h1).1
    · exact (hBox_dom_id le_rfl h2).1
    · exact (hBox_dom_id (by linarith) h3).1
  let T_tw : Cdx25B2RegularAnnulus Euc4 :=
    cdx25B2_postcomp_regular T isOpen_torusThickOpenDom
      (contMDiffOn_iff_contDiffOn.mpr
        (cdxUltra25_radialTaperTwist_smooth (Real.pi / 2 + 1 / 8) (1 + μ / 4) (1 + μ / 2)))
      (fun p hp_dom => by
        simpa [chartAt, Function.comp_def] using
          cdxUltra25_radialTaperTwist_bijective_fderiv (Real.pi / 2 + 1 / 8) (1 + μ / 4) (1 + μ / 2) hp_dom)
      (cdxUltra25_radialTaperTwist_leftInverse (Real.pi / 2 + 1 / 8) (1 + μ / 4) (1 + μ / 2)).injective.injOn
      hSub_dom
  refine ⟨T_tw, ?_, ?_, ?_, ?_⟩
  · intro q
    change tw (T.F (handleToEuc4 q.1)) = _
    rw [hTin q]
    have hvec : WithLp.toLp 2 ![α_exit, 0] + δ_w • swMidJ2_seamFrameCLM sgn q.1.2.1 =
        WithLp.toLp 2 ![α_exit + δ_w * (childBWireSgnVal sgn * q.1.2.1 1), 0 + δ_w * q.1.2.1 0] := by
      ext i; fin_cases i <;> simp [swMidJ2_seamFrameCLM_apply]
    rw [hvec, s31cMerTubeChart4D_apply]
    have hrn : ‖r_end • q.1.1.1‖ = r_end := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith), mem_sphere_zero_iff_norm.mp q.2, mul_one]
    refine cdxUltra25_radialTaperTwist_eq_id _ hlo0 hlohi ?_
    change ‖torusThickInvV (torusThickMap
      (rotAngle2D (α_exit + δ_w * (childBWireSgnVal sgn * q.1.2.1 1)) torusAntiE0)
      (rotAngle2D (0 + δ_w * q.1.2.1 0) torusBaseE0) (r_end • q.1.1.1))‖ ≤ 1 + μ / 4
    rw [(swMidJ2_torusMap_openDom_and_norm
      (α_exit + δ_w * (childBWireSgnVal sgn * q.1.2.1 1)) (0 + δ_w * q.1.2.1 0)
      (by rw [hrn]; linarith : ‖r_end • q.1.1.1‖ < 2)).2, hrn]
    linarith
  · intro q
    change tw (T.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1))) = _
    rw [hTout q]
    exact cdxUltra25_radialTaperTwist_eq_wide _ hlo0 hlohi
      (hsh_hi (mem_sphere_zero_iff_norm.mp q.2) (by linarith) (by dsimp only [R_bot]; linarith))
  · rintro _ ⟨x, hx, rfl⟩
    have hF : T_tw.F x = tw (T.F x) := rfl
    rw [hF]
    rcases hTann (T.F x) ⟨x, hx, rfl⟩ with hband | h1 | h2 | h3
    · exact Or.inl ⟨T.F x, hband, rfl⟩
    · rw [(hBox_dom_id le_rfl h1).2]; exact Or.inr (Or.inl h1)
    · rw [(hBox_dom_id le_rfl h2).2]; exact Or.inr (Or.inr (Or.inl h2))
    · rw [(hBox_dom_id (by linarith) h3).2]; exact Or.inr (Or.inr (Or.inr h3))
  · rintro _ ⟨x, hx, rfl⟩
    have hF : T_tw.F x = tw (T.F x) := rfl
    rw [hF]
    rcases hTopen (T.F x) ⟨x, hx, rfl⟩ with ⟨hband, hlt⟩ | h1 | h2 | h3 | ⟨u, w, R, hu, hw, hRlo, hRhi, hEq⟩
    · rcases hband with ⟨α, ψ, v, h1, h2, h3, h4, hT_eq⟩
      have hI := (swMidJ2_torusMap_openDom_and_norm α ψ
        (by linarith [hp.hεs_le, hp.hεt0_pos] : ‖v‖ < 2)).2
      rw [hT_eq, hI] at hlt
      exact Or.inl ⟨T.F x, ⟨α, ψ, v, h1, h2, h3, hlt.le, hT_eq⟩, rfl⟩
    · rw [(hBox_dom_id le_rfl h1).2]; exact Or.inr (Or.inl h1)
    · rw [(hBox_dom_id le_rfl h2).2]; exact Or.inr (Or.inr (Or.inl h2))
    · rw [(hBox_dom_id (by linarith) h3).2]; exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
    · rw [hEq]
      refine Or.inr (Or.inr (Or.inr (Or.inr ⟨u, w, R, hu, hw, hRlo, hRhi, ?_⟩)))
      exact cdxUltra25_radialTaperTwist_eq_wide _ hlo0 hlohi (hsh_hi hu (by linarith) hRhi)

end TorusStaircaseConnector

#print axioms Poincare4DModern.Core.swMidJ2_torusOpenBox_isOpen
#print axioms Poincare4DModern.Core.swMidJ2_seamFrameCLM_bijective
#print axioms Poincare4DModern.Core.swMidJ2_farStaircase_4D
#print axioms Poincare4DModern.Core.swMidJ2_torus_connector4D
#print axioms Poincare4DModern.Core.swMidJ2_wide_torus_connector4D

end Poincare4DModern.Core
