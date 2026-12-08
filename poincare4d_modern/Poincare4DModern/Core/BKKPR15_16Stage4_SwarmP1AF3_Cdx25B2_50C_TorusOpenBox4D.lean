import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_50A1_Torus3DStraightTubes4D

/-! Open coordinate boxes and coordinate-uniqueness lemmas in `s31cMerTubeChart4D false`
coordinates (`Cdx25B2_50C_TorusOpenBox4D`), shared by lower and upper torus leg assemblies (`51A`, `51B`). -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-- Continuous meridian angle `α ∈ [0, π]` extracted on `torusThickOpenDom`. -/
def cdx25B2_torusAlpha (y : Euc4) : ℝ := Real.arccos (-(torusThickInvTheta y) 0)

/-- Continuous longitude angle `ψ ∈ [-π/2, π/2]` extracted on `torusThickOpenDom`. -/
def cdx25B2_torusPsi (y : Euc4) : ℝ := Real.arcsin ((torusThickInvPhi y) 1)

/-- Continuous normal radius `‖v‖` extracted on `torusThickOpenDom`. -/
def cdx25B2_torusRad (y : Euc4) : ℝ := ‖torusThickInvV y‖

/-- Open 4D coordinate box in `s31cMerTubeChart4D false` coordinates. -/
def cdx25B2_torusOpenBox (α_lo α_hi ψ_lo ψ_hi r_lo r_hi : ℝ) : Set Euc4 :=
  torusThickOpenDom ∩ {y : Euc4 |
    (torusThickInvTheta y) 1 < 0 ∧ 0 < (torusThickInvPhi y) 0 ∧
    α_lo < cdx25B2_torusAlpha y ∧ cdx25B2_torusAlpha y < α_hi ∧
    ψ_lo < cdx25B2_torusPsi y ∧ cdx25B2_torusPsi y < ψ_hi ∧
    r_lo < cdx25B2_torusRad y ∧ cdx25B2_torusRad y < r_hi}

lemma cdx25B2_torusOpenBox_isOpen (α_lo α_hi ψ_lo ψ_hi r_lo r_hi : ℝ) :
    IsOpen (cdx25B2_torusOpenBox α_lo α_hi ψ_lo ψ_hi r_lo r_hi) := by
  have hθ_c : ContinuousOn torusThickInvTheta torusThickOpenDom :=
    continuous_fst.comp_continuousOn contDiffOn_torusThickInv.continuousOn
  have hφ_c : ContinuousOn torusThickInvPhi torusThickOpenDom :=
    (continuous_fst.comp continuous_snd).comp_continuousOn contDiffOn_torusThickInv.continuousOn
  have hv_c : ContinuousOn torusThickInvV torusThickOpenDom :=
    (continuous_snd.comp continuous_snd).comp_continuousOn contDiffOn_torusThickInv.continuousOn
  have hcθ0 : ContinuousOn (fun y => (torusThickInvTheta y) 0) torusThickOpenDom :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn hθ_c
  have hcθ1 : ContinuousOn (fun y => (torusThickInvTheta y) 1) torusThickOpenDom :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp_continuousOn hθ_c
  have hcφ0 : ContinuousOn (fun y => (torusThickInvPhi y) 0) torusThickOpenDom :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn hφ_c
  have hcφ1 : ContinuousOn (fun y => (torusThickInvPhi y) 1) torusThickOpenDom :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp_continuousOn hφ_c
  have hcα : ContinuousOn cdx25B2_torusAlpha torusThickOpenDom :=
    Real.continuous_arccos.comp_continuousOn hcθ0.neg
  have hcψ : ContinuousOn cdx25B2_torusPsi torusThickOpenDom :=
    Real.continuous_arcsin.comp_continuousOn hcφ1
  have hcr : ContinuousOn cdx25B2_torusRad torusThickOpenDom := hv_c.norm
  have h1 := hcθ1.isOpen_inter_preimage isOpen_torusThickOpenDom (isOpen_Iio (a := (0 : ℝ)))
  have h2 := hcφ0.isOpen_inter_preimage isOpen_torusThickOpenDom (isOpen_Ioi (a := (0 : ℝ)))
  have h3 := hcα.isOpen_inter_preimage isOpen_torusThickOpenDom (isOpen_Ioi (a := α_lo))
  have h4 := hcα.isOpen_inter_preimage isOpen_torusThickOpenDom (isOpen_Iio (a := α_hi))
  have h5 := hcψ.isOpen_inter_preimage isOpen_torusThickOpenDom (isOpen_Ioi (a := ψ_lo))
  have h6 := hcψ.isOpen_inter_preimage isOpen_torusThickOpenDom (isOpen_Iio (a := ψ_hi))
  have h7 := hcr.isOpen_inter_preimage isOpen_torusThickOpenDom (isOpen_Ioi (a := r_lo))
  have h8 := hcr.isOpen_inter_preimage isOpen_torusThickOpenDom (isOpen_Iio (a := r_hi))
  have hEq : cdx25B2_torusOpenBox α_lo α_hi ψ_lo ψ_hi r_lo r_hi =
      (((((((torusThickOpenDom ∩ (fun y => (torusThickInvTheta y) 1) ⁻¹' Iio 0) ∩
        (torusThickOpenDom ∩ (fun y => (torusThickInvPhi y) 0) ⁻¹' Ioi 0)) ∩
        (torusThickOpenDom ∩ cdx25B2_torusAlpha ⁻¹' Ioi α_lo)) ∩
        (torusThickOpenDom ∩ cdx25B2_torusAlpha ⁻¹' Iio α_hi)) ∩
        (torusThickOpenDom ∩ cdx25B2_torusPsi ⁻¹' Ioi ψ_lo)) ∩
        (torusThickOpenDom ∩ cdx25B2_torusPsi ⁻¹' Iio ψ_hi)) ∩
        (torusThickOpenDom ∩ cdx25B2_torusRad ⁻¹' Ioi r_lo)) ∩
        (torusThickOpenDom ∩ cdx25B2_torusRad ⁻¹' Iio r_hi) := by
    ext y; simp [cdx25B2_torusOpenBox, mem_Iio, mem_Ioi]; tauto
  rw [hEq]
  exact ((((((h1.inter h2).inter h3).inter h4).inter h5).inter h6).inter h7).inter h8

lemma cdx25B2_merChart_eval_inv {α ψ : ℝ} {v : Euc 2}
    (hα0 : 0 < α) (hαπ : α < Real.pi) (hψ : |ψ| < 1 / 2) (hv : ‖v‖ < 2) :
    let y := s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v))
    y ∈ torusThickOpenDom ∧
    (torusThickInvTheta y) 1 < 0 ∧ 0 < (torusThickInvPhi y) 0 ∧
    cdx25B2_torusAlpha y = α ∧ cdx25B2_torusPsi y = ψ ∧
    torusThickInvV y = v ∧ cdx25B2_torusRad y = ‖v‖ := by
  intro y
  have hChart : y = torusThickMap (rotAngle2D α torusAntiE0) (rotAngle2D ψ torusBaseE0) v := by
    simp [y, s31cMerTubeChart4D_apply, s31cMerTubeTorusPt]
  have hvc (i : Fin 2) : |v i| < 2 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v i).trans_lt hv
  have hInv := torusThickInv_leftInverse_open
    (show ‖rotAngle2D α torusAntiE0‖ = 1 by rw [norm_rotAngle2D, norm_torusAntiE0])
    (show ‖rotAngle2D ψ torusBaseE0‖ = 1 by rw [norm_rotAngle2D, norm_torusBaseE0])
    (hvc 0) (hvc 1)
  rw [hChart]
  refine ⟨hInv.2.2.2, ?_, ?_, ?_, ?_, hInv.2.2.1, ?_⟩
  · rw [hInv.1, rotAngle2D_torusAntiE0]
    change -Real.sin α < 0
    linarith [Real.sin_pos_of_pos_of_lt_pi hα0 hαπ]
  · rw [hInv.2.1, rotAngle2D_torusBaseE0]
    change 0 < Real.cos ψ
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.mp hψ).1, Real.two_le_pi],
      by linarith [(abs_lt.mp hψ).2, Real.two_le_pi]⟩
  · unfold cdx25B2_torusAlpha
    rw [hInv.1, rotAngle2D_torusAntiE0]
    change Real.arccos (-(-Real.cos α)) = α
    rw [neg_neg]
    exact Real.arccos_cos hα0.le hαπ.le
  · unfold cdx25B2_torusPsi
    rw [hInv.2.1, rotAngle2D_torusBaseE0]
    change Real.arcsin (Real.sin ψ) = ψ
    exact Real.arcsin_sin (by linarith [(abs_lt.mp hψ).1, Real.two_le_pi])
      (by linarith [(abs_lt.mp hψ).2, Real.two_le_pi])
  · unfold cdx25B2_torusRad; rw [hInv.2.2.1]

lemma cdx25B2_mem_torusOpenBox {α_lo α_hi ψ_lo ψ_hi r_lo r_hi α ψ : ℝ} {v : Euc 2}
    (hα0 : 0 < α) (hαπ : α < Real.pi) (hψ : |ψ| < 1 / 2) (hv : ‖v‖ < 2)
    (ha1 : α_lo < α) (ha2 : α < α_hi) (hp1 : ψ_lo < ψ) (hp2 : ψ < ψ_hi)
    (hr1 : r_lo < ‖v‖) (hr2 : ‖v‖ < r_hi) :
    s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v)) ∈
      cdx25B2_torusOpenBox α_lo α_hi ψ_lo ψ_hi r_lo r_hi := by
  have h := cdx25B2_merChart_eval_inv hα0 hαπ hψ hv
  exact ⟨h.1, h.2.1, h.2.2.1, by rwa [h.2.2.2.1], by rwa [h.2.2.2.1],
    by rwa [h.2.2.2.2.1], by rwa [h.2.2.2.2.1], by rwa [h.2.2.2.2.2.2], by rwa [h.2.2.2.2.2.2]⟩

lemma cdx25B2_torusOpenBox_elim {α_lo α_hi ψ_lo ψ_hi r_lo r_hi : ℝ}
    {y : Euc4} (hy : y ∈ cdx25B2_torusOpenBox α_lo α_hi ψ_lo ψ_hi r_lo r_hi) :
    ∃ (α ψ : ℝ) (v : Euc 2),
      α_lo < α ∧ α < α_hi ∧ ψ_lo < ψ ∧ ψ < ψ_hi ∧ r_lo < ‖v‖ ∧ ‖v‖ < r_hi ∧
      y = s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α, ψ], v)) := by
  obtain ⟨hdom, hθ1, hφ0, hα1, hα2, hψ1, hψ2, hr1, hr2⟩ := hy
  refine ⟨cdx25B2_torusAlpha y, cdx25B2_torusPsi y, torusThickInvV y,
    hα1, hα2, hψ1, hψ2, hr1, hr2, ?_⟩
  have hθn : ‖torusThickInvTheta y‖ = 1 := by
    have hn1 : 0 < ‖(euc4ToEuc2Prod y).1‖ := by linarith [hdom.1]
    unfold torusThickInvTheta
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn1.le), inv_mul_cancel₀ hn1.ne']
  have hφn : ‖torusThickInvPhi y‖ = 1 := by
    have hn2 : 0 < ‖(euc4ToEuc2Prod y).2‖ := by linarith [hdom.2.2.1]
    unfold torusThickInvPhi
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn2.le), inv_mul_cancel₀ hn2.ne']
  have hθ_sq : (torusThickInvTheta y 0) ^ 2 + (torusThickInvTheta y 1) ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq (torusThickInvTheta y)
    rw [Fin.sum_univ_two, hθn, one_pow] at h
    simpa [Real.norm_eq_abs, sq_abs] using h.symm
  have hφ_sq : (torusThickInvPhi y 0) ^ 2 + (torusThickInvPhi y 1) ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq (torusThickInvPhi y)
    rw [Fin.sum_univ_two, hφn, one_pow] at h
    simpa [Real.norm_eq_abs, sq_abs] using h.symm
  have hθ_eq : rotAngle2D (cdx25B2_torusAlpha y) torusAntiE0 = torusThickInvTheta y := by
    have h0_bd : -1 ≤ -(torusThickInvTheta y 0) ∧ -(torusThickInvTheta y 0) ≤ 1 := by
      have : |torusThickInvTheta y 0| ≤ 1 := by
        simpa [Real.norm_eq_abs, hθn] using PiLp.norm_apply_le (torusThickInvTheta y) 0
      constructor <;> linarith [(abs_le.mp this).1, (abs_le.mp this).2]
    ext i; fin_cases i
    · change (rotAngle2D (cdx25B2_torusAlpha y) torusAntiE0) 0 = (torusThickInvTheta y) 0
      rw [rotAngle2D_torusAntiE0]; change -Real.cos (cdx25B2_torusAlpha y) = _
      unfold cdx25B2_torusAlpha; rw [Real.cos_arccos h0_bd.1 h0_bd.2, neg_neg]
    · change (rotAngle2D (cdx25B2_torusAlpha y) torusAntiE0) 1 = (torusThickInvTheta y) 1
      rw [rotAngle2D_torusAntiE0]; change -Real.sin (cdx25B2_torusAlpha y) = _
      unfold cdx25B2_torusAlpha; rw [Real.sin_arccos]
      have hsq : (-torusThickInvTheta y 1) ^ 2 = 1 - (-torusThickInvTheta y 0) ^ 2 := by nlinarith
      rw [← hsq, Real.sqrt_sq (by linarith)]; ring
  have hφ_eq : rotAngle2D (cdx25B2_torusPsi y) torusBaseE0 = torusThickInvPhi y := by
    have h1_bd : -1 ≤ torusThickInvPhi y 1 ∧ torusThickInvPhi y 1 ≤ 1 := by
      have : |torusThickInvPhi y 1| ≤ 1 := by
        simpa [Real.norm_eq_abs, hφn] using PiLp.norm_apply_le (torusThickInvPhi y) 1
      exact abs_le.mp this
    ext i; fin_cases i
    · change (rotAngle2D (cdx25B2_torusPsi y) torusBaseE0) 0 = (torusThickInvPhi y) 0
      rw [rotAngle2D_torusBaseE0]; change Real.cos (cdx25B2_torusPsi y) = _
      unfold cdx25B2_torusPsi; rw [Real.cos_arcsin]
      have hsq : (torusThickInvPhi y 0) ^ 2 = 1 - (torusThickInvPhi y 1) ^ 2 := by nlinarith
      rw [← hsq, Real.sqrt_sq hφ0.le]
    · change (rotAngle2D (cdx25B2_torusPsi y) torusBaseE0) 1 = (torusThickInvPhi y) 1
      rw [rotAngle2D_torusBaseE0]; change Real.sin (cdx25B2_torusPsi y) = _
      unfold cdx25B2_torusPsi; rw [Real.sin_arcsin h1_bd.1 h1_bd.2]
  simp only [s31cMerTubeChart4D_apply, s31cMerTubeTorusPt, Bool.false_eq_true, ↓reduceIte]
  change y = torusThickMap (rotAngle2D (cdx25B2_torusAlpha y) torusAntiE0)
    (rotAngle2D (cdx25B2_torusPsi y) torusBaseE0) (torusThickInvV y)
  rw [hθ_eq, hφ_eq, torusThickMap_torusThickInv hdom]

/-- Uniqueness of `(α, ψ, v)` under `s31cMerTubeChart4D false` on `(0, π) × (-1/2, 1/2) × {‖v‖ < 2}`. -/
lemma cdx25B2_merChart_eq_coords {α₁ ψ₁ α₂ ψ₂ : ℝ} {v₁ v₂ : Euc 2}
    (hα10 : 0 < α₁) (hα1π : α₁ < Real.pi) (hψ1 : |ψ₁| < 1 / 2) (hv1 : ‖v₁‖ < 2)
    (hα20 : 0 < α₂) (hα2π : α₂ < Real.pi) (hψ2 : |ψ₂| < 1 / 2) (hv2 : ‖v₂‖ < 2)
    (hEq : s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α₁, ψ₁], v₁)) =
           s31cMerTubeChart4D false (euc2ProdToEuc4 (WithLp.toLp 2 ![α₂, ψ₂], v₂))) :
    α₁ = α₂ ∧ ψ₁ = ψ₂ ∧ v₁ = v₂ := by
  have h1 := cdx25B2_merChart_eval_inv hα10 hα1π hψ1 hv1
  have h2 := cdx25B2_merChart_eval_inv hα20 hα2π hψ2 hv2
  refine ⟨?_, ?_, ?_⟩
  · rw [← h1.2.2.2.1, hEq, h2.2.2.2.1]
  · rw [← h1.2.2.2.2.1, hEq, h2.2.2.2.2.1]
  · rw [← h1.2.2.2.2.2.1, hEq, h2.2.2.2.2.2.1]

#print axioms cdx25B2_torusOpenBox_isOpen
#print axioms cdx25B2_merChart_eval_inv
#print axioms cdx25B2_torusOpenBox_elim
#print axioms cdx25B2_merChart_eq_coords

end Poincare4DModern.Core
