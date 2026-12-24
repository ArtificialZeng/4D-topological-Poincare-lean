import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_SmoothNeckCapIsolation5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Strengthening the A6 blend existence theorem so the actual witness
is stated as D.Φ_final, needed for the previously established cap isolation.
The proof is the same constructive A6 blend estimate, not a choice of an
arbitrary unrelated Euclidean neck. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open scoped Topology Manifold ContDiff BigOperators
open Set Metric Filter Poincare4DModern.Core Poincare4DModern.DiffTop
namespace Poincare4DModern.Outer
namespace NeckBlendData_A6

theorem exists_concrete_blend_of_data (D : NeckBlendData_A6) :
    ∃ δ₀ > (0:ℝ), ∀ δ, 0 < δ → δ ≤ δ₀ →
        let Φ := D.Φ_final δ;
          ContDiff ℝ ∞ Φ ∧
          (∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 2 → |z 2| ≤ 2 * D.ε → |z 3 + 1| ≤ 2 * D.ε →
            Φ z = D.H₀ (euc2ProdToEuc4 (D.cap₀ δ (euc4ToEuc2Prod z).1, WithLp.toLp 2 ![δ * z 2, δ * (z 3 + 1)]))) ∧
          (∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 2 → |z 2| ≤ 2 * D.ε → |z 3 - 1| ≤ 2 * D.ε →
            Φ z = D.H₁ (euc2ProdToEuc4 (D.cap₁ δ (euc4ToEuc2Prod z).1, WithLp.toLp 2 ![δ * z 2, δ * (z 3 - 1)]))) ∧
          Set.InjOn Φ {z : Euc4 | ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 2 ∧ |z 2| ≤ 2 * D.ε ∧ |z 3| ≤ 1 + 2 * D.ε} ∧
          (∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 2 → |z 2| ≤ 2 * D.ε → |z 3| ≤ 1 + 2 * D.ε →
            Function.Bijective (fderiv ℝ Φ z)) ∧
          (∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 2 → |z 2| ≤ 2 * D.ε → |z 3| ≤ 1 + 2 * D.ε →
            ‖(euc4ToEuc2Prod (Φ z)).1‖ < D.r_box ∧ |(Φ z) 2| < D.r_box ∧ |(Φ z) 3| < 1 + D.r_box) ∧
          (∀ z : Euc4, 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ → ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 2 →
            |z 2| ≤ 2 * D.ε → |z 3| ≤ 1 + 2 * D.ε →
            (euc4ToEuc2Prod (Φ z)).1 ≠ 0) := by
  have hε_pos := D.ε_pos
  have hε_le := D.ε_le
  have hMB_pos := D.M_B_pos
  obtain ⟨m₀, hm₀_pos, hm₀_bd⟩ := exists_pos_lower_bound_deriv_smoothTransition_A6
    (a := 1 / 8) (b := 7 / 8) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨c_w, hc_w_pos, hPbl_cl⟩ := D.exists_P_blend_colip
  obtain ⟨L_all, hLall_ge1, hLall_val, hLall_lip⟩ := D.exists_lip_all
  obtain ⟨c_lin, hclin_pos, δ_lin, hδlin_pos, hΦlin_cl⟩ :=
    D.exists_Φ_lin_colip hc_w_pos hLall_ge1 hm₀_pos hm₀_bd hPbl_cl hLall_val hLall_lip
  let η_fin : ℝ := min (c_lin / 4) (min (D.c_shaft / 8) (D.r_box / 4))
  have hηfin_pos : 0 < η_fin := lt_min (by positivity) (lt_min (div_pos D.hcsh_pos (by norm_num)) (div_pos D.hrBox (by norm_num)))
  obtain ⟨δ_e, hδe_pos, hE_bd⟩ := D.exists_Etot_small η_fin hηfin_pos
  let M_box : ℝ := 1 + (L_all + D.M_B + 1) * (1 + L_all) + L_all * (2 * D.ε) + D.c₀ + D.c₁ + η_fin
  have hMbox_pos : 0 < M_box := by
    have := D.hc₀; have := D.hc₁; positivity
  let δ₀ : ℝ := min (min δ_lin δ_e) (min (D.r_box / (4 * M_box)) (1 / (2 * (D.c₀ + D.c₁))))
  have hδ₀_pos : 0 < δ₀ :=
    lt_min (lt_min hδlin_pos hδe_pos)
      (lt_min (div_pos D.hrBox (by positivity)) (div_pos one_pos (mul_pos (by norm_num) (add_pos D.hc₀ D.hc₁))))
  refine ⟨δ₀, hδ₀_pos, fun δ hδ hδ_le => ?_⟩
  have hδ_lin : δ ≤ δ_lin := hδ_le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδ_e : δ ≤ δ_e := hδ_le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδ_box : δ * M_box ≤ D.r_box / 4 := by
    have h1 : δ ≤ D.r_box / (4 * M_box) := hδ_le.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by positivity)] at h1; linarith
  have hδ_sm : δ * (D.c₀ + D.c₁) ≤ 1 / 2 := by
    have h1 : δ ≤ 1 / (2 * (D.c₀ + D.c₁)) := hδ_le.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (mul_pos (by norm_num) (add_pos D.hc₀ D.hc₁))] at h1; linarith
  have hEtot_cd : ContDiff ℝ ∞ (D.E_tot δ) := D.E_tot_contDiff hδ
  refine ⟨D.Φ_final_contDiff hδ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hw hz2 hz3
    have hz_in : z ∈ D.B_cyl := ⟨hw, hz2, by
      have h := abs_le.mp hz3; exact abs_le.mpr ⟨by linarith, by linarith⟩⟩
    have hχ0 : D.chi_m (z 3) = 1 :=
      blendBump1D_A6_eq_one hε_pos (by positivity) (by simpa [sub_neg_eq_add] using hz3)
    have hχ1 : D.chi_p (z 3) = 0 := blendBump1D_A6_eq_zero hε_pos (by positivity) (by
      have := (abs_le.mp hz3).2; rw [abs_of_neg (by linarith)]; linarith)
    unfold Φ_final E_tot
    rw [hχ0, hχ1, one_smul, zero_smul, add_zero, add_sub_cancel, neckSqW_A6_eq_self (hw.trans (by norm_num))]
    exact congrArg D.H₀ (D.sqH_eq_self (hE_bd δ hδ hδ_e z hz_in).2.2.1)
  · intro z hw hz2 hz3
    have hz_in : z ∈ D.B_cyl := ⟨hw, hz2, by
      have h := abs_le.mp hz3; exact abs_le.mpr ⟨by linarith, by linarith⟩⟩
    have hχ0 : D.chi_m (z 3) = 0 := blendBump1D_A6_eq_zero hε_pos (by positivity) (by
      have := (abs_le.mp hz3).1; rw [sub_neg_eq_add, abs_of_pos (by linarith)]; linarith)
    have hχ1 : D.chi_p (z 3) = 1 := blendBump1D_A6_eq_one hε_pos (by positivity) hz3
    unfold Φ_final E_tot
    rw [hχ0, hχ1, zero_smul, one_smul, zero_add, add_sub_cancel, neckSqW_A6_eq_self (hw.trans (by norm_num))]
    exact congrArg D.H₁ (D.sqH_eq_self (hE_bd δ hδ hδ_e z hz_in).2.2.2)
  · intro z₁ hz₁ z₂ hz₂ hEq
    have hlin := hΦlin_cl δ hδ hδ_lin z₁
      ⟨hz₁.1.trans (by norm_num), hz₁.2.1.trans (by linarith), hz₁.2.2.trans (by linarith)⟩
      z₂ ⟨hz₂.1.trans (by norm_num), hz₂.2.1.trans (by linarith), hz₂.2.2.trans (by linarith)⟩
    have hE_mv : ‖D.E_tot δ z₁ - D.E_tot δ z₂‖ ≤ (c_lin / 4) * δ * ‖z₁ - z₂‖ :=
      Convex.norm_image_sub_le_of_norm_fderiv_le (f := D.E_tot δ)
        (fun z _ => hEtot_cd.differentiable (by simp) z)
        (fun z hz => (hE_bd δ hδ hδ_e z hz).2.1.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hδ.le))
        D.B_cyl_convex hz₂ hz₁
    have hsub0 : (D.Φ_lin δ z₁ - D.Φ_lin δ z₂) + (D.E_tot δ z₁ - D.E_tot δ z₂) = 0 := by
      have : D.Φ_final δ z₁ - D.Φ_final δ z₂ = 0 := sub_eq_zero.mpr hEq
      unfold Φ_final at this; rw [← this]; abel
    have heq_n : ‖D.Φ_lin δ z₁ - D.Φ_lin δ z₂‖ = ‖D.E_tot δ z₁ - D.E_tot δ z₂‖ := by
      rw [eq_neg_of_add_eq_zero_left hsub0, norm_neg]
    have hcd : 0 < c_lin * δ := mul_pos hclin_pos hδ
    have h0 : ‖z₁ - z₂‖ = 0 := by nlinarith [norm_nonneg (z₁ - z₂)]
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  · intro z hw hz2 hz3
    exact D.Φ_final_fderiv_bijective hclin_pos hδ (hΦlin_cl δ hδ hδ_lin) ⟨hw, hz2, hz3⟩
      ((hE_bd δ hδ hδ_e z ⟨hw, hz2, hz3⟩).2.1.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hδ.le))
  · intro z hw hz2 hz3
    exact D.Φ_final_box_bound hLall_ge1 hδ hδ_sm hδ_box hLall_val ⟨hw, hz2, hz3⟩
      (hE_bd δ hδ hδ_e z ⟨hw, hz2, hz3⟩).1
  · intro z hw_lo hw_hi hz2 hz3
    exact D.Φ_final_shaft_nonzero hδ hw_lo ⟨hw_hi, hz2, hz3⟩
      ((hE_bd δ hδ hδ_e z ⟨hw_hi, hz2, hz3⟩).1.trans
        (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) hδ.le))


/-- The image radius can be chosen after fixing the endpoint chart balls;
neither the actual blend map nor its source depends on r_box. -/
theorem exists_concrete_blend_arbitrary_box (D : NeckBlendData_A6)
    {ρ : ℝ} (hρ : 0<ρ) :
    ∃ δ₀ > (0:ℝ), ∀ δ, 0 < δ → δ ≤ δ₀ →
        let Φ := D.Φ_final δ;
          ContDiff ℝ ∞ Φ ∧
          (∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 2 → |z 2| ≤ 2 * D.ε → |z 3 + 1| ≤ 2 * D.ε →
            Φ z = D.H₀ (euc2ProdToEuc4 (D.cap₀ δ (euc4ToEuc2Prod z).1, WithLp.toLp 2 ![δ * z 2, δ * (z 3 + 1)]))) ∧
          (∀ z : Euc4, ‖(euc4ToEuc2Prod z).1‖ ≤ 5 / 2 → |z 2| ≤ 2 * D.ε → |z 3 - 1| ≤ 2 * D.ε →
            Φ z = D.H₁ (euc2ProdToEuc4 (D.cap₁ δ (euc4ToEuc2Prod z).1, WithLp.toLp 2 ![δ * z 2, δ * (z 3 - 1)]))) ∧
          Set.InjOn Φ D.B_cyl ∧
          (∀ z ∈ D.B_cyl, Function.Bijective (fderiv ℝ Φ z)) ∧
          (∀ z ∈ D.B_cyl,
            ‖(euc4ToEuc2Prod (Φ z)).1‖ < ρ ∧ |(Φ z) 2| < ρ ∧ |(Φ z) 3| < 1 + ρ) ∧
          (∀ z ∈ D.B_cyl, 1 / 2 ≤ ‖(euc4ToEuc2Prod z).1‖ →
            (euc4ToEuc2Prod (Φ z)).1 ≠ 0) := by
  let D' := {D with r_box:=ρ,hrBox:=hρ}
  obtain ⟨d,hd,hh⟩ := D'.exists_concrete_blend_of_data
  refine ⟨d,hd,fun δ hδ hδle => ?_⟩
  obtain ⟨hs,hl,hu,hi,hb,hbox,hn⟩ := hh δ hδ hδle
  refine ⟨hs,hl,hu,hi,fun z hz => hb z hz.1 hz.2.1 hz.2.2,
    fun z hz => hbox z hz.1 hz.2.1 hz.2.2,
    fun z hz h => hn z h hz.1 hz.2.1 hz.2.2⟩

end NeckBlendData_A6

private lemma exists_shaft_lower_bound_concrete
    (Ppath : ℝ → Euc 2 →L[ℝ] Euc 2)
    (hPpath_cd : ContDiff ℝ ∞ (fun p : ℝ × Euc 2 => Ppath p.1 p.2))
    (hPpath_bij : ∀ s, Function.Bijective (Ppath s))
    {lam₀ lam₁ : ℝ} (hlam₀ : 0 ≤ lam₀ ∧ lam₀ ≤ 1) (hlam₁ : 0 ≤ lam₁ ∧ lam₁ ≤ 1) :
    ∃ c_shaft > 0, ∀ (x₃ : ℝ) (w : Euc 2), |x₃| ≤ 2 → 1 / 2 ≤ ‖w‖ → ‖w‖ ≤ 5 / 2 →
      c_shaft ≤ ‖Ppath (neckBlendBeta_A6 x₃)
        (blendCapMap ((1 - neckBlendBeta_A6 x₃) * lam₀ + neckBlendBeta_A6 x₃ * lam₁) w)‖ := by
  let lamP : ℝ → ℝ := fun x => (1 - neckBlendBeta_A6 x) * lam₀ + neckBlendBeta_A6 x * lam₁
  have hlamP_cd : ContDiff ℝ ∞ lamP :=
    ((contDiff_const.sub neckBlendBeta_A6_contDiff).mul contDiff_const).add
      (neckBlendBeta_A6_contDiff.mul contDiff_const)
  have hlamP_bds : ∀ x, 0 ≤ lamP x ∧ lamP x ≤ 1 := fun x => by
    have hb := neckBlendBeta_A6_bds x; dsimp only [lamP]; constructor <;> nlinarith
  let K_sh : Set (ℝ × Euc 2) := Set.Icc (-2 : ℝ) 2 ×ˢ {w : Euc 2 | 1 / 2 ≤ ‖w‖ ∧ ‖w‖ ≤ 5 / 2}
  have hKsh_cpt : IsCompact K_sh := isCompact_Icc.prod
    (Metric.isCompact_of_isClosed_isBounded
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      (Metric.isBounded_closedBall.subset fun _ hw => mem_closedBall_zero_iff.mpr hw.2))
  have hPφ_cont : ContinuousOn (fun p : ℝ × Euc 2 => ‖Ppath (neckBlendBeta_A6 p.1) (blendCapMap (lamP p.1) p.2)‖) K_sh := by
    intro p hp
    have hw3 : ‖p.2‖ < 3 := by linarith [hp.2.2]
    have hblend_cd : ContDiffAt ℝ ∞ (fun q : ℝ × Euc 2 => blendCapMap (lamP q.1) q.2) p :=
      (contDiffAt_blendCapMap (lam := lamP p.1) hw3).comp
        (g := fun q : ℝ × Euc 2 => blendCapMap q.1 q.2)
        (f := fun q : ℝ × Euc 2 => (lamP q.1, q.2)) p
        ((hlamP_cd.contDiffAt.comp p contDiffAt_fst).prodMk contDiffAt_snd)
    exact ((hPpath_cd.contDiffAt.comp p ((neckBlendBeta_A6_contDiff.contDiffAt.comp p contDiffAt_fst).prodMk hblend_cd)).continuousAt.norm).continuousWithinAt
  have hPφ_pos : ∀ p ∈ K_sh, 0 < ‖Ppath (neckBlendBeta_A6 p.1) (blendCapMap (lamP p.1) p.2)‖ := fun p hp => by
    rw [norm_pos_iff]
    intro h0
    have hφ0 : blendCapMap (lamP p.1) p.2 = 0 := (hPpath_bij (neckBlendBeta_A6 p.1)).1 (h0.trans (map_zero _).symm)
    have hbl_0 : blendCapMap (lamP p.1) 0 = 0 := smul_zero _
    have hweq : p.2 = 0 := blendCapMap_injOn (hlamP_bds p.1).1 (hlamP_bds p.1).2
      (by change ‖p.2‖ < 3; linarith [hp.2.2]) (by change ‖(0 : Euc 2)‖ < 3; norm_num) (hφ0.trans hbl_0.symm)
    have : (1 / 2 : ℝ) ≤ 0 := by simpa [hweq] using hp.2.1
    linarith
  have hne_K : K_sh.Nonempty := by
    refine ⟨(0, WithLp.toLp 2 ![(1 : ℝ), 0]), ⟨by norm_num, by norm_num⟩, ?_⟩
    have hn : ‖(WithLp.toLp 2 ![(1 : ℝ), 0] : Euc 2)‖ = 1 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num
    exact ⟨by linarith, by linarith⟩
  obtain ⟨p_sh, hp_sh_in, hp_sh_min⟩ := hKsh_cpt.exists_isMinOn hne_K hPφ_cont
  refine ⟨‖Ppath (neckBlendBeta_A6 p_sh.1) (blendCapMap (lamP p_sh.1) p_sh.2)‖,
    hPφ_pos p_sh hp_sh_in, fun x₃ w hx₃ hw_lo hw_hi => ?_⟩
  exact isMinOn_iff.mp hp_sh_min (x₃, w) ⟨abs_le.mp hx₃, hw_lo, hw_hi⟩

theorem exists_exact_neckBlendData
    {r_H r_box : ℝ} (hrH : 0 < r_H) (hrBox : 0 < r_box)
    (H₀ H₁ : Euc4 → Euc4)
    (hH₀_cd : ContDiffOn ℝ ∞ H₀ (Metric.ball 0 r_H))
    (hH₁_cd : ContDiffOn ℝ ∞ H₁ (Metric.ball 0 r_H))
    (hH₀_0 : H₀ 0 = WithLp.toLp 2 ![(0 : ℝ), 0, 0, -1])
    (hH₁_0 : H₁ 0 = WithLp.toLp 2 ![(0 : ℝ), 0, 0, 1])
    (P₀ P₁ : Euc 2 →L[ℝ] Euc 2)
    (hP₀_det : 0 < LinearMap.det P₀.toLinearMap) (hP₁_det : 0 < LinearMap.det P₁.toLinearMap)
    (Bx₀ Bx₁ Bt₀ Bt₁ : Euc 2)
    (K₀ K₁ : Euc 2 →L[ℝ] Euc 2)
    (a₀ a₁ b₀ b₁ c₀ c₁ : ℝ) (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hJ₀ : ∀ z : Euc4,
      let w := (euc4ToEuc2Prod z).1; let x₂ := z 2; let t := z 3
      let X := P₀ w + x₂ • Bx₀ + t • Bt₀
      fderiv ℝ H₀ 0 z = euc2ProdToEuc4 (X, K₀ X + WithLp.toLp 2 ![a₀ * x₂, b₀ * x₂ + c₀ * t]))
    (hJ₁ : ∀ z : Euc4,
      let w := (euc4ToEuc2Prod z).1; let x₂ := z 2; let t := z 3
      let X := P₁ w + x₂ • Bx₁ + t • Bt₁
      fderiv ℝ H₁ 0 z = euc2ProdToEuc4 (X, K₁ X + WithLp.toLp 2 ![a₁ * x₂, b₁ * x₂ + c₁ * t]))
    (lam₀ lam₁ : ℝ) (hlam₀ : 0 ≤ lam₀ ∧ lam₀ ≤ 1) (hlam₁ : 0 ≤ lam₁ ∧ lam₁ ≤ 1)
    : ∃ D : NeckBlendData_A6, D.r_H=r_H ∧ D.r_box=r_box ∧ D.H₀=H₀ ∧ D.H₁=H₁ ∧
        D.cap₀=(fun δ w => δ • blendCapMap lam₀ w) ∧
        D.cap₁=(fun δ w => δ • blendCapMap lam₁ w) := by
  classical
  have hcd (lam : ℝ) : ∀ δ > (0:ℝ), ContDiffOn ℝ ∞ (fun w => δ • blendCapMap lam w)
      {w : Euc 2 | ‖w‖ < 3} := by
    intro δ hδ w hw
    exact (((contDiffAt_blendCapMap_A6 (lam:=lam) hw).comp w
      (contDiffAt_const.prodMk contDiffAt_id)).const_smul δ).contDiffWithinAt
  have hrem (lam : ℝ) : ∀ η > (0:ℝ), ∃ δ_c > (0:ℝ), ∀ δ,
      0 < δ → δ ≤ δ_c → ∀ w : Euc 2, ‖w‖ ≤ 5/2 →
      ‖δ • blendCapMap lam w - δ • blendCapMap lam w‖ ≤ η*δ ∧
      ‖fderiv ℝ (fun u => δ • blendCapMap lam u-δ • blendCapMap lam u) w‖ ≤ η*δ := by
    intro η hη
    refine ⟨1,by norm_num,?_⟩
    intro δ hδ hδle w hw
    have hz : (fun u => δ • blendCapMap lam u-δ • blendCapMap lam u) = (fun _ => (0:Euc 2)) := by
      funext u; exact sub_self _
    rw [hz]
    simp [mul_nonneg hη.le hδ.le]
  obtain ⟨Ppath, hPpath_cd, hPpath_0, hPpath_1, hPpath_bij⟩ :=
    exists_gl2Pos_smoothPath_A6 P₀ P₁ hP₀_det hP₁_det
  obtain ⟨c_shaft, hcsh_pos, hcsh_le⟩ :=
    exists_shaft_lower_bound_concrete Ppath hPpath_cd hPpath_bij hlam₀ hlam₁
  let D : NeckBlendData_A6 :=
    { r_H := r_H, r_box := r_box, hrH := hrH, hrBox := hrBox
      H₀ := H₀, H₁ := H₁, hH₀_cd := hH₀_cd, hH₁_cd := hH₁_cd, hH₀_0 := hH₀_0, hH₁_0 := hH₁_0
      P₀ := P₀, P₁ := P₁, hP₀_det := hP₀_det, hP₁_det := hP₁_det
      Bx₀ := Bx₀, Bx₁ := Bx₁, Bt₀ := Bt₀, Bt₁ := Bt₁
      K₀ := K₀, K₁ := K₁
      a₀ := a₀, a₁ := a₁, b₀ := b₀, b₁ := b₁, c₀ := c₀, c₁ := c₁
      ha₀ := ha₀, ha₁ := ha₁, hc₀ := hc₀, hc₁ := hc₁
      hJ₀ := hJ₀, hJ₁ := hJ₁
      lam₀ := lam₀, lam₁ := lam₁, hlam₀ := hlam₀, hlam₁ := hlam₁
      cap₀ := fun δ w => δ • blendCapMap lam₀ w, cap₁ := fun δ w => δ • blendCapMap lam₁ w, hcap₀_cd := hcd lam₀, hcap₁_cd := hcd lam₁
      hcap₀_rem := hrem lam₀, hcap₁_rem := hrem lam₁
      Ppath := Ppath, hPpath_cd := hPpath_cd, hPpath_0 := hPpath_0, hPpath_1 := hPpath_1,
      hPpath_bij := hPpath_bij, c_shaft := c_shaft, hcsh_pos := hcsh_pos, hcsh_le := hcsh_le }
  exact ⟨D,rfl,rfl,rfl,rfl,rfl,rfl⟩

namespace NeckBlendData_A6

/-- The lower cap hit is forced to be on the exact endpoint plane and with
the exact horizontal cap coordinate, not elsewhere in the old cap chart. -/
theorem exists_lower_core_collision_cap (D : NeckBlendData_A6)
    (hH : Set.InjOn D.H₀ (Metric.ball 0 D.r_H)) :
    ∃ a>0, a≤D.r_H ∧ ∃ δ₀>0, ∀ δ>0, δ≤δ₀ →
      ∀ z∈D.B_cyl, z 2=0 → |z 3|≤1 → ∀ q : Euc 2, ‖q‖<a →
        D.Φ_final δ z=D.H₀ (euc4IncL_A6 q) →
        z 3 = -1 ∧ q = D.cap₀ δ (euc4ToEuc2Prod z).1 := by
  obtain ⟨a,ha,har,d₁,hd₁,hstrip⟩ := D.exists_lower_core_collision_strip
  obtain ⟨d₂,hd₂,hblend⟩ := D.exists_concrete_blend_of_data
  obtain ⟨d₃,hd₃,hsmall⟩ := D.exists_Etot_small 1 one_pos
  refine ⟨a,ha,har,min d₁ (min d₂ d₃),lt_min hd₁ (lt_min hd₂ hd₃),?_⟩
  intro δ hδ hδle z hz hz₂ hz₃ q hq he
  have hs := hstrip δ hδ (hδle.trans (min_le_left _ _)) z hz hz₂ hz₃ q hq he
  obtain ⟨_,hl,_,_,_,_,_⟩ := hblend δ hδ (hδle.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hf := hl z hz.1 hz.2.1 hs
  let x := euc2ProdToEuc4 (D.cap₀ δ (euc4ToEuc2Prod z).1,WithLp.toLp 2 ![δ*z 2,δ*(z 3+1)])
  have hx := (hsmall δ hδ (hδle.trans ((min_le_right _ _).trans (min_le_right _ _))) z hz).2.2.1
  have hx_in : x∈Metric.ball 0 D.r_H := mem_ball_zero_iff.mpr (lt_of_le_of_lt hx (by linarith [D.hrH]))
  have hq_in : euc4IncL_A6 q∈Metric.ball 0 D.r_H := by
    apply mem_ball_zero_iff.mpr
    rw [norm_euc4IncL_A6_eq]
    exact hq.trans_le har
  have hxe : euc4IncL_A6 q=x := hH hq_in hx_in (he.symm.trans hf)
  have h3 := congrArg (fun t : Euc4 => t 3) hxe
  change (0:ℝ) = δ*(z 3+1) at h3
  have h2 := congrArg euc4ToEuc2Prod hxe
  simp only [euc4IncL_A6_apply,x,euc4ToEuc2Prod_euc2ProdToEuc4] at h2
  have hzero := (mul_eq_zero.mp h3.symm).resolve_left hδ.ne'
  exact ⟨by linarith,congrArg Prod.fst h2⟩

/-- The upper cap hit is forced to be on the exact endpoint plane and with
the exact horizontal cap coordinate. -/
theorem exists_upper_core_collision_cap (D : NeckBlendData_A6)
    (hH : Set.InjOn D.H₁ (Metric.ball 0 D.r_H)) :
    ∃ a>0, a≤D.r_H ∧ ∃ δ₀>0, ∀ δ>0, δ≤δ₀ →
      ∀ z∈D.B_cyl, z 2=0 → |z 3|≤1 → ∀ q : Euc 2, ‖q‖<a →
        D.Φ_final δ z=D.H₁ (euc4IncL_A6 q) →
        z 3 = 1 ∧ q = D.cap₁ δ (euc4ToEuc2Prod z).1 := by
  obtain ⟨a,ha,har,d₁,hd₁,hstrip⟩ := D.exists_upper_core_collision_strip
  obtain ⟨d₂,hd₂,hblend⟩ := D.exists_concrete_blend_of_data
  obtain ⟨d₃,hd₃,hsmall⟩ := D.exists_Etot_small 1 one_pos
  refine ⟨a,ha,har,min d₁ (min d₂ d₃),lt_min hd₁ (lt_min hd₂ hd₃),?_⟩
  intro δ hδ hδle z hz hz₂ hz₃ q hq he
  have hs := hstrip δ hδ (hδle.trans (min_le_left _ _)) z hz hz₂ hz₃ q hq he
  obtain ⟨_,_,hu,_,_,_,_⟩ := hblend δ hδ (hδle.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hf := hu z hz.1 hz.2.1 hs
  let x := euc2ProdToEuc4 (D.cap₁ δ (euc4ToEuc2Prod z).1,WithLp.toLp 2 ![δ*z 2,δ*(z 3-1)])
  have hx := (hsmall δ hδ (hδle.trans ((min_le_right _ _).trans (min_le_right _ _))) z hz).2.2.2
  have hx_in : x∈Metric.ball 0 D.r_H := mem_ball_zero_iff.mpr (lt_of_le_of_lt hx (by linarith [D.hrH]))
  have hq_in : euc4IncL_A6 q∈Metric.ball 0 D.r_H := by
    apply mem_ball_zero_iff.mpr
    rw [norm_euc4IncL_A6_eq]
    exact hq.trans_le har
  have hxe : euc4IncL_A6 q=x := hH hq_in hx_in (he.symm.trans hf)
  have h3 := congrArg (fun t : Euc4 => t 3) hxe
  change (0:ℝ) = δ*(z 3-1) at h3
  have h2 := congrArg euc4ToEuc2Prod hxe
  simp only [euc4IncL_A6_apply,x,euc4ToEuc2Prod_euc2ProdToEuc4] at h2
  have hzero := (mul_eq_zero.mp h3.symm).resolve_left hδ.ne'
  exact ⟨by linarith,congrArg Prod.fst h2⟩

end NeckBlendData_A6

#print axioms NeckBlendData_A6.exists_lower_core_collision_cap
#print axioms NeckBlendData_A6.exists_upper_core_collision_cap

#print axioms NeckBlendData_A6.exists_concrete_blend_of_data
#print axioms NeckBlendData_A6.exists_concrete_blend_arbitrary_box
#print axioms exists_exact_neckBlendData
end Poincare4DModern.Outer
