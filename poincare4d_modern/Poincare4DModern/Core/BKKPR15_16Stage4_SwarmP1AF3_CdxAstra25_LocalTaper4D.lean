import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_TaperSpec4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_TaperGlue4D
import Batteries.Tactic.OpenPrivate

/-! This adapts the analytic construction of `r2b_09c_childA_modelTaper_of_specV2`.
The two outer zones use the bounded middle band and the actual straightened-entry image. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

open private r2b_09c_fst_euc2Prod r2b_09c_snd_euc2Prod r2b_09c_euc2Prod_fst_snd
  from Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_09C_CloseChildAConcrete4D

set_option maxHeartbeats 1200000 in
/-- Build the longitude model taper under the local body-clearance tests. -/
theorem cdxAstra25_modelTaper_of_local_spec
    {η η_cap η_pre2 η_sep : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P}
    {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}
    {Body : Extra05ESub25BodyData G}
    (Spec : CdxAstra25TaperSpec Body)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (Body.branch x).genus)
    {δ_t δ_w : ℝ}
    (hδt0 : 0 < δ_t) (hδt_lt : δ_t < Spec.toV1.δ_t_max x j)
    (hδw0 : 0 < δ_w) (_hδw_le : δ_w ≤ 1 / 8) :
    Nonempty (R2BChildAModelTaperData Spec.toV1 x j δ_t δ_w) := by
  set S := Spec.toV1
  set y := (Body.branch x).target j
  set y_opp := s2bOppBranch y
  set t_y := s2bParBranchTorusIdx y
  set l_y := r2bChildATargetLabel sep y
  set isB := y.2.1.isRight
  set M_opp := r2bChildAMOppCap sep l_y isB
  set α_y := S1.parTorusAlpha t_y.1 t_y.2.1 t_y.2.2
  set ρ_y := S1.parTorusRho t_y.1 t_y.2.1 t_y.2.2
  set sgn_y := S1.parTorusSgn t_y.1 t_y.2.1 t_y.2.2
  set o_y : ℝ := if isB then 8 * α_y else -(8 * α_y)
  set τ := S.τ_star x j
  set φ := S.φ_star x j
  set s := S.s_star x j
  set ε_s := S.ε_s x j
  set ε_t0 := S.ε_t0 x j
  set ε_t1 := S.ε_t1 x j
  set sgn := S.sgn x j
  set v0_s : ℝ := ρ_y * (8 * τ)
  set v1_s : ℝ := o_y + (if sgn_y then -ρ_y else ρ_y) * (8 * s)
  set r_near := S.r_near x j
  set r_cor_hi := Spec.r_cor_hi x j
  set c_bound := S.c_bound x j
  set c₀ := S.c₀ x j
  set δ_t_max := S.δ_t_max x j
  set δ_τ := Spec.δ_τ x j
  set B := Spec.entryBundle x j
  set c_Lam := B.c_Lam
  set Z_body : Set M := ⋃ z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq, (Body.branch z).bodyEnv
  have hp := S.hp_params x j
  have hτ_pos : 0 < τ := S.hτ_pos x j
  have hτ_tight : |τ| ≤ 1 / 32 := S.hτ_tight x j
  have hs_tight : |s| ≤ 1 / 64 := S.hs_tight x j
  have hεt1_le : ε_t1 ≤ 1 / 1024 := by linarith [hp.hεt1_le, hp.hεs_le]
  have hρ_b := S1.parTorus_bounds t_y.1 t_y.2.1 t_y.2.2
  have hρ0 : 0 < ρ_y := hρ_b.2.1
  have hrn_b := S.hr_near_bounds x j
  have hrn_34 : 3 / 4 ≤ r_near := (le_max_right _ _).trans hrn_b.1
  have hrn_lt1 : r_near < 1 := hrn_b.2
  have hrcor_b := Spec.hr_cor_hi x j
  have hc_b := S.hc_bounds x j
  have hcb_le1 : c_bound ≤ 1 := by
    have h1 : c_bound ≤ if isB = true then outCaps.toF3S2.deltaInjA l_y else 3 / 4 := hc_b.2.2.1
    by_cases hB : isB = true
    · simp only [hB, ↓reduceIte] at h1
      exact h1.trans ((outCaps.toF3S2.deltaInjA_le l_y).trans (by norm_num))
    · rw [ite_eq_right_iff.mpr (fun ht => (hB ht).elim)] at h1
      linarith only [h1]
  have hcLam_pos : 0 < c_Lam := B.hc_pos
  have hcLam_half : c_Lam ≤ 1 / 2 := B.hc_le_half
  have hcLam_gap : c_Lam ≤ r_cor_hi - r_near := B.hc_le_gap
  have hcLam_le1m : c_Lam ≤ 1 - r_near := by linarith [hrcor_b.2]
  have hv0_nn : 0 ≤ v0_s := by dsimp only [v0_s]; positivity
  have hv0_lt_c0 : v0_s < c₀ := (S.hEntry_and_corridor_clear_body x j).1
  obtain ⟨hApar_bd, hApar_negA, hCurve_sq⟩ := Spec.hParRoom x j
  obtain ⟨δ_cor, hδcor0, hCor_disj⟩ := Spec.hCorridor_uniform x j δ_t hδt0 hδt_lt
  have hδτ_gt : 8 * ε_t1 < δ_τ := Spec.hδτ_gt x j
  have hv1_negA : isB = false → v1_s < 0 := fun hBf => by
    have hwn : ‖(WithLp.toLp 2 ![8 * τ, 8 * s] : Euc 2)‖ < 15 / 16 := by
      have hsq : ‖(WithLp.toLp 2 ![8 * τ, 8 * s] : Euc 2)‖ ^ 2 < (15 / 16 : ℝ) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs]
        have h0 : |8 * τ| ≤ 1 / 4 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith only [hτ_tight]
        have h1 : |8 * s| ≤ 1 / 8 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith only [hs_tight]
        nlinarith only [h0, h1, abs_nonneg (8 * τ), abs_nonneg (8 * s)]
      nlinarith only [hsq, norm_nonneg (WithLp.toLp 2 ![8 * τ, 8 * s] : Euc 2)]
    simpa [v1_s] using hApar_negA hBf _ hwn
  set M_curve : ℝ := Real.sqrt (c₀ ^ 2 + max (v1_s ^ 2) (δ_t ^ 2))
  have hMcurve_nn : 0 ≤ M_curve := Real.sqrt_nonneg _
  have hMcurve_lt : M_curve < c_bound := by
    have hδsq : δ_t ^ 2 ≤ δ_t_max ^ 2 := by nlinarith only [hδt0, hδt_lt]
    have hmax_le : max (v1_s ^ 2) (δ_t ^ 2) ≤ max (v1_s ^ 2) (δ_t_max ^ 2) :=
      max_le_max_left _ hδsq
    have hlt_sq : c₀ ^ 2 + max (v1_s ^ 2) (δ_t ^ 2) < c_bound ^ 2 := lt_of_le_of_lt (by linarith only [hmax_le]) hCurve_sq
    have hcb0 : 0 < c_bound := lt_trans hc_b.1 hc_b.2.1
    have hsq_eq : M_curve ^ 2 = c₀ ^ 2 + max (v1_s ^ 2) (δ_t ^ 2) :=
      Real.sq_sqrt (by positivity)
    nlinarith only [hMcurve_nn, hcb0, hsq_eq, hlt_sq]
  set m_negA : ℝ := if isB = false then min (-v1_s) δ_t else 1
  have hmnegA_pos : 0 < m_negA := by
    dsimp only [m_negA]
    split_ifs with hBf
    · exact lt_min (by linarith [hv1_negA hBf]) hδt0
    · norm_num
  set σ_tiny : ℝ :=
    min 1 (min (δ_w / ρ_y) (min (δ_cor / ρ_y) (min ((c_bound - M_curve) / ρ_y) (m_negA / (2 * ρ_y)))))
  have hσ0 : 0 < σ_tiny :=
    lt_min zero_lt_one (lt_min (div_pos hδw0 hρ0)
      (lt_min (div_pos hδcor0 hρ0) (lt_min (div_pos (by linarith) hρ0) (div_pos hmnegA_pos (by positivity)))))
  have hσ1 : σ_tiny ≤ 1 := min_le_left _ _
  have hσ_dw : σ_tiny * ρ_y ≤ δ_w :=
    (le_div_iff₀ hρ0).mp ((min_le_right _ _).trans (min_le_left _ _))
  have hσ_cor : σ_tiny * ρ_y ≤ δ_cor :=
    (le_div_iff₀ hρ0).mp ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hσ_cb : σ_tiny * ρ_y ≤ c_bound - M_curve :=
    (le_div_iff₀ hρ0).mp ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hσ_negA : σ_tiny * ρ_y ≤ m_negA / 2 := by
    have h1 : σ_tiny ≤ m_negA / (2 * ρ_y) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have h2 := (le_div_iff₀ (by positivity : 0 < 2 * ρ_y)).mp h1
    linarith
  set F_in : Euc4 → Euc4 :=
    r2b_09c_Fin isB sgn_y sgn r_near c_Lam φ v0_s v1_s c₀ δ_t σ_tiny ρ_y ε_t1
  set Q : Euc4 → Euc4 :=
    r2b_09b_straightEntryMap (S.tr_opp y) τ φ s ε_s ε_t0 ε_t1 sgn c_Lam
  set F_out : Euc4 → Euc4 := fun z => childA_A_par sgn_y o_y ρ_y (Q z)
  let U_in : Set Euc4 := {z : Euc4 | ‖euc4FstCLM z‖ < 117 / 128}
  let U_out : Set Euc4 := B.U_Q ∩ {z : Euc4 | 29 / 32 < ‖euc4FstCLM z‖}
  have hUin_open : IsOpen U_in := isOpen_lt euc4FstCLM.continuous.norm continuous_const
  have hUout_open : IsOpen U_out := B.hUQ_open.inter (isOpen_lt continuous_const euc4FstCLM.continuous.norm)
  have hOverlap : ∀ z : Euc4, 29 / 32 ≤ ‖euc4FstCLM z‖ → ‖euc4FstCLM z‖ ≤ 117 / 128 →
      F_in z = F_out z := by
    intro z hr0 hr1
    have h1 := r2b_09c_Fin_eq_A_par_prodEntryMap isB sgn_y sgn (r_near := r_near) hcLam_pos hcLam_half
      φ o_y ρ_y τ s c₀ δ_t σ_tiny ε_t1 (z := z) (by linarith) (by linarith)
    have h2 : Q z = r2b_09b_prodEntryMap τ φ s ε_t1 sgn c_Lam z :=
      r2b_09b_straightEntryMap_eq_prod (S.tr_opp y) τ φ s ε_s ε_t0 ε_t1 sgn c_Lam hr1
    dsimp only [F_in, F_out]
    rw [h2]; exact h1
  have hInCd : ContDiffOn ℝ ∞ F_in {z : Euc4 | ‖euc4FstCLM z‖ < 61 / 64} :=
    contDiffOn_r2b_09c_Fin isB sgn_y sgn hcLam_pos hcLam_half φ v0_s v1_s c₀ δ_t σ_tiny ρ_y ε_t1
  have hOutCd : ContDiffOn ℝ ∞ F_out B.U_Q := fun z hz =>
    ((contDiff_childA_A_par sgn_y o_y ρ_y).contDiffAt.comp z
      (B.hQ_cd.contDiffAt (B.hUQ_open.mem_nhds hz))).contDiffWithinAt
  obtain ⟨F_local, F_cap, U_eq, hFloc_in, hFloc_out, hFcap_cd, hUeq_open, hKH_Ueq, hFcap_eq⟩ :=
    cdxAstra25_glue_taper F_in F_out B.hUQ_open B.hKent_UQ hInCd hOutCd hOverlap
  have hp_KH : ∀ p : StandardHandle, handleToEuc4 p ∈ {z : Euc4 | ‖euc4FstCLM z‖ ≤ 1 ∧ ‖euc4SndCLM z‖ ≤ 1} := fun p =>
    ⟨by rw [handleToEuc4, r2b_09c_fst_euc2Prod]; exact mem_closedBall_zero_iff.mp p.1.2,
     by rw [handleToEuc4, r2b_09c_snd_euc2Prod]; exact mem_closedBall_zero_iff.mp p.2.2⟩
  have hwC_bounds : ∀ {σ : ℝ} {y' : Euc 2}, 0 < σ → σ ≤ 1 → ‖y'‖ ≤ 1 →
      let w_C := WithLp.toLp 2 ![8 * τ, 8 * s] + σ • r2b_09b_wInOff ε_t1 sgn y'
      ‖w_C‖ < 15 / 16 ∧ |w_C 0 - 8 * τ| ≤ 8 * ε_t1 := by
    intro σ y' hσ_p hσ_l hy' w_C
    have hy0 : |y' 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le y' 0).trans hy'
    have hy1 : |y' 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le y' 1).trans hy'
    have hsin1 : |Real.sin ((1 / 8 : ℝ) * y' 1)| ≤ 1 := Real.abs_sin_le_one _
    have hwOff0 : |(r2b_09b_wInOff ε_t1 sgn y') 0| ≤ 8 * ε_t1 := by
      change |childA_wIn 0 0 ε_t1 sgn y' 0| ≤ 8 * ε_t1
      rw [childA_wIn_apply0, zero_add, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8),
        abs_mul, abs_of_pos hp.hεt1_pos]
      have h1 : |if !sgn then Real.sin ((1 / 8 : ℝ) * y' 1) else -Real.sin ((1 / 8 : ℝ) * y' 1)| ≤ 1 := by
        split_ifs <;> simpa [abs_neg] using hsin1
      nlinarith only [h1, hp.hεt1_pos]
    have hwOff1 : |(r2b_09b_wInOff ε_t1 sgn y') 1| ≤ 5 / 8 := by
      change |childA_wIn 0 0 ε_t1 sgn y' 1| ≤ 5 / 8
      rw [childA_wIn_apply1, zero_add, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
      set t : ℝ := (1 / 8 : ℝ) * y' 0
      have ht_abs : |t| ≤ 1 / 8 := by
        dsimp only [t]; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]; linarith only [hy0]
      have hpos_bound : ∀ u : ℝ, 0 ≤ u → u ≤ 1 / 8 → |u - (1 / 2 : ℝ) * Real.sin u| ≤ 5 / 64 := by
        intro u hu0 hu1
        rcases eq_or_lt_of_le hu0 with rfl | hup
        · simp; norm_num
        · have hs_le : Real.sin u ≤ u := Real.sin_le hu0
          have hs_gt : u - u ^ 3 / 6 < Real.sin u := Real.sin_gt_sub_cube hup
          rw [abs_of_nonneg (by linarith only [hs_le, hu0])]
          nlinarith only [hu0, hu1, hs_gt, sq_nonneg u]
      have hbound : |t - (1 / 2 : ℝ) * Real.sin t| ≤ 5 / 64 := by
        rcases le_total 0 t with ht0 | ht0
        · exact hpos_bound t ht0 (by rwa [abs_of_nonneg ht0] at ht_abs)
        · have heq : t - (1 / 2 : ℝ) * Real.sin t = -((-t) - (1 / 2 : ℝ) * Real.sin (-t)) := by
            rw [Real.sin_neg]; ring
          rw [heq, abs_neg]
          exact hpos_bound (-t) (by linarith only [ht0]) (by rwa [abs_of_nonpos ht0] at ht_abs)
      linarith only [hbound]
    have hwC0_sub : |w_C 0 - 8 * τ| ≤ 8 * ε_t1 := by
      have heq : w_C 0 - 8 * τ = σ * (r2b_09b_wInOff ε_t1 sgn y') 0 := by
        dsimp only [w_C]; simp only [PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero, smul_eq_mul]; ring
      rw [heq, abs_mul, abs_of_pos hσ_p]
      nlinarith only [hσ_p, hσ_l, hwOff0, abs_nonneg ((r2b_09b_wInOff ε_t1 sgn y') 0)]
    have hwC0_abs : |w_C 0| ≤ 33 / 128 := by
      have h1 : |w_C 0| ≤ |8 * τ| + |w_C 0 - 8 * τ| := by
        have := abs_add_le (8 * τ) (w_C 0 - 8 * τ); rwa [add_sub_cancel] at this
      have h2 : |8 * τ| ≤ 1 / 4 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith only [hτ_tight]
      linarith only [h1, h2, hwC0_sub, hεt1_le]
    have hwC1_abs : |w_C 1| ≤ 3 / 4 := by
      have heq : w_C 1 = 8 * s + σ * (r2b_09b_wInOff ε_t1 sgn y') 1 := by
        dsimp only [w_C]; simp only [PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_one, Matrix.cons_val_zero, smul_eq_mul]
      rw [heq]
      have h1 := abs_add_le (8 * s) (σ * (r2b_09b_wInOff ε_t1 sgn y') 1)
      have h2 : |8 * s| ≤ 1 / 8 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith only [hs_tight]
      have hσm : |σ * (r2b_09b_wInOff ε_t1 sgn y') 1| = σ * |(r2b_09b_wInOff ε_t1 sgn y') 1| := by
        rw [abs_mul, abs_of_pos hσ_p]
      rw [hσm] at h1
      nlinarith only [h1, h2, hσ_p, hσ_l, hwOff1, abs_nonneg ((r2b_09b_wInOff ε_t1 sgn y') 1)]
    have hsq : ‖w_C‖ ^ 2 < (15 / 16 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs]
      nlinarith only [hwC0_abs, hwC1_abs, abs_nonneg (w_C 0), abs_nonneg (w_C 1)]
    exact ⟨by nlinarith only [hsq, norm_nonneg w_C], hwC0_sub⟩
  refine ⟨{
    F_cap := F_cap
    θ_rot := φ + Real.pi
    ρ_rad := childA_rhoRad r_near c_Lam
    hF_cd := hFcap_cd
    hF_bij := by
      intro p
      set z := handleToEuc4 p
      have hzKH := hp_KH p
      have hev_cap : F_cap =ᶠ[𝓝 z] F_local := by
        filter_upwards [hUeq_open.mem_nhds (hKH_Ueq hzKH)] with z' hz'
        exact hFcap_eq z' hz'
      rw [hev_cap.fderiv_eq]
      by_cases hlt : ‖euc4FstCLM z‖ < 117 / 128
      · have hev : F_local =ᶠ[𝓝 z] F_in := by
          filter_upwards [hUin_open.mem_nhds hlt] with z' hz'
          exact hFloc_in z' hz'
        rw [hev.fderiv_eq]
        exact r2b_09c_Fin_bijective_fderiv isB sgn_y sgn hrn_34 hrn_lt1 hcLam_pos hcLam_le1m
          hσ0 hσ1 hρ0.ne' hp.hεt1_pos (by linarith) hzKH.2
      · push Not at hlt
        have hzout : z ∈ U_out := ⟨B.hKent_UQ ⟨by linarith only [hlt], hzKH.1, hzKH.2⟩,
          by change 29 / 32 < ‖euc4FstCLM z‖; linarith only [hlt]⟩
        have hev : F_local =ᶠ[𝓝 z] F_out := by
          filter_upwards [hUout_open.mem_nhds hzout] with z' hz'
          exact hFloc_out z' hz'.2
        rw [hev.fderiv_eq]
        have hQ_diff : DifferentiableAt ℝ Q z :=
          (B.hQ_cd.contDiffAt (B.hUQ_open.mem_nhds hzout.1)).differentiableAt (by simp)
        have hA_diff : DifferentiableAt ℝ (childA_A_par sgn_y o_y ρ_y) (Q z) :=
          (contDiff_childA_A_par sgn_y o_y ρ_y).differentiable (by simp) _
        change Function.Bijective (fderiv ℝ (childA_A_par sgn_y o_y ρ_y ∘ Q) z)
        rw [fderiv_comp z hA_diff hQ_diff]
        exact (childA_A_par_bijective_fderiv sgn_y o_y hρ0.ne' (Q z)).comp
          (B.hQ_bij z (by linarith) hzKH.1 hzKH.2)
    hF_maps := by
      intro p
      set z := handleToEuc4 p
      have hzKH := hp_KH p
      rw [hFcap_eq z (hKH_Ueq hzKH)]
      by_cases h29 : ‖euc4FstCLM z‖ ≤ 29 / 32
      · rw [hFloc_in z (by linarith)]
        dsimp only [F_in, r2b_09c_Fin]
        rw [r2b_09c_fst_euc2Prod, r2b_09c_snd_euc2Prod, norm_childA_H2D hrn_34 hrn_lt1 hcLam_pos hcLam_le1m (by linarith)]
        have hfst_lt : childA_rhoRad r_near c_Lam ‖euc4FstCLM z‖ < 1 := by
          have hmono := (childA_rhoRad_strictMono hrn_34 hrn_lt1 hcLam_pos hcLam_le1m).monotone h29
          rw [childA_rhoRad_eq_lam (r := 29 / 32) (by norm_num) (by norm_num),
            childA_lam_linear (c_Lam := c_Lam) (r := 29 / 32) (by norm_num)] at hmono
          linarith only [hmono, hcLam_pos]
        refine ⟨hfst_lt.le, ?_⟩
        by_cases h25 : ‖euc4FstCLM z‖ ≤ 25 / 32
        · rw [childA_sigmaProf_eq_tiny h25]
          have htri := norm_add_le (childA_cCurvePath isB v0_s v1_s c₀ δ_t ‖euc4FstCLM z‖)
            (σ_tiny • r2b_09b_fiberMap sgn_y sgn ρ_y ε_t1 (euc4SndCLM z))
          have hc_le : ‖childA_cCurvePath isB v0_s v1_s c₀ δ_t ‖euc4FstCLM z‖‖ ≤ M_curve := by
            have hsq := childA_cCurvePath_norm_sq_le isB (v1_s := v1_s) hc_b.1 hv0_nn hv0_lt_c0.le hδt0 ‖euc4FstCLM z‖
            have hMsq : M_curve ^ 2 = c₀ ^ 2 + max (v1_s ^ 2) (δ_t ^ 2) := Real.sq_sqrt (by positivity)
            nlinarith only [hsq, hMsq, hMcurve_nn, norm_nonneg (childA_cCurvePath isB v0_s v1_s c₀ δ_t ‖euc4FstCLM z‖)]
          have hfib_lt : ‖σ_tiny • r2b_09b_fiberMap sgn_y sgn ρ_y ε_t1 (euc4SndCLM z)‖ < σ_tiny * ρ_y := by
            rw [norm_smul, Real.norm_of_nonneg hσ0.le]
            exact mul_lt_mul_of_pos_left (r2b_09b_fiberMap_norm_lt hρ0 hp.hεt1_pos hεt1_le hzKH.2) hσ0
          linarith only [htri, hc_le, hfib_lt, hσ_cb, hcb_le1]
        · push Not at h25
          have hsh := congrArg euc4SndCLM (r2b_09c_Fin_eq_A_par_shrink isB sgn_y sgn r_near c_Lam φ
            o_y ρ_y τ s c₀ δ_t σ_tiny ε_t1 h25.le)
          dsimp only [r2b_09c_Fin, childA_A_par] at hsh
          rw [r2b_09c_snd_euc2Prod, r2b_09c_snd_euc2Prod, r2b_09c_snd_euc2Prod] at hsh
          rw [hsh]
          have hσb := childA_sigmaProf_bounds hσ0 hσ1 ‖euc4FstCLM z‖
          have hw := (hwC_bounds (lt_of_lt_of_le hσ0 hσb.1) hσb.2 hzKH.2).1
          exact (hApar_bd _ hw).trans hcb_le1
      · push Not at h29
        rw [hFloc_out z h29]
        have hQb := B.hQ_bounds z h29.le hzKH.1 hzKH.2
        refine ⟨?_, ?_⟩
        · dsimp only [F_out]; rw [childA_A_par_fst_norm]; exact hQb.2.1.le
        · dsimp only [F_out, childA_A_par]; rw [r2b_09c_snd_euc2Prod]
          exact (hApar_bd _ hQb.2.2.1).trans hcb_le1
    hF_open := by
      intro p _hp_open
      set z := handleToEuc4 p
      have hzKH := hp_KH p
      rw [hFcap_eq z (hKH_Ueq hzKH)]
      by_cases h29 : ‖euc4FstCLM z‖ ≤ 29 / 32
      · rw [hFloc_in z (by linarith)]
        dsimp only [F_in, r2b_09c_Fin]
        rw [r2b_09c_fst_euc2Prod, norm_childA_H2D hrn_34 hrn_lt1 hcLam_pos hcLam_le1m (by linarith)]
        have hmono := (childA_rhoRad_strictMono hrn_34 hrn_lt1 hcLam_pos hcLam_le1m).monotone h29
        rw [childA_rhoRad_eq_lam (r := 29 / 32) (by norm_num) (by norm_num),
          childA_lam_linear (c_Lam := c_Lam) (r := 29 / 32) (by norm_num)] at hmono
        linarith only [hmono, hcLam_pos]
      · push Not at h29
        rw [hFloc_out z h29]
        dsimp only [F_out]; rw [childA_A_par_fst_norm]
        exact (B.hQ_bounds z h29.le hzKH.1 hzKH.2).2.1
    hF_bdy := by
      intro q
      set z := handleToEuc4 q.1
      have hzKH := hp_KH q.1
      have hxn : ‖euc4FstCLM z‖ = 1 := by
        dsimp only [z, handleToEuc4]; rw [r2b_09c_fst_euc2Prod]; exact mem_sphere_zero_iff_norm.mp q.2
      rw [hFcap_eq z (hKH_Ueq hzKH), hFloc_out z (by linarith only [hxn])]
      have hQb := B.hQ_bounds z (by linarith only [hxn]) hzKH.1 hzKH.2
      have hcol := r2b_09c_C_opp_extMap_eq_M_opp_A_par sep G y (q := Q z)
        (hrn_b.1.trans hQb.1.le) hQb.2.1.le (by linarith only [hQb.2.2.1])
      exact hcol.trans ((B.hQ_bdy q).trans (S.hbA_shell x j q).symm)
    hρ_id := fun _ _ hr => childA_rhoRad_eq_id hr
    hρ_strictMono := (childA_rhoRad_strictMono hrn_34 hrn_lt1 hcLam_pos hcLam_le1m).strictMonoOn _
    hρ_end := childA_rhoRad_at_19_32 r_near c_Lam
    hF_inner_core := by
      intro u hu
      have hzKH : euc2ProdToEuc4 (u, 0) ∈ {z : Euc4 | ‖euc4FstCLM z‖ ≤ 1 ∧ ‖euc4SndCLM z‖ ≤ 1} :=
        ⟨by rw [r2b_09c_fst_euc2Prod]; linarith only [hu], by rw [r2b_09c_snd_euc2Prod, norm_zero]; norm_num⟩
      rw [hFcap_eq _ (hKH_Ueq hzKH), hFloc_in _ (by rw [r2b_09c_fst_euc2Prod]; linarith only [hu])]
      dsimp only [F_in, r2b_09c_Fin]
      rw [r2b_09c_fst_euc2Prod, r2b_09c_snd_euc2Prod,
        childA_H2D_eq_rot_of_le_25_32 (by linarith only [hu]),
        childA_cCurvePath_eq_cent isB v0_s v1_s c₀ δ_t hu,
        r2b_09b_fiberMap_zero, smul_zero, add_zero]
    hF_inner_fiber := by
      intro p hp19
      set z := handleToEuc4 p
      have hzKH := hp_KH p
      have hx19 : ‖euc4FstCLM z‖ ≤ 19 / 32 := by
        dsimp only [z, handleToEuc4]; rw [r2b_09c_fst_euc2Prod]; exact hp19
      rw [hFcap_eq z (hKH_Ueq hzKH), hFloc_in z (by linarith only [hx19])]
      dsimp only [F_in, r2b_09c_Fin]
      rw [r2b_09c_snd_euc2Prod, childA_cCurvePath_eq_cent isB v0_s v1_s c₀ δ_t hx19,
        childA_sigmaProf_eq_tiny (by linarith only [hx19]), add_sub_cancel_left,
        norm_smul, Real.norm_of_nonneg hσ0.le]
      exact (mul_le_mul_of_nonneg_left
        (r2b_09b_fiberMap_norm_lt hρ0 hp.hεt1_pos hεt1_le hzKH.2).le hσ0.le).trans hσ_dw
    hF_taper_bounds := by
      intro p hp19
      set z := handleToEuc4 p
      have hzKH := hp_KH p
      have hx19 : 19 / 32 < ‖euc4FstCLM z‖ := by
        dsimp only [z, handleToEuc4]; rw [r2b_09c_fst_euc2Prod]; exact hp19
      rw [hFcap_eq z (hKH_Ueq hzKH)]
      by_cases h29 : ‖euc4FstCLM z‖ ≤ 29 / 32
      · rw [hFloc_in z (by linarith only [h29])]
        dsimp only [F_in, r2b_09c_Fin]
        rw [r2b_09c_fst_euc2Prod, r2b_09c_snd_euc2Prod,
          norm_childA_H2D hrn_34 hrn_lt1 hcLam_pos hcLam_le1m (by linarith only [h29])]
        have hr_gt : r_near < childA_rhoRad r_near c_Lam ‖euc4FstCLM z‖ :=
          (childA_rhoRad_at_19_32 r_near c_Lam).symm.trans_lt
            (childA_rhoRad_strictMono hrn_34 hrn_lt1 hcLam_pos hcLam_le1m hx19)
        refine ⟨hr_gt, ?_, ?_⟩
        · by_cases h25 : ‖euc4FstCLM z‖ ≤ 25 / 32
          · rw [childA_sigmaProf_eq_tiny h25]
            have htri := norm_add_le (childA_cCurvePath isB v0_s v1_s c₀ δ_t ‖euc4FstCLM z‖)
              (σ_tiny • r2b_09b_fiberMap sgn_y sgn ρ_y ε_t1 (euc4SndCLM z))
            have hc_le : ‖childA_cCurvePath isB v0_s v1_s c₀ δ_t ‖euc4FstCLM z‖‖ ≤ M_curve := by
              have hsq := childA_cCurvePath_norm_sq_le isB (v1_s := v1_s) hc_b.1 hv0_nn hv0_lt_c0.le hδt0 ‖euc4FstCLM z‖
              have hMsq : M_curve ^ 2 = c₀ ^ 2 + max (v1_s ^ 2) (δ_t ^ 2) := Real.sq_sqrt (by positivity)
              nlinarith only [hsq, hMsq, hMcurve_nn, norm_nonneg (childA_cCurvePath isB v0_s v1_s c₀ δ_t ‖euc4FstCLM z‖)]
            have hfib_lt : ‖σ_tiny • r2b_09b_fiberMap sgn_y sgn ρ_y ε_t1 (euc4SndCLM z)‖ < σ_tiny * ρ_y := by
              rw [norm_smul, Real.norm_of_nonneg hσ0.le]
              exact mul_lt_mul_of_pos_left (r2b_09b_fiberMap_norm_lt hρ0 hp.hεt1_pos hεt1_le hzKH.2) hσ0
            linarith only [htri, hc_le, hfib_lt, hσ_cb]
          · push Not at h25
            have hsh := congrArg euc4SndCLM (r2b_09c_Fin_eq_A_par_shrink isB sgn_y sgn r_near c_Lam φ
              o_y ρ_y τ s c₀ δ_t σ_tiny ε_t1 h25.le)
            dsimp only [r2b_09c_Fin, childA_A_par] at hsh
            rw [r2b_09c_snd_euc2Prod, r2b_09c_snd_euc2Prod, r2b_09c_snd_euc2Prod] at hsh
            rw [hsh]
            have hσb := childA_sigmaProf_bounds hσ0 hσ1 ‖euc4FstCLM z‖
            exact hApar_bd _ (hwC_bounds (lt_of_lt_of_le hσ0 hσb.1) hσb.2 hzKH.2).1
        · intro hBf
          by_cases h25 : ‖euc4FstCLM z‖ ≤ 25 / 32
          · rw [childA_sigmaProf_eq_tiny h25]
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            have hc1 : (childA_cCurvePath isB v0_s v1_s c₀ δ_t ‖euc4FstCLM z‖) 1 ≤ max v1_s (-δ_t) := by
              have h := childA_cCurvePath_snd_neg_of_false (v0_s := v0_s) (c₀ := c₀) (hv1_negA hBf) hδt0 ‖euc4FstCLM z‖
              rw [show isB = false from hBf]; exact h
            have hfib1 : |σ_tiny * (r2b_09b_fiberMap sgn_y sgn ρ_y ε_t1 (euc4SndCLM z)) 1| < σ_tiny * ρ_y := by
              rw [abs_mul, abs_of_pos hσ0]
              have h1 : |(r2b_09b_fiberMap sgn_y sgn ρ_y ε_t1 (euc4SndCLM z)) 1| ≤
                  ‖r2b_09b_fiberMap sgn_y sgn ρ_y ε_t1 (euc4SndCLM z)‖ :=
                Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ 1
              exact mul_lt_mul_of_pos_left (h1.trans_lt (r2b_09b_fiberMap_norm_lt hρ0 hp.hεt1_pos hεt1_le hzKH.2)) hσ0
            have hm_le : max v1_s (-δ_t) = -m_negA := by
              dsimp only [m_negA]; rw [show isB = false from hBf]; simp only [↓reduceIte]
              rcases le_total v1_s (-δ_t) with hle | hle
              · rw [max_eq_right hle, min_eq_right (by linarith only [hle])]
              · rw [max_eq_left hle, min_eq_left (by linarith only [hle])]; ring
            linarith only [hc1, (abs_lt.mp hfib1).2, hσ_negA, hmnegA_pos, hm_le]
          · push Not at h25
            have hsh := congrArg euc4SndCLM (r2b_09c_Fin_eq_A_par_shrink isB sgn_y sgn r_near c_Lam φ
              o_y ρ_y τ s c₀ δ_t σ_tiny ε_t1 h25.le)
            dsimp only [r2b_09c_Fin, childA_A_par] at hsh
            rw [r2b_09c_snd_euc2Prod, r2b_09c_snd_euc2Prod, r2b_09c_snd_euc2Prod] at hsh
            rw [hsh]
            change o_y + (if sgn_y then -ρ_y else ρ_y) * _ < 0
            have hσb := childA_sigmaProf_bounds hσ0 hσ1 ‖euc4FstCLM z‖
            exact hApar_negA hBf _ (hwC_bounds (lt_of_lt_of_le hσ0 hσb.1) hσb.2 hzKH.2).1
      · push Not at h29
        rw [hFloc_out z h29]
        have hQb := B.hQ_bounds z h29.le hzKH.1 hzKH.2
        refine ⟨?_, ?_, ?_⟩
        · dsimp only [F_out]; rw [childA_A_par_fst_norm]; exact hQb.1
        · dsimp only [F_out, childA_A_par]; rw [r2b_09c_snd_euc2Prod]
          exact hApar_bd _ hQb.2.2.1
        · intro hBf
          dsimp only [F_out, childA_A_par]; rw [r2b_09c_snd_euc2Prod]
          change o_y + (if sgn_y then -ρ_y else ρ_y) * _ < 0
          exact hApar_negA hBf _ hQb.2.2.1
    hF_taper_core_inj := by
      intro u₁ _hu₁ u₂ _hu₂ hEq
      have hz1 : euc2ProdToEuc4 (u₁.1, 0) ∈ {z : Euc4 | ‖euc4FstCLM z‖ ≤ 1 ∧ ‖euc4SndCLM z‖ ≤ 1} :=
        ⟨by rw [r2b_09c_fst_euc2Prod]; exact mem_closedBall_zero_iff.mp u₁.2,
         by rw [r2b_09c_snd_euc2Prod, norm_zero]; norm_num⟩
      have hz2 : euc2ProdToEuc4 (u₂.1, 0) ∈ {z : Euc4 | ‖euc4FstCLM z‖ ≤ 1 ∧ ‖euc4SndCLM z‖ ≤ 1} :=
        ⟨by rw [r2b_09c_fst_euc2Prod]; exact mem_closedBall_zero_iff.mp u₂.2,
         by rw [r2b_09c_snd_euc2Prod, norm_zero]; norm_num⟩
      dsimp only at hEq
      rw [hFcap_eq _ (hKH_Ueq hz1), hFcap_eq _ (hKH_Ueq hz2)] at hEq
      have hCross : ∀ a b : ClosedD2, ‖(a : Euc 2)‖ ≤ 29 / 32 → 29 / 32 < ‖(b : Euc 2)‖ →
          F_local (euc2ProdToEuc4 (a.1, 0)) = F_local (euc2ProdToEuc4 (b.1, 0)) → False := by
        intro a b ha hb hE
        rw [hFloc_in _ (by rw [r2b_09c_fst_euc2Prod]; linarith),
          hFloc_out _ (by rw [r2b_09c_fst_euc2Prod]; exact hb)] at hE
        have hn := congrArg (fun z : Euc4 => ‖euc4FstCLM z‖) hE
        dsimp only [F_in, F_out, r2b_09c_Fin] at hn
        rw [r2b_09c_fst_euc2Prod, r2b_09c_fst_euc2Prod,
          norm_childA_H2D hrn_34 hrn_lt1 hcLam_pos hcLam_le1m (by linarith only [ha]),
          childA_A_par_fst_norm] at hn
        have hle : childA_rhoRad r_near c_Lam ‖(a : Euc 2)‖ ≤ childA_lam c_Lam (29 / 32) := by
          have h1 := (childA_rhoRad_strictMono hrn_34 hrn_lt1 hcLam_pos hcLam_le1m).monotone ha
          rwa [childA_rhoRad_eq_lam (r := 29 / 32) (by norm_num) (by norm_num)] at h1
        have hgt := B.hQ_core_gt b.1 hb (mem_closedBall_zero_iff.mp b.2)
        linarith only [hn, hle, hgt]
      by_cases h1 : ‖(u₁ : Euc 2)‖ ≤ 29 / 32
      · by_cases h2 : ‖(u₂ : Euc 2)‖ ≤ 29 / 32
        · rw [hFloc_in _ (by rw [r2b_09c_fst_euc2Prod]; linarith only [h1]),
            hFloc_in _ (by rw [r2b_09c_fst_euc2Prod]; linarith only [h2])] at hEq
          have hf := congrArg euc4FstCLM hEq
          dsimp only [F_in, r2b_09c_Fin] at hf
          simp only [r2b_09c_fst_euc2Prod] at hf
          exact Subtype.ext (childA_H2D_injOn hrn_34 hrn_lt1 hcLam_pos hcLam_le1m
            (by change ‖(u₁ : Euc 2)‖ ≤ 61 / 64; linarith only [h1])
            (by change ‖(u₂ : Euc 2)‖ ≤ 61 / 64; linarith only [h2]) hf)
        · exact (hCross u₁ u₂ h1 (lt_of_not_ge h2) hEq).elim
      · by_cases h2 : ‖(u₂ : Euc 2)‖ ≤ 29 / 32
        · exact (hCross u₂ u₁ h2 (lt_of_not_ge h1) hEq.symm).elim
        · push Not at h1 h2
          rw [hFloc_out _ (by rw [r2b_09c_fst_euc2Prod]; exact h1),
            hFloc_out _ (by rw [r2b_09c_fst_euc2Prod]; exact h2)] at hEq
          have hQeq : Q (euc2ProdToEuc4 (u₁.1, 0)) = Q (euc2ProdToEuc4 (u₂.1, 0)) :=
            childA_A_par_injective sgn_y o_y hρ0.ne' hEq
          exact Subtype.ext (B.hQ_core_inj
            ⟨h1.le, mem_closedBall_zero_iff.mp u₁.2⟩ ⟨h2.le, mem_closedBall_zero_iff.mp u₂.2⟩ hQeq)
    hF_taper_clear_body := by
      intro p hp19 hp1
      set z := handleToEuc4 p
      have hzKH := hp_KH p
      have hx19 : 19 / 32 < ‖euc4FstCLM z‖ := by
        dsimp only [z, handleToEuc4]; rw [r2b_09c_fst_euc2Prod]; exact hp19
      have hx1 : ‖euc4FstCLM z‖ < 1 := by
        dsimp only [z, handleToEuc4]; rw [r2b_09c_fst_euc2Prod]; exact hp1
      change M_opp.disc.extMap (F_cap z) ∉ Z_body
      rw [hFcap_eq z (hKH_Ueq hzKH)]
      by_cases h25 : ‖euc4FstCLM z‖ ≤ 25 / 32
      · -- Zone 2 (`19/32 < ‖x‖ ≤ 25/32`): 3-leg `C`-curve corridor clearance!
        rw [hFloc_in z (by linarith only [h25])]
        have hF_u : r_near < ‖euc4FstCLM (F_in z)‖ ∧ ‖euc4FstCLM (F_in z)‖ ≤ r_cor_hi := by
          dsimp only [F_in, r2b_09c_Fin]
          rw [r2b_09c_fst_euc2Prod, norm_childA_H2D hrn_34 hrn_lt1 hcLam_pos hcLam_le1m (by linarith only [h25])]
          constructor
          · exact (childA_rhoRad_at_19_32 r_near c_Lam).symm.trans_lt
              (childA_rhoRad_strictMono hrn_34 hrn_lt1 hcLam_pos hcLam_le1m hx19)
          · rw [childA_rhoRad_on_mid hx19.le h25]
            nlinarith only [hx19, h25, hcLam_pos, hcLam_gap]
        have hF_v_le1 : ‖euc4SndCLM (F_in z)‖ ≤ 1 := by
          dsimp only [F_in, r2b_09c_Fin]; rw [r2b_09c_snd_euc2Prod, childA_sigmaProf_eq_tiny h25]
          have htri := norm_add_le (childA_cCurvePath isB v0_s v1_s c₀ δ_t ‖euc4FstCLM z‖)
            (σ_tiny • r2b_09b_fiberMap sgn_y sgn ρ_y ε_t1 (euc4SndCLM z))
          have hc_le : ‖childA_cCurvePath isB v0_s v1_s c₀ δ_t ‖euc4FstCLM z‖‖ ≤ M_curve := by
            have hsq := childA_cCurvePath_norm_sq_le isB (v1_s := v1_s) hc_b.1 hv0_nn hv0_lt_c0.le hδt0 ‖euc4FstCLM z‖
            have hMsq : M_curve ^ 2 = c₀ ^ 2 + max (v1_s ^ 2) (δ_t ^ 2) := Real.sq_sqrt (by positivity)
            nlinarith only [hsq, hMsq, hMcurve_nn, norm_nonneg (childA_cCurvePath isB v0_s v1_s c₀ δ_t ‖euc4FstCLM z‖)]
          have hfib_lt : ‖σ_tiny • r2b_09b_fiberMap sgn_y sgn ρ_y ε_t1 (euc4SndCLM z)‖ < σ_tiny * ρ_y := by
            rw [norm_smul, Real.norm_of_nonneg hσ0.le]
            exact mul_lt_mul_of_pos_left (r2b_09b_fiberMap_norm_lt hρ0 hp.hεt1_pos hεt1_le hzKH.2) hσ0
          linarith only [htri, hc_le, hfib_lt, hσ_cb, hcb_le1]
        have hF_v_th : euc4SndCLM (F_in z) ∈ Metric.thickening δ_cor (r2bChildACCurve2D isB v0_s v1_s c₀ δ_t) := by
          rw [Metric.mem_thickening_iff]
          refine ⟨childA_cCurvePath isB v0_s v1_s c₀ δ_t ‖euc4FstCLM z‖,
            childA_cCurvePath_mem_curve isB (v1_s := v1_s) hc_b.1 hv0_lt_c0.le hδt0 _, ?_⟩
          dsimp only [F_in, r2b_09c_Fin]
          rw [r2b_09c_snd_euc2Prod, childA_sigmaProf_eq_tiny h25, dist_eq_norm, add_sub_cancel_left,
            norm_smul, Real.norm_of_nonneg hσ0.le]
          exact (mul_lt_mul_of_pos_left (r2b_09b_fiberMap_norm_lt hρ0 hp.hεt1_pos hεt1_le hzKH.2) hσ0).trans_le hσ_cor
        let p_img : StandardHandle :=
          (⟨euc4FstCLM (F_in z), mem_closedBall_zero_iff.mpr (hF_u.2.trans hrcor_b.2.le)⟩,
           ⟨euc4SndCLM (F_in z), mem_closedBall_zero_iff.mpr hF_v_le1⟩)
        have hpimg_eq : M_opp.disc.extMap (F_in z) = M_opp.disc.framing p_img := by
          rw [← M_opp.disc.extMap_eq p_img]
          exact congrArg M_opp.disc.extMap (r2b_09c_euc2Prod_fst_snd (F_in z)).symm
        rw [hpimg_eq]
        exact Set.disjoint_left.mp hCor_disj ⟨p_img, ⟨hF_u.1, hF_u.2, hF_v_th⟩, rfl⟩
      · push Not at h25
        by_cases h29 : ‖euc4FstCLM z‖ ≤ 29 / 32
        · -- Zone 3 (`25/32 < ‖x‖ ≤ 29/32`): fiber-expansion annulus in `C_opp` vertical `τ`-slab!
          rw [hFloc_in z (by linarith only [h29])]
          dsimp only [F_in]
          rw [r2b_09c_Fin_eq_A_par_shrink isB sgn_y sgn r_near c_Lam φ o_y ρ_y τ s c₀ δ_t σ_tiny ε_t1 h25.le]
          set q_C : Euc4 := euc2ProdToEuc4
            (swarmPuncDiskDiffeo2D.toEquiv.symm (childA_H2D r_near c_Lam φ (euc4FstCLM z)),
             WithLp.toLp 2 ![8 * τ, 8 * s] +
               childA_sigmaProf σ_tiny 1 ‖euc4FstCLM z‖ • r2b_09b_wInOff ε_t1 sgn (euc4SndCLM z))
          have hqC_fst : ‖euc4FstCLM q_C‖ = childA_rhoRad r_near c_Lam ‖euc4FstCLM z‖ := by
            dsimp only [q_C]; rw [r2b_09c_fst_euc2Prod]
            have h1 : ‖swarmPuncDiskDiffeo2D.toEquiv (swarmPuncDiskDiffeo2D.toEquiv.symm
                (childA_H2D r_near c_Lam φ (euc4FstCLM z)))‖ = ‖childA_H2D r_near c_Lam φ (euc4FstCLM z)‖ := by
              rw [swarmPuncDiskDiffeo2D.toEquiv.apply_symm_apply]
            rw [norm_swarmPuncDiskDiffeo2D] at h1
            rw [h1, norm_childA_H2D hrn_34 hrn_lt1 hcLam_pos hcLam_le1m (by linarith only [h29])]
          have hqC_gt : r_near < ‖euc4FstCLM q_C‖ := by
            rw [hqC_fst]
            exact (childA_rhoRad_at_19_32 r_near c_Lam).symm.trans_lt
              (childA_rhoRad_strictMono hrn_34 hrn_lt1 hcLam_pos hcLam_le1m hx19)
          have hqC_le : ‖euc4FstCLM q_C‖ ≤ 1 - c_Lam / 64 := by
            rw [hqC_fst]
            have h1 := (childA_rhoRad_strictMono hrn_34 hrn_lt1 hcLam_pos hcLam_le1m).monotone h29
            rw [childA_rhoRad_eq_lam (r := 29 / 32) (by norm_num) (by norm_num),
              childA_lam_linear (c_Lam := c_Lam) (r := 29 / 32) (by norm_num)] at h1
            linarith only [h1, hcLam_pos]
          have hσb := childA_sigmaProf_bounds hσ0 hσ1 ‖euc4FstCLM z‖
          have hwC := hwC_bounds (lt_of_lt_of_le hσ0 hσb.1) hσb.2 hzKH.2
          have hqC_snd : euc4SndCLM q_C = WithLp.toLp 2 ![8 * τ, 8 * s] +
              childA_sigmaProf σ_tiny 1 ‖euc4FstCLM z‖ • r2b_09b_wInOff ε_t1 sgn (euc4SndCLM z) := by
            dsimp only [q_C]; exact r2b_09c_snd_euc2Prod _ _
          have hcol : M_opp.disc.extMap (childA_A_par sgn_y o_y ρ_y q_C) = (G.C y_opp).disc.extMap q_C :=
            r2b_09c_C_opp_extMap_eq_M_opp_A_par sep G y (q := q_C)
              (hrn_b.1.trans hqC_gt.le) (by linarith only [hqC_le, hcLam_pos])
              (by rw [hqC_snd]; linarith only [hwC.1])
          rw [hcol]
          exact Spec.hMiddle_clear_body x j q_C hqC_gt hqC_le
            (by rw [hqC_snd]; exact hwC.1)
            (by rw [hqC_snd]; exact lt_of_le_of_lt hwC.2 hδτ_gt)
        · -- Zone 4 (`29/32 < ‖x‖ < 1`): straightened collar entry in `C_opp` vertical `τ`-slab!
          push Not at h29
          rw [hFloc_out z h29]
          dsimp only [F_out]
          have hQb := B.hQ_bounds z h29.le hzKH.1 hzKH.2
          have hcol : M_opp.disc.extMap (childA_A_par sgn_y o_y ρ_y (Q z)) = (G.C y_opp).disc.extMap (Q z) :=
            r2b_09c_C_opp_extMap_eq_M_opp_A_par sep G y (q := Q z)
              (hrn_b.1.trans hQb.1.le) hQb.2.1.le (by linarith only [hQb.2.2.1])
          rw [hcol]
          exact Spec.hEntry_clear_body x j z h29 hx1 hzKH.2
  }⟩

#print axioms cdxAstra25_modelTaper_of_local_spec
end Poincare4DModern.Core
