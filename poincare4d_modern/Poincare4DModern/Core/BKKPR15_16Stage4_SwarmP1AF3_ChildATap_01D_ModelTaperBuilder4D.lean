import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildATap_01_SmoothTaperMap4D

/-!
# Frontier #3 `Sub2.5` `ChildA` Taper — Module 01D: 2-Zone `R2BChildAModelTaperData` Constructor
(`BKKPR15_16Stage4_SwarmP1AF3_ChildATap_01D_ModelTaperBuilder4D`)

Builds literal `R2BChildAModelTaperData Spec x j δ_t δ_w` from `childATap_exists_glued_taper_map`
(`ChildATap_01`) using ONLY the 5 minimal normal-shrink-first margin inequalities and 2 `Z_body`
clearance zones:
- **Zone I (`19/32 < ‖x‖ ≤ 236/256`)**: ENTIRELY inside the `δ_cor`-thickened 3-leg `C`-curve
  corridor (`r2bChildACCurve2D`), discharged by `hCor_disj`.
- **Zone II (`236/256 < ‖x‖ < 1`)**: outer radial-gap entry avoiding own shell, discharged by
  `Spec.hEntry_and_corridor_clear_body` Part 2 (`hEntry_clear`).

Requires **ZERO vertical `τ`-slab clearance** (`hVerticalSlab_clear_body`), ZERO `δ_τ`, and ZERO `η_ext`!
All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section ChildATapModelTaperBuilder

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

set_option maxHeartbeats 1200000 in
/-- **2-Zone `R2BChildAModelTaperData` Constructor (`childATap_modelTaperData_of_margins`)**:
Given `Spec : R2BSub25ChildAShellSpec Body`, a `cb : ChildATapCollarBounds (Spec.tr_opp y)`, and ONLY
the 5 minimal normal-shrink-first margin inequalities (NO vertical `τ`-slab clearance!),
unconditionally builds literal `R2BChildAModelTaperData Spec x j δ_t δ_w`! -/
theorem childATap_modelTaperData_of_margins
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
    (Spec : R2BSub25ChildAShellSpec Body)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (j : Fin (Body.branch x).genus)
    {δ_t δ_w c_Lam r_cor_hi δ_cor : ℝ}
    (cb : ChildATapCollarBounds (Spec.tr_opp ((Body.branch x).target j)))
    (hδt0 : 0 < δ_t) (hδt_lt : δ_t < Spec.δ_t_max x j)
    (hδw0 : 0 < δ_w)
    (hcLam0 : 0 < c_Lam)
    (hcLam_inj : c_Lam ≤ 1 / (16 * (1 + cb.M_H / cb.a_min) ^ 2))
    (hcLam_rn : c_Lam ≤ 1 - Spec.r_near x j)
    (ht_δH : Spec.ε_s x j + 4 * Spec.ε_t0 x j ≤ cb.δ_H)
    (ht_cLam : cb.M_H * (Spec.ε_s x j + 4 * Spec.ε_t0 x j) ≤ c_Lam / 64)
    (hrcor_lo : max (1 - (cb.a_min / 2) * ((15 / 16 : ℝ) * Spec.ε_s x j)) (1 - c_Lam / 32) ≤ r_cor_hi)
    (hrcor_hi : r_cor_hi < 1)
    (hCor_margin :
      let y := (Body.branch x).target j
      let t_y := s2bParBranchTorusIdx y
      let ρ_y := S1.parTorusRho t_y.1 t_y.2.1 t_y.2.2
      ρ_y * (cb.M_H * (Spec.ε_s x j + 4 * Spec.ε_t0 x j)) < δ_cor)
    (hCor_disj :
      let y := (Body.branch x).target j
      let t_y := s2bParBranchTorusIdx y
      let l_y := r2bChildATargetLabel sep y
      let isB := y.2.1.isRight
      let α_y := S1.parTorusAlpha t_y.1 t_y.2.1 t_y.2.2
      let ρ_y := S1.parTorusRho t_y.1 t_y.2.1 t_y.2.2
      let sgn_y := S1.parTorusSgn t_y.1 t_y.2.1 t_y.2.2
      let o_y : ℝ := if isB then 8 * α_y else -(8 * α_y)
      let v0_s : ℝ := ρ_y * (8 * Spec.τ_star x j)
      let v1_s : ℝ := o_y + (if sgn_y then -ρ_y else ρ_y) * (8 * Spec.s_star x j)
      let M_opp := r2bChildAMOppCap sep l_y isB
      let Z_body : Set M := ⋃ z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq, (Body.branch z).bodyEnv
      Disjoint
        (M_opp.disc.framing '' {p : StandardHandle |
          Spec.r_near x j < ‖(p.1 : Euc 2)‖ ∧ ‖(p.1 : Euc 2)‖ ≤ r_cor_hi ∧
          (p.2 : Euc 2) ∈ Metric.thickening δ_cor (r2bChildACCurve2D isB v0_s v1_s (Spec.c₀ x j) δ_t)})
        Z_body)
    (hParRoom :
      let y := (Body.branch x).target j
      let t_y := s2bParBranchTorusIdx y
      let isB := y.2.1.isRight
      let α_y := S1.parTorusAlpha t_y.1 t_y.2.1 t_y.2.2
      let ρ_y := S1.parTorusRho t_y.1 t_y.2.1 t_y.2.2
      let sgn_y := S1.parTorusSgn t_y.1 t_y.2.1 t_y.2.2
      let o_y : ℝ := if isB then 8 * α_y else -(8 * α_y)
      let v1_s : ℝ := o_y + (if sgn_y then -ρ_y else ρ_y) * (8 * Spec.s_star x j)
      (∀ w : Euc 2, ‖w‖ < 15 / 16 →
        ‖(WithLp.toLp 2 ![ρ_y * w 0, o_y + (if sgn_y then -ρ_y else ρ_y) * w 1] : Euc 2)‖ ≤ Spec.c_bound x j) ∧
      (isB = false → ∀ w : Euc 2, ‖w‖ < 15 / 16 →
        o_y + (if sgn_y then -ρ_y else ρ_y) * w 1 < 0) ∧
      (Spec.c₀ x j ^ 2 + max (v1_s ^ 2) (Spec.δ_t_max x j ^ 2) < Spec.c_bound x j ^ 2)) :
    Nonempty (R2BChildAModelTaperData Spec x j δ_t δ_w) := by
  dsimp only at hCor_margin hCor_disj hParRoom
  let y := (Body.branch x).target j
  set y_opp := s2bOppBranch y
  set t_y := s2bParBranchTorusIdx y
  set l_y := r2bChildATargetLabel sep y
  set isB := y.2.1.isRight
  set M_opp := r2bChildAMOppCap sep l_y isB
  set α_y := S1.parTorusAlpha t_y.1 t_y.2.1 t_y.2.2
  set ρ_y := S1.parTorusRho t_y.1 t_y.2.1 t_y.2.2
  set sgn_y := S1.parTorusSgn t_y.1 t_y.2.1 t_y.2.2
  set o_y : ℝ := if isB then 8 * α_y else -(8 * α_y)
  set τ := Spec.τ_star x j; set φ := Spec.φ_star x j; set s := Spec.s_star x j
  set ε_s := Spec.ε_s x j; set ε_t0 := Spec.ε_t0 x j; set ε_t1 := Spec.ε_t1 x j
  set sgn := Spec.sgn x j
  set v0_s : ℝ := ρ_y * (8 * τ)
  set v1_s : ℝ := o_y + (if sgn_y then -ρ_y else ρ_y) * (8 * s)
  set r_near := Spec.r_near x j; set c_bound := Spec.c_bound x j
  set c₀ := Spec.c₀ x j; set δ_t_max := Spec.δ_t_max x j
  set Z_body : Set M := ⋃ z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq, (Body.branch z).bodyEnv
  have hp := Spec.hp_params x j
  have hτ_pos : 0 < τ := Spec.hτ_pos x j
  have hτ_tight : |τ| ≤ 1 / 32 := Spec.hτ_tight x j
  have hs_tight : |s| ≤ 1 / 64 := Spec.hs_tight x j
  have hεt0_le : ε_t0 ≤ ε_s / 16 := hp.hεt0_le.trans hp.hεt1_le
  have hεt1_le : ε_t1 ≤ 1 / 1024 := by linarith [hp.hεt1_le, hp.hεs_le]
  have hρ0 : 0 < ρ_y := (S1.parTorus_bounds t_y.1 t_y.2.1 t_y.2.2).2.1
  have hrn_b := Spec.hr_near_bounds x j
  have hrn_34 : 3 / 4 ≤ r_near := (le_max_right _ _).trans hrn_b.1
  have hrn_lt1 : r_near < 1 := hrn_b.2
  have hc_b := Spec.hc_bounds x j
  have hcb_le1 : c_bound ≤ 1 := by
    have h1 : c_bound ≤ if isB = true then outCaps.toF3S2.deltaInjA l_y else 3 / 4 := hc_b.2.2.1
    by_cases hB : isB = true
    · simp only [hB, ↓reduceIte] at h1
      exact h1.trans ((outCaps.toF3S2.deltaInjA_le l_y).trans (by norm_num))
    · rw [ite_eq_right_iff.mpr (fun ht => (hB ht).elim)] at h1; linarith only [h1]
  have hC0_ge4 : (4 : ℝ) ≤ cb.M_H / cb.a_min := by rw [le_div_iff₀ cb.ha_pos]; linarith [cb.hM_ge4]
  have hcLam_half : c_Lam ≤ 1 / 2 := by
    have hden : (2 : ℝ) ≤ 16 * (1 + cb.M_H / cb.a_min) ^ 2 := by nlinarith
    exact hcLam_inj.trans ((div_le_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith))
  have hv0_nn : 0 ≤ v0_s := by dsimp only [v0_s]; positivity
  obtain ⟨hv0_lt_c0, hEntry_clear, _⟩ := Spec.hEntry_and_corridor_clear_body x j
  obtain ⟨hApar_bd, hApar_negA, hCurve_sq⟩ := hParRoom
  have hv1_negA : isB = false → v1_s < 0 := fun hBf => by
    have hwn : ‖(WithLp.toLp 2 ![8 * τ, 8 * s] : Euc 2)‖ < 15 / 16 := by
      have h1 := childATap_wShrink_norm_lt_13_16 hτ_tight hs_tight hp.hεt1_pos hεt1_le sgn zero_lt_one le_rfl 0
        (y := 0) (by simp)
      rw [childATap_wShrink_at_zero_y] at h1; linarith
    simpa [v1_s] using hApar_negA hBf _ hwn
  set M_curve : ℝ := Real.sqrt (c₀ ^ 2 + max (v1_s ^ 2) (δ_t ^ 2))
  have hMcurve_nn : 0 ≤ M_curve := Real.sqrt_nonneg _
  have hMcurve_lt : M_curve < c_bound := by
    have hδsq : δ_t ^ 2 ≤ δ_t_max ^ 2 := by nlinarith only [hδt0, hδt_lt]
    have hlt_sq : c₀ ^ 2 + max (v1_s ^ 2) (δ_t ^ 2) < c_bound ^ 2 :=
      lt_of_le_of_lt (by linarith only [max_le_max_left (v1_s ^ 2) hδsq]) hCurve_sq
    have hcb0 : 0 < c_bound := lt_trans hc_b.1 hc_b.2.1
    have hsq_eq : M_curve ^ 2 = c₀ ^ 2 + max (v1_s ^ 2) (δ_t ^ 2) := Real.sq_sqrt (by positivity)
    nlinarith only [hMcurve_nn, hcb0, hsq_eq, hlt_sq]
  set δ_cor_rem : ℝ := δ_cor - ρ_y * (cb.M_H * (ε_s + 4 * ε_t0))
  have hδcor_rem0 : 0 < δ_cor_rem := by dsimp only [δ_cor_rem]; linarith only [hCor_margin]
  have hδcor_rem_le : δ_cor_rem ≤ δ_cor := by
    have hMH0 : 0 ≤ cb.M_H := by linarith [cb.hM_ge1]
    have hε0 : 0 ≤ ε_s + 4 * ε_t0 := by linarith [hp.hεs0, hp.hεt0_pos]
    have h1 : 0 ≤ ρ_y * (cb.M_H * (ε_s + 4 * ε_t0)) := by positivity
    dsimp only [δ_cor_rem]; linarith only [h1]
  set m_negA : ℝ := if isB = false then min (-v1_s) δ_t else 1
  have hmnegA_pos : 0 < m_negA := by
    dsimp only [m_negA]; split_ifs with hBf
    · exact lt_min (by linarith [hv1_negA hBf]) hδt0
    · norm_num
  -- Choose `σ_tiny ∈ (0, 1]` AFTER `δ_t, δ_w, δ_cor` (normal-shrink-first!)
  set σ_tiny : ℝ :=
    min 1 (min (δ_w / ρ_y) (min (δ_cor_rem / ρ_y) (min ((c_bound - M_curve) / ρ_y) (m_negA / (2 * ρ_y)))))
  have hσ0 : 0 < σ_tiny :=
    lt_min zero_lt_one (lt_min (div_pos hδw0 hρ0)
      (lt_min (div_pos hδcor_rem0 hρ0) (lt_min (div_pos (by linarith) hρ0) (div_pos hmnegA_pos (by positivity)))))
  have hσ1 : σ_tiny ≤ 1 := min_le_left _ _
  have hσ_dw : σ_tiny * ρ_y ≤ δ_w :=
    (le_div_iff₀ hρ0).mp ((min_le_right _ _).trans (min_le_left _ _))
  have hσ_cor : σ_tiny * ρ_y ≤ δ_cor_rem :=
    (le_div_iff₀ hρ0).mp ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hσ_cb : σ_tiny * ρ_y ≤ c_bound - M_curve :=
    (le_div_iff₀ hρ0).mp ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hσ_negA : σ_tiny * ρ_y ≤ m_negA / 2 := by
    have h1 : σ_tiny ≤ m_negA / (2 * ρ_y) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have h2 := (le_div_iff₀ (by positivity : 0 < 2 * ρ_y)).mp h1
    linarith
  obtain ⟨GM⟩ := childATap_exists_glued_taper_map (c₀ := c₀) (δ_t := δ_t) (o_y := o_y)
    cb sgn_y sgn hp hτ_tight hs_tight
    hrn_34 hrn_lt1 hcLam0 hcLam_inj hcLam_rn ht_δH ht_cLam hσ0 hσ1 hρ0
  set Q := childATap_Q_out (Spec.tr_opp y) τ φ s ε_s ε_t0 ε_t1 sgn σ_tiny c_Lam
  have hQ_snd_lt : ∀ z : Euc4, 29 / 32 ≤ ‖euc4FstCLM z‖ → ‖euc4FstCLM z‖ ≤ 1 → ‖euc4SndCLM z‖ ≤ 1 →
      ‖euc4SndCLM (Q z)‖ < 15 / 16 := fun z hz1 hz2 hz3 => by
    have hQb := childATap_Q_out_bounds (sgn := sgn) cb hp hτ_tight hs_tight hσ0 hσ1 hcLam0 hcLam_half
      hcLam_rn ht_δH ht_cLam hz1 hz2 hz3
    have hws := childATap_wShrink_norm_lt_13_16 hτ_tight hs_tight hp.hεt1_pos hεt1_le sgn hσ0 hσ1 ‖euc4FstCLM z‖ hz3
    have htri : ‖euc4SndCLM (Q z)‖ ≤
        ‖euc4SndCLM (Q z) - childATap_wShrink τ s ε_t1 sgn σ_tiny ‖euc4FstCLM z‖ (euc4SndCLM z)‖ +
        ‖childATap_wShrink τ s ε_t1 sgn σ_tiny ‖euc4FstCLM z‖ (euc4SndCLM z)‖ := by
      have := norm_add_le (euc4SndCLM (Q z) - childATap_wShrink τ s ε_t1 sgn σ_tiny ‖euc4FstCLM z‖ (euc4SndCLM z))
        (childATap_wShrink τ s ε_t1 sgn σ_tiny ‖euc4FstCLM z‖ (euc4SndCLM z))
      rwa [sub_add_cancel] at this
    linarith only [htri, hQb.2.2.2, hws, ht_cLam, hcLam_half]
  have hFin_snd_le : ∀ z : Euc4, ‖euc4SndCLM z‖ ≤ 1 →
      ‖euc4SndCLM (childATap_Fin isB sgn_y sgn r_near c_Lam φ v0_s v1_s c₀ δ_t σ_tiny ρ_y ε_t1 z)‖ ≤ c_bound := fun z hy => by
    unfold childATap_Fin; rw [childATap_snd_euc2Prod_eq]
    have htri := norm_add_le (childA_cCurvePath isB v0_s v1_s c₀ δ_t ‖euc4FstCLM z‖)
      (σ_tiny • childATap_fiberMap sgn_y sgn ρ_y ε_t1 (euc4SndCLM z))
    have hc_le : ‖childA_cCurvePath isB v0_s v1_s c₀ δ_t ‖euc4FstCLM z‖‖ ≤ M_curve := by
      have hsq := childA_cCurvePath_norm_sq_le isB (v1_s := v1_s) hc_b.1 hv0_nn hv0_lt_c0.le hδt0 ‖euc4FstCLM z‖
      have hMsq : M_curve ^ 2 = c₀ ^ 2 + max (v1_s ^ 2) (δ_t ^ 2) := Real.sq_sqrt (by positivity)
      nlinarith only [hsq, hMsq, hMcurve_nn, norm_nonneg (childA_cCurvePath isB v0_s v1_s c₀ δ_t ‖euc4FstCLM z‖)]
    have hfib_le : ‖σ_tiny • childATap_fiberMap sgn_y sgn ρ_y ε_t1 (euc4SndCLM z)‖ ≤ σ_tiny * ρ_y := by
      rw [norm_smul, Real.norm_of_nonneg hσ0.le]
      exact mul_le_mul_of_nonneg_left (childATap_fiberMap_norm_le sgn_y sgn hρ0 hp.hεt1_pos hεt1_le hy) hσ0.le
    linarith only [htri, hc_le, hfib_le, hσ_cb]
  have hp_norm : ∀ p : StandardHandle, ‖euc4FstCLM (handleToEuc4 p)‖ ≤ 1 ∧ ‖euc4SndCLM (handleToEuc4 p)‖ ≤ 1 := fun p =>
    ⟨by rw [handleToEuc4, childATap_fst_euc2Prod_eq]; exact mem_closedBall_zero_iff.mp p.1.2,
     by rw [handleToEuc4, childATap_snd_euc2Prod_eq]; exact mem_closedBall_zero_iff.mp p.2.2⟩
  refine ⟨{
    F_cap := GM.F_cap
    θ_rot := φ + Real.pi
    ρ_rad := childA_rhoRad r_near c_Lam
    hF_cd := GM.hF_cd
    hF_bij := GM.hF_bij
    hF_maps := fun p => by
      refine ⟨(GM.hF_fst_lt1 p).le, ?_⟩
      set z := handleToEuc4 p; have hz := hp_norm p
      by_cases h29 : ‖euc4FstCLM z‖ ≤ 29 / 32
      · rw [GM.hF_in z (by linarith) hz.2]; exact (hFin_snd_le z hz.2).trans hcb_le1
      · push Not at h29
        rw [GM.hF_out z h29 hz.1 hz.2]
        dsimp only [childA_A_par]; rw [childATap_snd_euc2Prod_eq]
        exact (hApar_bd _ (hQ_snd_lt z h29.le hz.1 hz.2)).trans hcb_le1
    hF_open := fun p _ => GM.hF_fst_lt1 p
    hF_bdy := fun q => by
      set z := handleToEuc4 q.1; have hz := hp_norm q.1
      have hxn : ‖euc4FstCLM z‖ = 1 := by
        dsimp only [z, handleToEuc4]; rw [childATap_fst_euc2Prod_eq]; exact mem_sphere_zero_iff_norm.mp q.2
      rw [GM.hF_out z (by linarith) hz.1 hz.2]
      have hQb := childATap_Q_out_bounds (sgn := sgn) cb hp hτ_tight hs_tight hσ0 hσ1 hcLam0 hcLam_half
        hcLam_rn ht_δH ht_cLam (by linarith) hz.1 hz.2
      have hcol := r2b_09c_C_opp_extMap_eq_M_opp_A_par sep G y (q := Q z)
        (hrn_b.1.trans hQb.1.le) hQb.2.1.le (by linarith [hQ_snd_lt z (by linarith) hz.1 hz.2])
      have hV : s2bShellPinched isB τ φ s ε_s ε_t0 ε_t1 sgn (torusBasisAMap q) ∈ (Spec.tr_opp y).V_col := by
        rw [childA_shellPinched_at_basisA_eq_collarOutPt]
        have htb := childATap_tProf_bounds hp.hεs0 hp.hεt0_pos hεt0_le le_rfl q.1.2.1
        rw [childATap_tProf_at_one] at htb
        exact cb.hV_mem (by rw [norm_rotAngle2D, norm_neg, mem_sphere_zero_iff_norm.mp q.2])
          ((childA_wIn_norm_lt_13_16 hτ_tight hs_tight hp.hεt1_pos hεt1_le sgn
            (mem_closedBall_zero_iff.mp q.1.2.2)).le.trans (by norm_num))
          (by linarith [hp.hεs0]) (htb.2.trans ht_δH)
      have hQbdy : (G.C y_opp).disc.extMap (Q z) =
          (S1.t t_y.1).torusMap t_y.2.1 (s2bShellPinched isB τ φ s ε_s ε_t0 ε_t1 sgn (torusBasisAMap q)) := by
        change (G.C y_opp).disc.extMap (childATap_Q_out (Spec.tr_opp y) τ φ s ε_s ε_t0 ε_t1 sgn σ_tiny c_Lam (handleToEuc4 q.1)) = _
        rw [childATap_Q_out_at_attaching]; exact (Spec.tr_opp y).hCHinv _ hV
      exact hcol.trans (hQbdy.trans (Spec.hbA_shell x j q).symm)
    hρ_id := fun _ _ hr => childA_rhoRad_eq_id hr
    hρ_strictMono := (childA_rhoRad_strictMono hrn_34 hrn_lt1 hcLam0 hcLam_rn).strictMonoOn _
    hρ_end := childA_rhoRad_at_19_32 r_near c_Lam
    hF_inner_core := fun u hu => by
      rw [GM.hF_in _ (by rw [childATap_fst_euc2Prod_eq]; linarith) (by rw [childATap_snd_euc2Prod_eq, norm_zero]; norm_num)]
      unfold childATap_Fin
      rw [childATap_fst_euc2Prod_eq, childATap_snd_euc2Prod_eq,
        childA_H2D_eq_rot_of_le_25_32 (by linarith),
        childA_cCurvePath_eq_cent isB v0_s v1_s c₀ δ_t hu,
        childATap_fiberMap_zero, smul_zero, add_zero]
    hF_inner_fiber := fun p hp19 => by
      dsimp only
      set z := handleToEuc4 p; have hz := hp_norm p
      have hx19 : ‖euc4FstCLM z‖ ≤ 19 / 32 := by
        dsimp only [z, handleToEuc4]; rw [childATap_fst_euc2Prod_eq]; exact hp19
      rw [GM.hF_in z (by linarith) hz.2]
      change ‖euc4SndCLM (childATap_Fin isB sgn_y sgn r_near c_Lam φ v0_s v1_s c₀ δ_t σ_tiny ρ_y ε_t1 z) -
          r2bChildACentralVec isB δ_t‖ ≤ δ_w
      unfold childATap_Fin
      rw [childATap_snd_euc2Prod_eq, childA_cCurvePath_eq_cent isB v0_s v1_s c₀ δ_t hx19,
        add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hσ0.le]
      exact (mul_le_mul_of_nonneg_left (childATap_fiberMap_norm_le sgn_y sgn hρ0 hp.hεt1_pos hεt1_le hz.2) hσ0.le).trans hσ_dw
    hF_taper_bounds := fun p hp19 => by
      set z := handleToEuc4 p; have hz := hp_norm p
      have hx19 : 19 / 32 < ‖euc4FstCLM z‖ := by
        dsimp only [z, handleToEuc4]; rw [childATap_fst_euc2Prod_eq]; exact hp19
      by_cases h29 : ‖euc4FstCLM z‖ ≤ 29 / 32
      · rw [GM.hF_in z (by linarith) hz.2]
        refine ⟨?_, hFin_snd_le z hz.2, ?_⟩
        · unfold childATap_Fin
          rw [childATap_fst_euc2Prod_eq, norm_childA_H2D hrn_34 hrn_lt1 hcLam0 hcLam_rn (by linarith)]
          exact (childA_rhoRad_at_19_32 r_near c_Lam).symm.trans_lt
            (childA_rhoRad_strictMono hrn_34 hrn_lt1 hcLam0 hcLam_rn hx19)
        · intro hBf
          unfold childATap_Fin; rw [childATap_snd_euc2Prod_eq]
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          have hc1 : (childA_cCurvePath isB v0_s v1_s c₀ δ_t ‖euc4FstCLM z‖) 1 ≤ max v1_s (-δ_t) := by
            have h := childA_cCurvePath_snd_neg_of_false (v0_s := v0_s) (c₀ := c₀) (hv1_negA hBf) hδt0 ‖euc4FstCLM z‖
            rw [show isB = false from hBf]; exact h
          have hfib1 : |σ_tiny * (childATap_fiberMap sgn_y sgn ρ_y ε_t1 (euc4SndCLM z)) 1| ≤ σ_tiny * ρ_y := by
            rw [abs_mul, abs_of_pos hσ0]
            exact mul_le_mul_of_nonneg_left
              ((childATap_abs_coord_le_norm _ 1).trans (childATap_fiberMap_norm_le sgn_y sgn hρ0 hp.hεt1_pos hεt1_le hz.2))
              hσ0.le
          have hm_le : max v1_s (-δ_t) = -m_negA := by
            dsimp only [m_negA]; rw [show isB = false from hBf]; simp only [↓reduceIte]
            rcases le_total v1_s (-δ_t) with hle | hle
            · rw [max_eq_right hle, min_eq_right (by linarith)]
            · rw [max_eq_left hle, min_eq_left (by linarith)]; ring
          linarith only [hc1, (abs_le.mp hfib1).2, hσ_negA, hmnegA_pos, hm_le]
      · push Not at h29
        rw [GM.hF_out z h29 hz.1 hz.2]
        have hQb := childATap_Q_out_bounds (sgn := sgn) cb hp hτ_tight hs_tight hσ0 hσ1 hcLam0 hcLam_half
          hcLam_rn ht_δH ht_cLam h29.le hz.1 hz.2
        have hQs := hQ_snd_lt z h29.le hz.1 hz.2
        refine ⟨by rw [childA_A_par_fst_norm]; exact hQb.1,
          by dsimp only [childA_A_par]; rw [childATap_snd_euc2Prod_eq]; exact hApar_bd _ hQs,
          fun hBf => by dsimp only [childA_A_par]; rw [childATap_snd_euc2Prod_eq]; exact hApar_negA hBf _ hQs⟩
    hF_taper_core_inj := GM.hF_core_inj
    hF_taper_clear_body := fun p hp19 hp1 => by
      set z := handleToEuc4 p; have hz := hp_norm p
      have hx19 : 19 / 32 < ‖euc4FstCLM z‖ := by
        dsimp only [z, handleToEuc4]; rw [childATap_fst_euc2Prod_eq]; exact hp19
      have hx1 : ‖euc4FstCLM z‖ < 1 := by
        dsimp only [z, handleToEuc4]; rw [childATap_fst_euc2Prod_eq]; exact hp1
      change M_opp.disc.extMap (GM.F_cap z) ∉ Z_body
      by_cases h236 : ‖euc4FstCLM z‖ ≤ 236 / 256
      · -- **Zone I (`19/32 < ‖x‖ ≤ 236/256`)**: ENTIRELY inside the `δ_cor`-thickened 3-leg `C`-curve corridor!
        have hCor_mem : r_near < ‖euc4FstCLM (GM.F_cap z)‖ ∧ ‖euc4FstCLM (GM.F_cap z)‖ ≤ r_cor_hi ∧
            ‖euc4SndCLM (GM.F_cap z)‖ ≤ 1 ∧
            euc4SndCLM (GM.F_cap z) ∈ Metric.thickening δ_cor (r2bChildACCurve2D isB v0_s v1_s c₀ δ_t) := by
          by_cases h29 : ‖euc4FstCLM z‖ ≤ 29 / 32
          · rw [GM.hF_in z (by linarith) hz.2]
            have hF_u1 : r_near < ‖euc4FstCLM (childATap_Fin isB sgn_y sgn r_near c_Lam φ v0_s v1_s c₀ δ_t σ_tiny ρ_y ε_t1 z)‖ := by
              unfold childATap_Fin; rw [childATap_fst_euc2Prod_eq, norm_childA_H2D hrn_34 hrn_lt1 hcLam0 hcLam_rn (by linarith)]
              exact (childA_rhoRad_at_19_32 r_near c_Lam).symm.trans_lt
                (childA_rhoRad_strictMono hrn_34 hrn_lt1 hcLam0 hcLam_rn hx19)
            have hF_u2 : ‖euc4FstCLM (childATap_Fin isB sgn_y sgn r_near c_Lam φ v0_s v1_s c₀ δ_t σ_tiny ρ_y ε_t1 z)‖ ≤ r_cor_hi := by
              unfold childATap_Fin; rw [childATap_fst_euc2Prod_eq, norm_childA_H2D hrn_34 hrn_lt1 hcLam0 hcLam_rn (by linarith)]
              have hmono := (childA_rhoRad_strictMono hrn_34 hrn_lt1 hcLam0 hcLam_rn).monotone h29
              rw [childA_rhoRad_eq_lam (r := 29 / 32) (by norm_num) (by norm_num),
                childA_lam_linear (c_Lam := c_Lam) (r := 29 / 32) (by norm_num)] at hmono
              have hrc : 1 - c_Lam / 32 ≤ r_cor_hi := (le_max_right _ _).trans hrcor_lo
              linarith only [hmono, hrc, hcLam0]
            have hF_th : euc4SndCLM (childATap_Fin isB sgn_y sgn r_near c_Lam φ v0_s v1_s c₀ δ_t σ_tiny ρ_y ε_t1 z) ∈
                Metric.thickening δ_cor (r2bChildACCurve2D isB v0_s v1_s c₀ δ_t) := by
              rw [Metric.mem_thickening_iff]
              refine ⟨childA_cCurvePath isB v0_s v1_s c₀ δ_t ‖euc4FstCLM z‖,
                childA_cCurvePath_mem_curve isB (v1_s := v1_s) hc_b.1 hv0_lt_c0.le hδt0 _, ?_⟩
              unfold childATap_Fin
              rw [childATap_snd_euc2Prod_eq, dist_eq_norm, add_sub_cancel_left, norm_smul,
                Real.norm_of_nonneg hσ0.le, childATap_fiberMap_norm_eq sgn_y sgn hρ0.le ε_t1]
              have hwlt : ‖childATap_wInOff ε_t1 sgn (euc4SndCLM z)‖ < 13 / 16 :=
                childATap_wInOff_norm_lt_13_16 hp.hεt1_pos hεt1_le sgn hz.2
              have h1 : σ_tiny * (ρ_y * ‖childATap_wInOff ε_t1 sgn (euc4SndCLM z)‖) < σ_tiny * ρ_y :=
                mul_lt_mul_of_pos_left
                  ((mul_lt_mul_of_pos_left (hwlt.trans (by norm_num)) hρ0).trans_eq (mul_one _)) hσ0
              linarith only [h1, hσ_cor, hδcor_rem_le]
            exact ⟨hF_u1, hF_u2, (hFin_snd_le z hz.2).trans hcb_le1, hF_th⟩
          · push Not at h29
            rw [GM.hF_out z h29 hz.1 hz.2]
            have hQb := childATap_Q_out_bounds (sgn := sgn) cb hp hτ_tight hs_tight hσ0 hσ1 hcLam0 hcLam_half
              hcLam_rn ht_δH ht_cLam h29.le hz.1 hz.2
            have hQs := hQ_snd_lt z h29.le hz.1 hz.2
            have hF_th : euc4SndCLM (childA_A_par sgn_y o_y ρ_y (Q z)) ∈
                Metric.thickening δ_cor (r2bChildACCurve2D isB v0_s v1_s c₀ δ_t) := by
              rw [Metric.mem_thickening_iff]
              refine ⟨WithLp.toLp 2 ![v0_s, v1_s], Or.inl ⟨⟨le_rfl, hv0_lt_c0.le⟩, rfl⟩, ?_⟩
              rw [dist_eq_norm, childATap_A_par_snd_dist sgn_y hρ0.le τ s (Q z)]
              have hws_eq : childATap_wShrink τ s ε_t1 sgn σ_tiny ‖euc4FstCLM z‖ (euc4SndCLM z) =
                  WithLp.toLp 2 ![8 * τ, 8 * s] + σ_tiny • childATap_wInOff ε_t1 sgn (euc4SndCLM z) :=
                childATap_wShrink_eq_tiny (by linarith) _
              have hdist_q : ‖euc4SndCLM (Q z) - WithLp.toLp 2 ![8 * τ, 8 * s]‖ <
                  cb.M_H * (ε_s + 4 * ε_t0) + σ_tiny := by
                have htri : ‖euc4SndCLM (Q z) - WithLp.toLp 2 ![8 * τ, 8 * s]‖ ≤
                    ‖euc4SndCLM (Q z) - childATap_wShrink τ s ε_t1 sgn σ_tiny ‖euc4FstCLM z‖ (euc4SndCLM z)‖ +
                    ‖childATap_wShrink τ s ε_t1 sgn σ_tiny ‖euc4FstCLM z‖ (euc4SndCLM z) - WithLp.toLp 2 ![8 * τ, 8 * s]‖ := by
                  have := norm_add_le (euc4SndCLM (Q z) - childATap_wShrink τ s ε_t1 sgn σ_tiny ‖euc4FstCLM z‖ (euc4SndCLM z))
                    (childATap_wShrink τ s ε_t1 sgn σ_tiny ‖euc4FstCLM z‖ (euc4SndCLM z) - WithLp.toLp 2 ![8 * τ, 8 * s])
                  rwa [sub_add_sub_cancel] at this
                have hq_sub : ‖euc4SndCLM (Q z) - childATap_wShrink τ s ε_t1 sgn σ_tiny ‖euc4FstCLM z‖ (euc4SndCLM z)‖ ≤
                    cb.M_H * (ε_s + 4 * ε_t0) := hQb.2.2.2
                rw [hws_eq] at hq_sub
                rw [hws_eq, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hσ0.le] at htri
                have hwlt : ‖childATap_wInOff ε_t1 sgn (euc4SndCLM z)‖ < 13 / 16 :=
                  childATap_wInOff_norm_lt_13_16 hp.hεt1_pos hεt1_le sgn hz.2
                nlinarith only [htri, hq_sub, hσ0, hwlt]
              have hmul : ρ_y * ‖euc4SndCLM (Q z) - WithLp.toLp 2 ![8 * τ, 8 * s]‖ <
                  ρ_y * (cb.M_H * (ε_s + 4 * ε_t0) + σ_tiny) := mul_lt_mul_of_pos_left hdist_q hρ0
              dsimp only [δ_cor_rem] at hσ_cor; linarith only [hmul, hσ_cor]
            exact ⟨by rw [childA_A_par_fst_norm]; exact hQb.1,
              by rw [childA_A_par_fst_norm]; exact (hQb.2.2.1 h236).trans hrcor_lo,
              by dsimp only [childA_A_par]; rw [childATap_snd_euc2Prod_eq]; exact (hApar_bd _ hQs).trans hcb_le1,
              hF_th⟩
        let p_img : StandardHandle :=
          (⟨euc4FstCLM (GM.F_cap z), mem_closedBall_zero_iff.mpr (hCor_mem.2.1.trans hrcor_hi.le)⟩,
           ⟨euc4SndCLM (GM.F_cap z), mem_closedBall_zero_iff.mpr hCor_mem.2.2.1⟩)
        have hpimg_eq : M_opp.disc.extMap (GM.F_cap z) = M_opp.disc.framing p_img := by
          rw [← M_opp.disc.extMap_eq p_img]
          exact congrArg M_opp.disc.extMap (euc2ProdToEuc4_euc4ToEuc2Prod (GM.F_cap z)).symm
        rw [hpimg_eq]
        exact Set.disjoint_left.mp hCor_disj ⟨p_img, ⟨hCor_mem.1, hCor_mem.2.1, hCor_mem.2.2.2⟩, rfl⟩
      · -- **Zone II (`236/256 < ‖x‖ < 1`)**: pure outer radial-gap entry avoiding own shell!
        push Not at h236
        rw [GM.hF_out z (by linarith) hz.1 hz.2]
        have hQb := childATap_Q_out_bounds (sgn := sgn) cb hp hτ_tight hs_tight hσ0 hσ1 hcLam0 hcLam_half
          hcLam_rn ht_δH ht_cLam (by linarith) hz.1 hz.2
        have hQs := hQ_snd_lt z (by linarith) hz.1 hz.2
        obtain ⟨hW, hrad_lo, hrad_hi, hnot_sh⟩ :=
          childATap_Q_out_shell_disj (sgn := sgn) cb hp hτ_tight hs_tight hσ0 hσ1 ht_δH h236.le hx1 hz.2
        have hcol := r2b_09c_C_opp_extMap_eq_M_opp_A_par sep G y (q := Q z)
          (hrn_b.1.trans hQb.1.le) hQb.2.1.le (by linarith)
        rw [hcol]
        exact hEntry_clear (Q z) hW hQb.1 hQb.2.1 hQs hnot_sh hrad_lo hrad_hi
  }⟩

end ChildATapModelTaperBuilder

#print axioms Poincare4DModern.Core.childATap_modelTaperData_of_margins

end Poincare4DModern.Core
