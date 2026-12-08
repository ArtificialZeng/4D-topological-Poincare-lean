import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildATap_02_CloseChildAPiece1_4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_35_PathSpecificCapAssembly4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_38_SelectedCoreEntryAssembly4D

/-!
# Frontier #3 `Sub2.5` `ChildA` Taper — Module 03B1: Obstruction-20/21-Free Zero-Slab `ChildATapPathSpecV3`
(`BKKPR15_16Stage4_SwarmP1AF3_ChildATap_03B1_PathSpecV3Core4D`)

Defines the Obstruction-20-free AND Obstruction-21-free zero-vertical-slab `ChildATapPathSpecV3`
(over `Cdx25p1ChildABaseGeometry Body`, dropping BOTH `hVerticalSlab_clear_body` /
`hCompactSlab_clear_body` AND the Obstruction-21 universal `∀ q` outer radial-gap predicate) and
closes literal `Extra05ESub25ChildAData Body` (`k = 0`) and `CdxUltra25WideCoreEntryCap`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section ChildATapPathSpecV3Gen

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η η_cap η_pre2 η_sep : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (extra05E_sub25_initCap sep) P.orient
    (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}

/-- **Obstruction-20/21-Free Zero-Vertical-Slab `ChildA` Spec (`ChildATapPathSpecV3`)**:
Extends `Cdx25p1ChildABaseGeometry Body` with ONLY `cb`, `c_Lam`, `hCollarSmall`, `hCorridorAlign`
(purely on the `ε_s`-independent 3-leg `C`-curve up to `1 - c_Lam / 32`), `hParRoom`, and actual
`childATap_Q_out` image clearance `hActualQOut_clear_body` on `{29/32 < ‖fst z‖ < 1, ‖snd z‖ ≤ 1}`
for `0 < σ_tiny ≤ σ_max x j`.
Requires **ZERO vertical `τ`-slab**, ZERO `δ_τ`, ZERO `R2BChildAEntryBundle`, and ZERO universal
`∀ q` outer radial-gap clause! -/
structure ChildATapPathSpecV3 (Body : Extra05ESub25BodyData G) where
  toBase : Cdx25p1ChildABaseGeometry Body
  cb : ∀ x j, ChildATapCollarBounds (toBase.tr_opp ((Body.branch x).target j))
  c_Lam : ∀ x, Fin (Body.branch x).genus → ℝ
  hcLam_pos : ∀ x j, 0 < c_Lam x j
  hcLam_inj : ∀ x j, c_Lam x j ≤ 1 / (16 * (1 + (cb x j).M_H / (cb x j).a_min) ^ 2)
  hcLam_rn : ∀ x j, c_Lam x j ≤ 1 - toBase.r_near x j
  hCollarSmall : ∀ x j,
    toBase.ε_s x j + 4 * toBase.ε_t0 x j ≤ (cb x j).δ_H ∧
    (cb x j).M_H * (toBase.ε_s x j + 4 * toBase.ε_t0 x j) ≤ c_Lam x j / 64
  σ_max : ∀ x, Fin (Body.branch x).genus → ℝ
  hσmax_pos : ∀ x j, 0 < σ_max x j
  hActualQOut_clear_body : ∀ x j (z : Euc4) (σ_tiny : ℝ),
    0 < σ_tiny → σ_tiny ≤ σ_max x j →
    29 / 32 < ‖euc4FstCLM z‖ → ‖euc4FstCLM z‖ < 1 → ‖euc4SndCLM z‖ ≤ 1 →
    let y := (Body.branch x).target j
    let y_opp := s2bOppBranch y
    let Z_body : Set M := ⋃ w : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq, (Body.branch w).bodyEnv
    (G.C y_opp).disc.extMap
      (childATap_Q_out (toBase.tr_opp y) (toBase.τ_star x j) (toBase.φ_star x j)
        (toBase.s_star x j) (toBase.ε_s x j) (toBase.ε_t0 x j) (toBase.ε_t1 x j)
        (toBase.sgn x j) σ_tiny (c_Lam x j) z) ∉ Z_body
  hCorridorAlign : ∀ x j (δ_t : ℝ), 0 < δ_t → δ_t < toBase.δ_t_max x j →
    let y := (Body.branch x).target j
    let t_y := s2bParBranchTorusIdx y
    let l_y := r2bChildATargetLabel sep y
    let isB := y.2.1.isRight
    let α_y := S1.parTorusAlpha t_y.1 t_y.2.1 t_y.2.2
    let ρ_y := S1.parTorusRho t_y.1 t_y.2.1 t_y.2.2
    let sgn_y := S1.parTorusSgn t_y.1 t_y.2.1 t_y.2.2
    let o_y : ℝ := if isB then 8 * α_y else -(8 * α_y)
    let v0_s : ℝ := ρ_y * (8 * toBase.τ_star x j)
    let v1_s : ℝ := o_y + (if sgn_y then -ρ_y else ρ_y) * (8 * toBase.s_star x j)
    let M_opp := r2bChildAMOppCap sep l_y isB
    let Z_body : Set M := ⋃ w : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq, (Body.branch w).bodyEnv
    ∃ r_cor_hi δ_cor : ℝ,
      1 - c_Lam x j / 32 ≤ r_cor_hi ∧
      r_cor_hi < 1 ∧
      0 < δ_cor ∧
      Disjoint
        (M_opp.disc.framing '' {p : StandardHandle |
          toBase.r_near x j < ‖(p.1 : Euc 2)‖ ∧ ‖(p.1 : Euc 2)‖ ≤ r_cor_hi ∧
          (p.2 : Euc 2) ∈ Metric.thickening δ_cor (r2bChildACCurve2D isB v0_s v1_s (toBase.c₀ x j) δ_t)})
        Z_body
  hParRoom : ∀ x j,
    let y := (Body.branch x).target j
    let t_y := s2bParBranchTorusIdx y
    let isB := y.2.1.isRight
    let α_y := S1.parTorusAlpha t_y.1 t_y.2.1 t_y.2.2
    let ρ_y := S1.parTorusRho t_y.1 t_y.2.1 t_y.2.2
    let sgn_y := S1.parTorusSgn t_y.1 t_y.2.1 t_y.2.2
    let o_y : ℝ := if isB then 8 * α_y else -(8 * α_y)
    let v1_s : ℝ := o_y + (if sgn_y then -ρ_y else ρ_y) * (8 * toBase.s_star x j)
    (∀ w : Euc 2, ‖w‖ < 15 / 16 →
      ‖(WithLp.toLp 2 ![ρ_y * w 0, o_y + (if sgn_y then -ρ_y else ρ_y) * w 1] : Euc 2)‖ ≤ toBase.c_bound x j) ∧
    (isB = false → ∀ w : Euc 2, ‖w‖ < 15 / 16 →
      o_y + (if sgn_y then -ρ_y else ρ_y) * w 1 < 0) ∧
    (toBase.c₀ x j ^ 2 + max (v1_s ^ 2) (toBase.δ_t_max x j ^ 2) < toBase.c_bound x j ^ 2)

set_option maxHeartbeats 1200000 in
/-- **2-Zone `Cdx25p1ChildAModelTaperData` Builder for `ChildATapPathSpecV3` (ZERO Vertical Slab,
ZERO Obstruction-21 Universal Clause!)**. -/
theorem childATap_v3PathSpec_modelTaper_uncond
    {Body : Extra05ESub25BodyData G} (Spec : ChildATapPathSpecV3 Body)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (j : Fin (Body.branch x).genus)
    {δ_t δ_w : ℝ} (hδt0 : 0 < δ_t) (hδt_lt : δ_t < Spec.toBase.δ_t_max x j) (hδw0 : 0 < δ_w) :
    Nonempty (Cdx25p1ChildAModelTaperData Spec.toBase x j δ_t δ_w) := by
  let Base := Spec.toBase
  let y := (Body.branch x).target j
  set y_opp := s2bOppBranch y; set t_y := s2bParBranchTorusIdx y
  set l_y := r2bChildATargetLabel sep y; set isB := y.2.1.isRight
  set M_opp := r2bChildAMOppCap sep l_y isB
  set α_y := S1.parTorusAlpha t_y.1 t_y.2.1 t_y.2.2
  set ρ_y := S1.parTorusRho t_y.1 t_y.2.1 t_y.2.2
  set sgn_y := S1.parTorusSgn t_y.1 t_y.2.1 t_y.2.2
  set o_y : ℝ := if isB then 8 * α_y else -(8 * α_y)
  set τ := Base.τ_star x j; set φ := Base.φ_star x j; set s := Base.s_star x j
  set ε_s := Base.ε_s x j; set ε_t0 := Base.ε_t0 x j; set ε_t1 := Base.ε_t1 x j
  set sgn := Base.sgn x j
  set v0_s : ℝ := ρ_y * (8 * τ)
  set v1_s : ℝ := o_y + (if sgn_y then -ρ_y else ρ_y) * (8 * s)
  set r_near := Base.r_near x j; set c_bound := Base.c_bound x j
  set c₀ := Base.c₀ x j; set δ_t_max := Base.δ_t_max x j
  set cb := Spec.cb x j; set c_Lam := Spec.c_Lam x j
  set Z_body : Set M := ⋃ w : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq, (Body.branch w).bodyEnv
  obtain ⟨r_cor_hi, δ_cor, hrcor_lo, hrcor_hi, hδcor0, hCor_disj⟩ :=
    Spec.hCorridorAlign x j δ_t hδt0 hδt_lt
  obtain ⟨ht_δH, ht_cLam⟩ := Spec.hCollarSmall x j
  have hp := Base.hp_params x j
  have hτ_pos : 0 < τ := Base.hτ_pos x j
  have hτ_tight : |τ| ≤ 1 / 32 := Base.hτ_tight x j
  have hs_tight : |s| ≤ 1 / 64 := Base.hs_tight x j
  have hεt0_le : ε_t0 ≤ ε_s / 16 := hp.hεt0_le.trans hp.hεt1_le
  have hεt1_le : ε_t1 ≤ 1 / 1024 := by linarith [hp.hεt1_le, hp.hεs_le]
  have hρ0 : 0 < ρ_y := (S1.parTorus_bounds t_y.1 t_y.2.1 t_y.2.2).2.1
  have hrn_b := Base.hr_near_bounds x j
  have hrn_34 : 3 / 4 ≤ r_near := (le_max_right _ _).trans hrn_b.1
  have hrn_lt1 : r_near < 1 := hrn_b.2
  have hc_b := Base.hc_bounds x j
  have hcLam0 : 0 < c_Lam := Spec.hcLam_pos x j
  have hcLam_inj := Spec.hcLam_inj x j; have hcLam_rn := Spec.hcLam_rn x j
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
  have hv0_lt_c0 : v0_s < c₀ := Base.hV0_lt_c0 x j
  obtain ⟨hApar_bd, hApar_negA, hCurve_sq⟩ := Spec.hParRoom x j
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
  set m_negA : ℝ := if isB = false then min (-v1_s) δ_t else 1
  have hmnegA_pos : 0 < m_negA := by
    dsimp only [m_negA]; split_ifs with hBf
    · exact lt_min (by linarith [hv1_negA hBf]) hδt0
    · norm_num
  set σ_tiny : ℝ :=
    min (min 1 (Spec.σ_max x j))
      (min (δ_w / ρ_y) (min (δ_cor / ρ_y) (min ((c_bound - M_curve) / ρ_y) (m_negA / (2 * ρ_y)))))
  have hσ0 : 0 < σ_tiny :=
    lt_min (lt_min zero_lt_one (Spec.hσmax_pos x j))
      (lt_min (div_pos hδw0 hρ0)
        (lt_min (div_pos hδcor0 hρ0) (lt_min (div_pos (by linarith) hρ0) (div_pos hmnegA_pos (by positivity)))))
  have hσ1 : σ_tiny ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hσ_max : σ_tiny ≤ Spec.σ_max x j := (min_le_left _ _).trans (min_le_right _ _)
  have hσ_dw : σ_tiny * ρ_y ≤ δ_w :=
    (le_div_iff₀ hρ0).mp ((min_le_right _ _).trans (min_le_left _ _))
  have hσ_cor : σ_tiny * ρ_y ≤ δ_cor :=
    (le_div_iff₀ hρ0).mp ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hσ_cb : σ_tiny * ρ_y ≤ c_bound - M_curve :=
    (le_div_iff₀ hρ0).mp ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hσ_negA : σ_tiny * ρ_y ≤ m_negA / 2 := by
    have h1 : σ_tiny ≤ m_negA / (2 * ρ_y) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have h2 := (le_div_iff₀ (by positivity : 0 < 2 * ρ_y)).mp h1; linarith
  obtain ⟨GM⟩ := childATap_exists_glued_taper_map (c₀ := c₀) (δ_t := δ_t) (o_y := o_y)
    cb sgn_y sgn hp hτ_tight hs_tight
    hrn_34 hrn_lt1 hcLam0 hcLam_inj hcLam_rn ht_δH ht_cLam hσ0 hσ1 hρ0
  set Q := childATap_Q_out (Base.tr_opp y) τ φ s ε_s ε_t0 ε_t1 sgn σ_tiny c_Lam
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
    F_cap := GM.F_cap, θ_rot := φ + Real.pi, ρ_rad := childA_rhoRad r_near c_Lam
    hF_cd := GM.hF_cd, hF_bij := GM.hF_bij
    hF_maps := fun p => by
      refine ⟨(GM.hF_fst_lt1 p).le, ?_⟩
      set z := handleToEuc4 p; have hz := hp_norm p
      by_cases h29 : ‖euc4FstCLM z‖ ≤ 29 / 32
      · rw [GM.hF_in z (by linarith) hz.2]; exact (hFin_snd_le z hz.2).trans hcb_le1
      · push Not at h29; rw [GM.hF_out z h29 hz.1 hz.2]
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
      have hV : s2bShellPinched isB τ φ s ε_s ε_t0 ε_t1 sgn (torusBasisAMap q) ∈ (Base.tr_opp y).V_col := by
        rw [childA_shellPinched_at_basisA_eq_collarOutPt]
        have htb := childATap_tProf_bounds hp.hεs0 hp.hεt0_pos hεt0_le le_rfl q.1.2.1
        rw [childATap_tProf_at_one] at htb
        exact cb.hV_mem (by rw [norm_rotAngle2D, norm_neg, mem_sphere_zero_iff_norm.mp q.2])
          ((childA_wIn_norm_lt_13_16 hτ_tight hs_tight hp.hεt1_pos hεt1_le sgn
            (mem_closedBall_zero_iff.mp q.1.2.2)).le.trans (by norm_num))
          (by linarith [hp.hεs0]) (htb.2.trans ht_δH)
      have hQbdy : (G.C y_opp).disc.extMap (Q z) =
          (S1.t t_y.1).torusMap t_y.2.1 (s2bShellPinched isB τ φ s ε_s ε_t0 ε_t1 sgn (torusBasisAMap q)) := by
        change (G.C y_opp).disc.extMap (childATap_Q_out (Base.tr_opp y) τ φ s ε_s ε_t0 ε_t1 sgn σ_tiny c_Lam (handleToEuc4 q.1)) = _
        rw [childATap_Q_out_at_attaching]; exact (Base.tr_opp y).hCHinv _ hV
      exact hcol.trans (hQbdy.trans (Base.hbA_shell x j q).symm)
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
      dsimp only; set z := handleToEuc4 p; have hz := hp_norm p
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
        · intro hBf; unfold childATap_Fin; rw [childATap_snd_euc2Prod_eq]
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
      · push Not at h29; rw [GM.hF_out z h29 hz.1 hz.2]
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
          linarith only [hmono, hrcor_lo, hcLam0]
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
          linarith only [h1, hσ_cor]
        let p_img : StandardHandle :=
          (⟨euc4FstCLM (childATap_Fin isB sgn_y sgn r_near c_Lam φ v0_s v1_s c₀ δ_t σ_tiny ρ_y ε_t1 z),
              mem_closedBall_zero_iff.mpr (hF_u2.trans hrcor_hi.le)⟩,
           ⟨euc4SndCLM (childATap_Fin isB sgn_y sgn r_near c_Lam φ v0_s v1_s c₀ δ_t σ_tiny ρ_y ε_t1 z),
              mem_closedBall_zero_iff.mpr ((hFin_snd_le z hz.2).trans hcb_le1)⟩)
        have hpimg_eq : M_opp.disc.extMap
            (childATap_Fin isB sgn_y sgn r_near c_Lam φ v0_s v1_s c₀ δ_t σ_tiny ρ_y ε_t1 z) =
            M_opp.disc.framing p_img := by
          rw [← M_opp.disc.extMap_eq p_img]
          exact congrArg M_opp.disc.extMap (euc2ProdToEuc4_euc4ToEuc2Prod _).symm
        rw [hpimg_eq]
        exact Set.disjoint_left.mp hCor_disj ⟨p_img, ⟨hF_u1, hF_u2, hF_th⟩, rfl⟩
      · push Not at h29; rw [GM.hF_out z h29 hz.1 hz.2]
        have hQb := childATap_Q_out_bounds (sgn := sgn) cb hp hτ_tight hs_tight hσ0 hσ1 hcLam0 hcLam_half
          hcLam_rn ht_δH ht_cLam h29.le hz.1 hz.2
        have hQs := hQ_snd_lt z h29.le hz.1 hz.2
        have hcol := r2b_09c_C_opp_extMap_eq_M_opp_A_par sep G y (q := Q z)
          (hrn_b.1.trans hQb.1.le) hQb.2.1.le (by linarith)
        rw [hcol]
        exact Spec.hActualQOut_clear_body x j z σ_tiny hσ0 hσ_max h29 hx1 hz.2
  }⟩

end ChildATapPathSpecV3Gen

section ChildATapPathSpecV3Close

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}

/-- **Unconditional `k = 0` Concrete `ChildA` Closure for `ChildATapPathSpecV3` (Obstruction-20/21-Free!)**. -/
theorem childATap_v3PathSpec_sub25_childA_uncond
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4)
    (hεA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hS1_clear : P1AStage4Stage1Clear ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep))
    (Body : Extra05ESub25BodyData G)
    (Spec : ChildATapPathSpecV3 Body) :
    Nonempty (Extra05ESub25ChildAData Body) :=
  cdx25p1_childA_cap_from_path_taper (fun _ => le_rfl) Qv hLift hFull outCaps probe hε hεA S1 hS1_clear
    sep G Body Spec.toBase
    (fun x j _ _ hδt0 hδt_lt hδw0 _ =>
      childATap_v3PathSpec_modelTaper_uncond Spec x j hδt0 hδt_lt hδw0)

/-- Direct core-entry `ChildA` export on any selected wide body `D` carrying `ChildATapPathSpecV3 D.Body`. -/
theorem childATap_v3PathSpec_wideCoreEntry_uncond
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4)
    (hεA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hS1_clear : P1AStage4Stage1Clear ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    {G : Cdx25p1CorridorGenericFamily sep} {Sel : Extra05EPunctureSelection G}
    (D : CdxUltra25SelectedWideBodyData Sel)
    (Spec : ChildATapPathSpecV3 D.Body) :
    ∀ x (j : Fin (D.B.branch x).g), CdxUltra25WideCoreEntryCap D.B x ((D.B.branch x).bA j) := by
  obtain ⟨A⟩ := childATap_v3PathSpec_sub25_childA_uncond Qv hLift hFull outCaps probe hε hεA S1 hS1_clear
    sep G D.Body Spec
  exact fun x j => cdx25p1_selected_childA_coreEntry D A x j

end ChildATapPathSpecV3Close

#print axioms Poincare4DModern.Core.childATap_v3PathSpec_modelTaper_uncond
#print axioms Poincare4DModern.Core.childATap_v3PathSpec_sub25_childA_uncond
#print axioms Poincare4DModern.Core.childATap_v3PathSpec_wideCoreEntry_uncond

end Poincare4DModern.Core
