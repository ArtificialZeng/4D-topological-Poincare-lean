import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_ChildATap_01A_ScalarAndFiberProfiles4D

/-!
# Frontier #3 `Sub2.5` `ChildA` Taper — Module 01B: Compactness & First-Order Collar Bounds
(`BKKPR15_16Stage4_SwarmP1AF3_ChildATap_01B_CollarCompactBounds4D`)

Establishes uniform first-order compactness estimates (`ChildATapCollarBounds`) on the opposite-cap
collar transition map `childATap_H_col tr ((θ, w), t) := tr.H_inv (s2bCollarOutPt (!isB) θ w t)`
over `‖θ‖ = 1, ‖w‖ ≤ 15/16, 0 ≤ t ≤ δ_H`:

1. Exact negative inward radial derivative at `t = 0`:
   `⟪θ, euc4FstCLM (∂_t H_col ((θ, w), 0))⟫ < 0` from `tr.hRad_neg` + `tr.hKer_vanish`.
2. Uniform compactness bounds `(δ_H, a_min, M_H)` depending ONLY on `tr`:
   - `s2bCollarOutPt (!isB) θ w t ∈ tr.V_col`
   - `⟪θ, euc4FstCLM (∂_t H_col)⟫ ≤ -a_min` and `‖∂_t H_col‖ ≤ M_H` (with `4 * a_min ≤ M_H`)
   - `‖H_col ((θ, w), t) - euc2ProdToEuc4 (θ, w)‖ ≤ M_H * t`
   - `‖euc4FstCLM (H_col ((θ, w), t))‖ ≤ 1 - (a_min / 2) * t`
   - `‖∂_θ H_col - (θ_perp, 0)‖ ≤ 1 / (64 * (1 + M_H / a_min))`
   - `‖∂_w H_col dw - (0, dw)‖ ≤ (1 / (64 * (1 + M_H / a_min))) * ‖dw‖`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff RealInnerProductSpace

section ChildATapCollarBoundsSec

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Opposite-cap collar pullback in `(θ, w, t)` coordinates:
`H_col ((θ, w), t) = tr.H_inv (s2bCollarOutPt (!isB) θ w t)`. -/
def childATap_H_col
    {G : Euc4 → M} {V_inj : Set Euc4} {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    {C_opp : SmoothCap4D b} {isB : Bool}
    (tr : S2BCollarTransition G V_inj C_opp (!isB))
    (p : (Euc 2 × Euc 2) × ℝ) : Euc4 :=
  tr.H_inv (s2bCollarOutPt (!isB) p.1.1 p.1.2 p.2)

/-- Open domain of `childATap_H_col tr`: preimage of `tr.V_col` under `s2bCollarOutPt (!isB)`. -/
def childATap_H_colDom
    {G : Euc4 → M} {V_inj : Set Euc4} {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    {C_opp : SmoothCap4D b} {isB : Bool}
    (tr : S2BCollarTransition G V_inj C_opp (!isB)) : Set ((Euc 2 × Euc 2) × ℝ) :=
  {p : (Euc 2 × Euc 2) × ℝ | s2bCollarOutPt (!isB) p.1.1 p.1.2 p.2 ∈ tr.V_col}

omit [SecondCountableTopology M] in
lemma isOpen_childATap_H_colDom
    {G : Euc4 → M} {V_inj : Set Euc4} {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    {C_opp : SmoothCap4D b} {isB : Bool}
    (tr : S2BCollarTransition G V_inj C_opp (!isB)) :
    IsOpen (childATap_H_colDom tr) :=
  tr.hV_open.preimage (s2b_contDiff_collarOutPt (!isB)).continuous

omit [SecondCountableTopology M] in
lemma contDiffOn_childATap_H_col
    {G : Euc4 → M} {V_inj : Set Euc4} {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    {C_opp : SmoothCap4D b} {isB : Bool}
    (tr : S2BCollarTransition G V_inj C_opp (!isB)) :
    ContDiffOn ℝ ∞ (childATap_H_col tr) (childATap_H_colDom tr) :=
  tr.hHinv_cd.comp (s2b_contDiff_collarOutPt (!isB)).contDiffOn fun _ hp => hp

/-- Uniform first-order compactness estimates for `childATap_H_col tr` on `‖θ‖ = 1, ‖w‖ ≤ 15/16, 0 ≤ t ≤ δ_H`. -/
structure ChildATapCollarBounds
    {G : Euc4 → M} {V_inj : Set Euc4} {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    {C_opp : SmoothCap4D b} {isB : Bool}
    (tr : S2BCollarTransition G V_inj C_opp (!isB)) where
  δ_H : ℝ
  a_min : ℝ
  M_H : ℝ
  hδ_pos : 0 < δ_H
  hδ_le : δ_H ≤ 1 / 4
  ha_pos : 0 < a_min
  hM_ge4 : 4 * a_min ≤ M_H
  hM_ge1 : 1 ≤ M_H
  hV_mem : ∀ {θ w : Euc 2} {t : ℝ}, ‖θ‖ = 1 → ‖w‖ ≤ 15 / 16 → 0 ≤ t → t ≤ δ_H →
    s2bCollarOutPt (!isB) θ w t ∈ tr.V_col
  hDt_inner : ∀ {θ w : Euc 2} {t : ℝ}, ‖θ‖ = 1 → ‖w‖ ≤ 15 / 16 → 0 ≤ t → t ≤ δ_H →
    ⟪θ, euc4FstCLM (fderiv ℝ (childATap_H_col tr) ((θ, w), t) ((0, 0), 1))⟫ ≤ -a_min
  hDt_norm : ∀ {θ w : Euc 2} {t : ℝ}, ‖θ‖ = 1 → ‖w‖ ≤ 15 / 16 → 0 ≤ t → t ≤ δ_H →
    ‖fderiv ℝ (childATap_H_col tr) ((θ, w), t) ((0, 0), 1)‖ ≤ M_H
  hDist_le : ∀ {θ w : Euc 2} {t : ℝ}, ‖θ‖ = 1 → ‖w‖ ≤ 15 / 16 → 0 ≤ t → t ≤ δ_H →
    ‖childATap_H_col tr ((θ, w), t) - euc2ProdToEuc4 (θ, w)‖ ≤ M_H * t
  hFst_norm_le : ∀ {θ w : Euc 2} {t : ℝ}, ‖θ‖ = 1 → ‖w‖ ≤ 15 / 16 → 0 ≤ t → t ≤ δ_H →
    ‖euc4FstCLM (childATap_H_col tr ((θ, w), t))‖ ≤ 1 - (a_min / 2) * t
  hDθ_near : ∀ {θ w : Euc 2} {t : ℝ}, ‖θ‖ = 1 → ‖w‖ ≤ 15 / 16 → 0 ≤ t → t ≤ δ_H →
    ‖fderiv ℝ (childATap_H_col tr) ((θ, w), t) ((childATap_perp2D θ, 0), 0) -
      euc2ProdToEuc4 (childATap_perp2D θ, 0)‖ ≤ 1 / (64 * (1 + M_H / a_min))
  hDw_near : ∀ {θ w : Euc 2} {t : ℝ}, ‖θ‖ = 1 → ‖w‖ ≤ 15 / 16 → 0 ≤ t → t ≤ δ_H →
    ∀ dw : Euc 2,
      ‖fderiv ℝ (childATap_H_col tr) ((θ, w), t) ((0, dw), 0) - euc2ProdToEuc4 (0, dw)‖ ≤
        (1 / (64 * (1 + M_H / a_min))) * ‖dw‖

private lemma childATap_fst_euc2Prod (a b : Euc 2) : euc4FstCLM (euc2ProdToEuc4 (a, b)) = a := by
  change (euc4ToEuc2Prod (euc2ProdToEuc4 (a, b))).1 = a; rw [euc4ToEuc2Prod_euc2ProdToEuc4]

private lemma childATap_snd_euc2Prod (a b : Euc 2) : euc4SndCLM (euc2ProdToEuc4 (a, b)) = b := by
  change (euc4ToEuc2Prod (euc2ProdToEuc4 (a, b))).2 = b; rw [euc4ToEuc2Prod_euc2ProdToEuc4]

private lemma childATap_norm_euc4Fst_le (z : Euc4) : ‖euc4FstCLM z‖ ≤ ‖z‖ := by
  have hsq : ‖euc4FstCLM z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_four]
    simp only [euc4FstCLM, euc4ToEuc2Prod, mkEuc2, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
      AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (z 2), sq_nonneg (z 3)]
  nlinarith [norm_nonneg (euc4FstCLM z), norm_nonneg z]

private lemma childATap_collarOutPt_norm_v (isB : Bool) {θ w : Euc 2} {t : ℝ}
    (hθ : ‖θ‖ = 1) (ht0 : -1 / 2 < t) (ht1 : t < 1 / 2) :
    ‖torusThickInvV (s2bCollarOutPt (!isB) θ w t)‖ = 1 + t := by
  have h1t : 0 < 1 + t := by linarith
  have ha_n : ‖rotAngle2D ((1 / 8 : ℝ) * w 0) torusAntiE0‖ = 1 := by
    rw [norm_rotAngle2D, norm_torusAntiE0]
  have hcoord : ∀ u : Euc 2, ‖u‖ = 1 →
      |((1 + t) • u) 0| < 2 ∧ |((1 + t) • u) 1| < 2 ∧ ‖(1 + t) • u‖ = 1 + t := fun u hu => by
    have hn : ‖(1 + t) • u‖ = 1 + t := by rw [norm_smul, Real.norm_of_nonneg h1t.le, hu, mul_one]
    exact ⟨((Real.norm_eq_abs (((1 + t) • u) 0) ▸ PiLp.norm_apply_le ((1 + t) • u) (0 : Fin 2)).trans_eq hn).trans_lt (by linarith),
      ((Real.norm_eq_abs (((1 + t) • u) 1) ▸ PiLp.norm_apply_le ((1 + t) • u) (1 : Fin 2)).trans_eq hn).trans_lt (by linarith), hn⟩
  cases isB
  · simp only [s2bCollarOutPt, Bool.not_false, ↓reduceIte]
    obtain ⟨hv0, hv1, hvn⟩ := hcoord (rotAngle2D ((1 / 8 : ℝ) * w 1) torusAntiE0)
      (by rw [norm_rotAngle2D, norm_torusAntiE0])
    obtain ⟨_, _, hV, _⟩ := torusThickInv_leftInverse_open ha_n hθ hv0 hv1
    rw [hV, hvn]
  · simp only [s2bCollarOutPt, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hv0, hv1, hvn⟩ := hcoord (rotAngle2D ((1 / 8 : ℝ) * w 1) torusBaseE0)
      (by rw [norm_rotAngle2D, norm_torusBaseE0])
    obtain ⟨_, _, hV, _⟩ := torusThickInv_leftInverse_open hθ ha_n hv0 hv1
    rw [hV, hvn]

omit [SecondCountableTopology M] in
private lemma childATap_H_col_at_zero
    {G : Euc4 → M} {V_inj : Set Euc4} {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    {C_opp : SmoothCap4D b} {isB : Bool}
    (tr : S2BCollarTransition G V_inj C_opp (!isB))
    {θ w : Euc 2} (hθ : ‖θ‖ = 1) (hw : ‖w‖ ≤ 1) :
    ((θ, w), (0 : ℝ)) ∈ childATap_H_colDom tr ∧
    childATap_H_col tr ((θ, w), 0) = euc2ProdToEuc4 (θ, w) := by
  let p_att : attachingRegion :=
    ⟨(⟨θ, mem_closedBall_zero_iff.mpr hθ.le⟩, ⟨w, mem_closedBall_zero_iff.mpr hw⟩),
      mem_sphere_zero_iff_norm.mpr hθ⟩
  have hOut : s2bCollarOutPt (!isB) θ w 0 = if !isB then torusBasisBMap p_att else torusBasisAMap p_att :=
    s2bCollarOutPt_zero (!isB) p_att
  refine ⟨by rw [childATap_H_colDom, mem_ofPred_eq, hOut]; exact tr.hBdy_sub p_att, ?_⟩
  unfold childATap_H_col
  rw [hOut, ← tr.hH_att p_att]
  have hz_att : handleToEuc4 p_att.1 ∈ s2bAttachingCompact :=
    ⟨by change ‖euc4FstCLM (euc2ProdToEuc4 (θ, w))‖ = 1; rw [childATap_fst_euc2Prod]; exact hθ,
     by change ‖euc4SndCLM (euc2ProdToEuc4 (θ, w))‖ ≤ 1; rw [childATap_snd_euc2Prod]; exact hw⟩
  exact tr.hH_left _ (tr.hAtt_sub hz_att)

omit [SecondCountableTopology M] in
private lemma childATap_H_col_dt_inner_neg_at_zero
    {G : Euc4 → M} {V_inj : Set Euc4} {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    {C_opp : SmoothCap4D b} {isB : Bool}
    (tr : S2BCollarTransition G V_inj C_opp (!isB))
    {θ w : Euc 2} (hθ : ‖θ‖ = 1) (hw : ‖w‖ ≤ 1) :
    ⟪θ, euc4FstCLM (fderiv ℝ (childATap_H_col tr) ((θ, w), 0) ((0, 0), 1))⟫ < 0 := by
  obtain ⟨hmem0, hval0⟩ := childATap_H_col_at_zero tr hθ hw
  set z0 : Euc4 := euc2ProdToEuc4 (θ, w)
  have hz0_att : z0 ∈ s2bAttachingCompact :=
    ⟨by rw [childATap_fst_euc2Prod]; exact hθ, by rw [childATap_snd_euc2Prod]; exact hw⟩
  let φ : Euc4 → ℝ := fun u => ‖torusThickInvV (tr.H u)‖ ^ 2 - 1
  have hφ_cd : ContDiffOn ℝ ∞ φ tr.W_col :=
    (s2b_contDiff_norm_sq_euc2'.comp_contDiffOn
      (((contDiff_snd.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).comp
        tr.hH_cd fun _ hu => tr.hV_sub_dom (tr.hH_mapsTo hu))).sub contDiffOn_const
  let γ : ℝ → (Euc 2 × Euc 2) × ℝ := fun s => ((θ, w), s)
  have hγ_d : HasDerivAt γ (((0 : Euc 2), (0 : Euc 2)), (1 : ℝ)) 0 :=
    (hasDerivAt_const (0 : ℝ) (θ, w)).prodMk (hasDerivAt_id 0)
  have hH_d : DifferentiableAt ℝ (childATap_H_col tr) ((θ, w), 0) :=
    ((contDiffOn_childATap_H_col tr).contDiffAt
      ((isOpen_childATap_H_colDom tr).mem_nhds hmem0)).differentiableAt (by simp)
  have hHγ_d : HasDerivAt (childATap_H_col tr ∘ γ)
      (fderiv ℝ (childATap_H_col tr) ((θ, w), 0) ((0, 0), 1)) 0 :=
    hH_d.hasFDerivAt.comp_hasDerivAt 0 hγ_d
  have hφ_d : DifferentiableAt ℝ φ z0 :=
    (hφ_cd.contDiffAt (tr.hW_open.mem_nhds (tr.hAtt_sub hz0_att))).differentiableAt (by simp)
  have hcomp_d : HasDerivAt (φ ∘ childATap_H_col tr ∘ γ)
      (fderiv ℝ φ z0 (fderiv ℝ (childATap_H_col tr) ((θ, w), 0) ((0, 0), 1))) 0 := by
    have hfd : HasFDerivAt φ (fderiv ℝ φ z0) ((childATap_H_col tr ∘ γ) 0) := by
      change HasFDerivAt φ (fderiv ℝ φ z0) (childATap_H_col tr ((θ, w), 0))
      rw [hval0]; exact hφ_d.hasFDerivAt
    exact hfd.comp_hasDerivAt 0 hHγ_d
  have hev : (φ ∘ childATap_H_col tr ∘ γ) =ᶠ[𝓝 (0 : ℝ)] fun s : ℝ => (1 + s) ^ 2 - 1 := by
    have hopen_s : IsOpen (γ ⁻¹' childATap_H_colDom tr ∩ Set.Ioo (-1 / 2 : ℝ) (1 / 2)) :=
      ((isOpen_childATap_H_colDom tr).preimage
        (continuous_const.prodMk continuous_id)).inter isOpen_Ioo
    filter_upwards [hopen_s.mem_nhds ⟨hmem0, by norm_num, by norm_num⟩] with s ⟨hs_dom, hs_lo, hs_hi⟩
    change ‖torusThickInvV (tr.H (tr.H_inv (s2bCollarOutPt (!isB) θ w s)))‖ ^ 2 - 1 = (1 + s) ^ 2 - 1
    rw [tr.hH_right _ hs_dom, childATap_collarOutPt_norm_v isB hθ hs_lo hs_hi]
  have hrhs_d : HasDerivAt (fun s : ℝ => (1 + s) ^ 2 - 1) 2 0 := by
    have h1 := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add (hasDerivAt_id 0)).pow 2
    convert h1.sub_const 1 using 1
    · funext s; simp
    · simp
  have hval2 : fderiv ℝ φ z0 (fderiv ℝ (childATap_H_col tr) ((θ, w), 0) ((0, 0), 1)) = 2 :=
    (hcomp_d.congr_of_eventuallyEq hev.symm).unique hrhs_d
  set vt := fderiv ℝ (childATap_H_col tr) ((θ, w), 0) ((0, 0), 1)
  set c : ℝ := ⟪θ, euc4FstCLM vt⟫
  set v_perp : Euc4 := vt - c • euc2ProdToEuc4 (θ, 0)
  have hvp_ortho : ⟪euc4FstCLM z0, euc4FstCLM v_perp⟫ = 0 := by
    dsimp only [z0, v_perp]
    rw [childATap_fst_euc2Prod, map_sub, map_smul, childATap_fst_euc2Prod, inner_sub_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hθ, one_pow, mul_one, sub_self]
  have hvp_zero : fderiv ℝ φ z0 v_perp = 0 := tr.hKer_vanish z0 hz0_att v_perp hvp_ortho
  have hvt_eq : vt = c • euc2ProdToEuc4 (θ, 0) + v_perp := by dsimp only [v_perp]; abel
  have hprod : c * fderiv ℝ φ z0 (euc2ProdToEuc4 (θ, 0)) = 2 := by
    rw [hvt_eq, map_add, map_smul, hvp_zero, add_zero, smul_eq_mul] at hval2
    exact hval2
  have hrad : fderiv ℝ φ z0 (euc2ProdToEuc4 (θ, 0)) < 0 := by
    simpa only [z0, childATap_fst_euc2Prod] using tr.hRad_neg z0 hz0_att
  nlinarith

omit [SecondCountableTopology M] in
private lemma childATap_H_col_dθ_dw_at_zero
    {G : Euc4 → M} {V_inj : Set Euc4} {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    {C_opp : SmoothCap4D b} {isB : Bool}
    (tr : S2BCollarTransition G V_inj C_opp (!isB))
    {θ w : Euc 2} (hθ : ‖θ‖ = 1) (hw : ‖w‖ < 1) :
    fderiv ℝ (childATap_H_col tr) ((θ, w), 0) ((childATap_perp2D θ, 0), 0) =
      euc2ProdToEuc4 (childATap_perp2D θ, 0) ∧
    (fderiv ℝ (childATap_H_col tr) ((θ, w), 0)).comp
      ((ContinuousLinearMap.inl ℝ (Euc 2 × Euc 2) ℝ).comp
        (ContinuousLinearMap.inr ℝ (Euc 2) (Euc 2))) =
      euc2ProdToEuc4CLM.comp (ContinuousLinearMap.inr ℝ (Euc 2) (Euc 2)) := by
  obtain ⟨hmem0, _⟩ := childATap_H_col_at_zero tr hθ hw.le
  have hH_d : DifferentiableAt ℝ (childATap_H_col tr) ((θ, w), 0) :=
    ((contDiffOn_childATap_H_col tr).contDiffAt
      ((isOpen_childATap_H_colDom tr).mem_nhds hmem0)).differentiableAt (by simp)
  constructor
  · let γ : ℝ → (Euc 2 × Euc 2) × ℝ := fun s => ((rotAngle2D s θ, w), 0)
    have hγ0 : γ 0 = ((θ, w), 0) := by dsimp only [γ]; rw [rotAngle2D_zero]
    have hγd : HasDerivAt γ ((childATap_perp2D θ, 0), 0) 0 := by
      have h1 := childATap_hasDerivAt_rotAngle2D θ 0
      rw [rotAngle2D_zero] at h1
      exact (h1.prodMk (hasDerivAt_const 0 w)).prodMk (hasDerivAt_const 0 0)
    have hcomp1 : HasDerivAt (childATap_H_col tr ∘ γ)
        (fderiv ℝ (childATap_H_col tr) ((θ, w), 0) ((childATap_perp2D θ, 0), 0)) 0 := by
      have hfd : HasFDerivAt (childATap_H_col tr) (fderiv ℝ (childATap_H_col tr) ((θ, w), 0)) (γ 0) := by
        rw [hγ0]; exact hH_d.hasFDerivAt
      exact hfd.comp_hasDerivAt 0 hγd
    have hEq : (childATap_H_col tr ∘ γ) = fun s => euc2ProdToEuc4CLM (rotAngle2D s θ, w) := funext fun s =>
      (childATap_H_col_at_zero tr (by rw [norm_rotAngle2D, hθ]) hw.le).2
    have hcomp2 : HasDerivAt (fun s => euc2ProdToEuc4CLM (rotAngle2D s θ, w))
        (euc2ProdToEuc4 (childATap_perp2D θ, 0)) 0 := by
      have h1 := childATap_hasDerivAt_rotAngle2D θ 0
      rw [rotAngle2D_zero] at h1
      exact euc2ProdToEuc4CLM.hasFDerivAt.comp_hasDerivAt 0 (h1.prodMk (hasDerivAt_const 0 w))
    rw [hEq] at hcomp1
    exact hcomp1.unique hcomp2
  · let ιw : Euc 2 → (Euc 2 × Euc 2) × ℝ := fun u => ((θ, u), 0)
    let Lw : Euc 2 →L[ℝ] ((Euc 2 × Euc 2) × ℝ) :=
      (ContinuousLinearMap.inl ℝ (Euc 2 × Euc 2) ℝ).comp (ContinuousLinearMap.inr ℝ (Euc 2) (Euc 2))
    have hιd : HasFDerivAt ιw Lw w := by
      have h1 := ((hasFDerivAt_const (𝕜 := ℝ) θ w).prodMk (hasFDerivAt_id (𝕜 := ℝ) w)).prodMk
        (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) w)
      have hL : ((0 : Euc 2 →L[ℝ] Euc 2).prod (ContinuousLinearMap.id ℝ (Euc 2))).prod (0 : Euc 2 →L[ℝ] ℝ) = Lw := by
        ext u <;> simp [Lw]
      rwa [hL] at h1
    have hcomp1 : HasFDerivAt (childATap_H_col tr ∘ ιw)
        ((fderiv ℝ (childATap_H_col tr) ((θ, w), 0)).comp Lw) w :=
      hH_d.hasFDerivAt.comp w hιd
    have hev : (childATap_H_col tr ∘ ιw) =ᶠ[𝓝 w] fun u => euc2ProdToEuc4CLM (θ, u) := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hw] with u hu
      exact (childATap_H_col_at_zero tr hθ (le_of_lt hu)).2
    have hcomp2 : HasFDerivAt (fun u => euc2ProdToEuc4CLM (θ, u))
        (euc2ProdToEuc4CLM.comp (ContinuousLinearMap.inr ℝ (Euc 2) (Euc 2))) w := by
      have h1 := euc2ProdToEuc4CLM.hasFDerivAt.comp w
        ((hasFDerivAt_const (𝕜 := ℝ) θ w).prodMk (hasFDerivAt_id (𝕜 := ℝ) w))
      have hL : (0 : Euc 2 →L[ℝ] Euc 2).prod (ContinuousLinearMap.id ℝ (Euc 2)) =
          ContinuousLinearMap.inr ℝ (Euc 2) (Euc 2) := by ext u <;> simp
      rwa [hL] at h1
    exact (hcomp1.congr_of_eventuallyEq hev.symm).unique hcomp2

omit [SecondCountableTopology M] in
/-- **Master Collar Compactness Theorem (`childATap_exists_collar_bounds`)**:
Unconditionally constructs `ChildATapCollarBounds tr` for any `S2BCollarTransition`. -/
theorem childATap_exists_collar_bounds
    {G : Euc4 → M} {V_inj : Set Euc4} {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    {C_opp : SmoothCap4D b} {isB : Bool}
    (tr : S2BCollarTransition G V_inj C_opp (!isB)) :
    Nonempty (ChildATapCollarBounds tr) := by
  let K_base : Set (Euc 2 × Euc 2) :=
    Metric.sphere (0 : Euc 2) 1 ×ˢ Metric.closedBall (0 : Euc 2) (15 / 16)
  have hKbase_cpt : IsCompact K_base :=
    (isCompact_sphere (0 : Euc 2) 1).prod (isCompact_closedBall (0 : Euc 2) (15 / 16))
  have hKbase_ne : K_base.Nonempty :=
    ⟨(torusBaseE0, 0), mem_sphere_zero_iff_norm.mpr norm_torusBaseE0,
      mem_closedBall_self (by norm_num)⟩
  have hK0_cpt : IsCompact (K_base ×ˢ ({(0 : ℝ)} : Set ℝ)) :=
    hKbase_cpt.prod isCompact_singleton
  have hK0_sub : K_base ×ˢ ({(0 : ℝ)} : Set ℝ) ⊆ childATap_H_colDom tr := by
    rintro ⟨⟨θ, w⟩, t⟩ ⟨⟨hθ, hw⟩, ht⟩
    have ht0 : t = 0 := mem_singleton_iff.mp ht; subst ht0
    exact (childATap_H_col_at_zero tr (mem_sphere_zero_iff_norm.mp hθ)
      ((mem_closedBall_zero_iff.mp hw).trans (by norm_num))).1
  obtain ⟨δ_0, hδ0_pos, hδ0_sub⟩ :=
    hK0_cpt.exists_thickening_subset_open (isOpen_childATap_H_colDom tr) hK0_sub
  set δ_1 : ℝ := min (δ_0 / 2) (1 / 4)
  have hδ1_pos : 0 < δ_1 := lt_min (by linarith) (by norm_num)
  have hK1_sub : K_base ×ˢ Set.Icc (0 : ℝ) δ_1 ⊆ childATap_H_colDom tr := by
    rintro ⟨q, t⟩ ⟨hq, ht0, ht1⟩
    refine hδ0_sub (Metric.mem_thickening_iff.mpr ⟨(q, 0), ⟨hq, rfl⟩, ?_⟩)
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq, sub_zero, abs_of_nonneg ht0]
    exact ht1.trans_lt (lt_of_le_of_lt (min_le_left _ _) (by linarith))
  -- Partial-derivative continuous maps on `childATap_H_colDom tr`.
  let dH_t : ((Euc 2 × Euc 2) × ℝ) → Euc4 := fun p =>
    fderiv ℝ (childATap_H_col tr) p ((0, 0), 1)
  let dH_θ : ((Euc 2 × Euc 2) × ℝ) → Euc4 := fun p =>
    fderiv ℝ (childATap_H_col tr) p ((childATap_perp2D p.1.1, 0), 0)
  let Lw : Euc 2 →L[ℝ] ((Euc 2 × Euc 2) × ℝ) :=
    (ContinuousLinearMap.inl ℝ (Euc 2 × Euc 2) ℝ).comp (ContinuousLinearMap.inr ℝ (Euc 2) (Euc 2))
  let dH_w : ((Euc 2 × Euc 2) × ℝ) → (Euc 2 →L[ℝ] Euc4) := fun p =>
    (fderiv ℝ (childATap_H_col tr) p).comp Lw
  let inr4 : Euc 2 →L[ℝ] Euc4 :=
    euc2ProdToEuc4CLM.comp (ContinuousLinearMap.inr ℝ (Euc 2) (Euc 2))
  have hfd_cont : ContinuousOn (fderiv ℝ (childATap_H_col tr)) (childATap_H_colDom tr) :=
    (contDiffOn_childATap_H_col tr).continuousOn_fderiv_of_isOpen (isOpen_childATap_H_colDom tr) (by simp)
  have hdHt_cont : ContinuousOn dH_t (childATap_H_colDom tr) :=
    (ContinuousLinearMap.apply ℝ Euc4 ((0, 0), (1 : ℝ))).continuous.comp_continuousOn hfd_cont
  have hperp_cont : Continuous childATap_perp2D := by
    have hEq : childATap_perp2D = fun u : Euc 2 =>
        (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun i : Fin 2 =>
          match i with | ⟨0, _⟩ => -u 1 | ⟨1, _⟩ => u 0) := by
      funext u; ext i; fin_cases i <;> simp [childATap_perp2D]
    rw [hEq]
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.neg
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have hdHθ_cont : ContinuousOn dH_θ (childATap_H_colDom tr) :=
    isBoundedBilinearMap_apply.continuous.comp_continuousOn
      (hfd_cont.prodMk (((hperp_cont.comp (continuous_fst.comp continuous_fst)).prodMk continuous_const).prodMk
        continuous_const).continuousOn)
  have hdHw_cont : ContinuousOn dH_w (childATap_H_colDom tr) :=
    ((ContinuousLinearMap.compL ℝ (Euc 2) ((Euc 2 × Euc 2) × ℝ) Euc4).flip Lw).continuous.comp_continuousOn
      hfd_cont
  -- Step 1: Uniform strictly negative radial derivative `a_min > 0` on `K_base × {0}`.
  let g_rad : ((Euc 2 × Euc 2) × ℝ) → ℝ := fun p => ⟪p.1.1, euc4FstCLM (dH_t p)⟫
  have hg_cont : ContinuousOn g_rad (childATap_H_colDom tr) :=
    (continuous_fst.comp continuous_fst).continuousOn.inner (euc4FstCLM.continuous.comp_continuousOn hdHt_cont)
  have hg0_cont : ContinuousOn (fun q : Euc 2 × Euc 2 => g_rad (q, 0)) K_base :=
    hg_cont.comp (continuous_id.prodMk continuous_const).continuousOn fun q hq => hK0_sub ⟨hq, rfl⟩
  obtain ⟨q_max, hqmax_mem, hqmax⟩ := hKbase_cpt.exists_isMaxOn hKbase_ne hg0_cont
  have hmax_neg : g_rad (q_max, 0) < 0 :=
    childATap_H_col_dt_inner_neg_at_zero tr (mem_sphere_zero_iff_norm.mp hqmax_mem.1)
      ((mem_closedBall_zero_iff.mp hqmax_mem.2).trans (by norm_num))
  set a_min : ℝ := -g_rad (q_max, 0) / 2
  have ha_pos : 0 < a_min := by dsimp only [a_min]; linarith
  -- Step 2: Uniform upper bound `M_H` on `‖dH_t p‖` over `K_base × [0, δ_1]`.
  obtain ⟨B, hB⟩ := (hKbase_cpt.prod isCompact_Icc).exists_bound_of_continuousOn
    (hdHt_cont.mono hK1_sub)
  set M_H : ℝ := max (max B (4 * a_min)) 1
  have hM_ge4 : 4 * a_min ≤ M_H := (le_max_right B _).trans (le_max_left _ 1)
  have hM_ge1 : 1 ≤ M_H := le_max_right _ 1
  have hM_geB : B ≤ M_H := (le_max_left B _).trans (le_max_left _ 1)
  -- Step 3: Open neighborhood `U_good` where `g_rad < -a_min`, `‖dH_θ - (θ_perp, 0)‖ < η`, `‖dH_w - inr4‖ < η`.
  set η : ℝ := 1 / (64 * (1 + M_H / a_min))
  have hη_pos : 0 < η := by positivity
  let U1 := childATap_H_colDom tr ∩ {p | g_rad p < -a_min}
  let U2 := childATap_H_colDom tr ∩ {p | ‖dH_θ p - euc2ProdToEuc4 (childATap_perp2D p.1.1, 0)‖ < η}
  let U3 := childATap_H_colDom tr ∩ {p | ‖dH_w p - inr4‖ < η}
  have hU1_open : IsOpen U1 := hg_cont.isOpen_inter_preimage (isOpen_childATap_H_colDom tr) isOpen_Iio
  have hU2_open : IsOpen U2 :=
    (hdHθ_cont.sub (euc2ProdToEuc4CLM.continuous.comp
      ((hperp_cont.comp (continuous_fst.comp continuous_fst)).prodMk continuous_const)).continuousOn).norm.isOpen_inter_preimage
      (isOpen_childATap_H_colDom tr) isOpen_Iio
  have hU3_open : IsOpen U3 :=
    (hdHw_cont.sub continuousOn_const).norm.isOpen_inter_preimage (isOpen_childATap_H_colDom tr) isOpen_Iio
  have hK0_good : K_base ×ˢ ({(0 : ℝ)} : Set ℝ) ⊆ U1 ∩ U2 ∩ U3 := by
    rintro ⟨⟨θ, w⟩, t⟩ ⟨⟨hθ, hw⟩, ht⟩
    have ht0 : t = 0 := mem_singleton_iff.mp ht; subst ht0
    have hθ1 : ‖θ‖ = 1 := mem_sphere_zero_iff_norm.mp hθ
    have hw_lt : ‖w‖ < 1 := (mem_closedBall_zero_iff.mp hw).trans_lt (by norm_num)
    have hdom := hK0_sub ⟨⟨hθ, hw⟩, rfl⟩
    obtain ⟨hdθ0, hdw0⟩ := childATap_H_col_dθ_dw_at_zero tr hθ1 hw_lt
    have hrad0 : g_rad ((θ, w), 0) < -a_min := by
      have hle : g_rad ((θ, w), 0) ≤ g_rad (q_max, 0) := hqmax ⟨hθ, hw⟩
      dsimp only [a_min]; linarith
    exact ⟨⟨⟨hdom, hrad0⟩, ⟨hdom, by change ‖dH_θ ((θ, w), 0) - _‖ < η; rw [show dH_θ ((θ, w), 0) = _ from hdθ0, sub_self, norm_zero]; exact hη_pos⟩⟩,
      ⟨hdom, by change ‖dH_w ((θ, w), 0) - inr4‖ < η; rw [show dH_w ((θ, w), 0) = inr4 from hdw0, sub_self, norm_zero]; exact hη_pos⟩⟩
  obtain ⟨δ_2, hδ2_pos, hδ2_sub⟩ :=
    hK0_cpt.exists_thickening_subset_open ((hU1_open.inter hU2_open).inter hU3_open) hK0_good
  set δ_H : ℝ := min (min δ_1 (δ_2 / 2)) (min (a_min / (4 * M_H ^ 2)) (1 / (2 * a_min)))
  have hδH_pos : 0 < δ_H := lt_min (lt_min hδ1_pos (by linarith)) (lt_min (by positivity) (by positivity))
  have hδH_le1 : δ_H ≤ δ_1 := (min_le_left _ _).trans (min_le_left _ _)
  have hδH_lt2 : δ_H < δ_2 := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (by linarith)
  have hgood_of : ∀ {θ w : Euc 2} {t : ℝ}, ‖θ‖ = 1 → ‖w‖ ≤ 15 / 16 → 0 ≤ t → t ≤ δ_H →
      ((θ, w), t) ∈ U1 ∩ U2 ∩ U3 := fun {θ w t} hθ hw ht0 ht1 => by
    refine hδ2_sub (Metric.mem_thickening_iff.mpr ⟨((θ, w), 0),
      ⟨⟨mem_sphere_zero_iff_norm.mpr hθ, mem_closedBall_zero_iff.mpr hw⟩, rfl⟩, ?_⟩)
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq, sub_zero, abs_of_nonneg ht0]
    exact ht1.trans_lt hδH_lt2
  have hDt_norm : ∀ {θ w : Euc 2} {t : ℝ}, ‖θ‖ = 1 → ‖w‖ ≤ 15 / 16 → 0 ≤ t → t ≤ δ_H →
      ‖dH_t ((θ, w), t)‖ ≤ M_H := fun {θ w t} hθ hw ht0 ht1 =>
    (hB ((θ, w), t) ⟨⟨mem_sphere_zero_iff_norm.mpr hθ, mem_closedBall_zero_iff.mpr hw⟩,
      ht0, ht1.trans hδH_le1⟩).trans hM_geB
  have hDist_le : ∀ {θ w : Euc 2} {t : ℝ}, ‖θ‖ = 1 → ‖w‖ ≤ 15 / 16 → 0 ≤ t → t ≤ δ_H →
      ‖childATap_H_col tr ((θ, w), t) - euc2ProdToEuc4 (θ, w)‖ ≤ M_H * t := fun {θ w t} hθ hw ht0 ht1 => by
    let γ : ℝ → Euc4 := fun s => childATap_H_col tr ((θ, w), s)
    have hγ0 : γ 0 = euc2ProdToEuc4 (θ, w) := (childATap_H_col_at_zero tr hθ (hw.trans (by norm_num))).2
    have hγ_d : ∀ s ∈ Set.Icc (0 : ℝ) t, HasDerivAt γ (dH_t ((θ, w), s)) s := fun s hs => by
      have hdom := (hgood_of hθ hw hs.1 (hs.2.trans ht1)).1.1.1
      have hdH := ((contDiffOn_childATap_H_col tr).contDiffAt
        ((isOpen_childATap_H_colDom tr).mem_nhds hdom)).differentiableAt (by simp)
      exact hdH.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_const s (θ, w)).prodMk (hasDerivAt_id s))
    have hbound := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := γ) (C := M_H)
      (fun s hs => (hγ_d s hs).hasDerivWithinAt)
      (fun s hs => hDt_norm hθ hw hs.1 (hs.2.trans ht1))
      (convex_Icc (0 : ℝ) t) ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩
    rw [hγ0, Real.norm_of_nonneg (sub_nonneg.mpr ht0), sub_zero] at hbound
    exact hbound
  have hFst_norm_le : ∀ {θ w : Euc 2} {t : ℝ}, ‖θ‖ = 1 → ‖w‖ ≤ 15 / 16 → 0 ≤ t → t ≤ δ_H →
      ‖euc4FstCLM (childATap_H_col tr ((θ, w), t))‖ ≤ 1 - (a_min / 2) * t := fun {θ w t} hθ hw ht0 ht1 => by
    let ψ : ℝ → ℝ := fun s => (1 - (3 / 2 : ℝ) * a_min * s) - ‖euc4FstCLM (childATap_H_col tr ((θ, w), s))‖ ^ 2
    have hψ_d : ∀ s ∈ Set.Icc (0 : ℝ) t,
        HasDerivAt ψ (-(3 / 2 : ℝ) * a_min -
          2 * ⟪euc4FstCLM (childATap_H_col tr ((θ, w), s)), euc4FstCLM (dH_t ((θ, w), s))⟫) s := fun s hs => by
      have hdom := (hgood_of hθ hw hs.1 (hs.2.trans ht1)).1.1.1
      have hdH := ((contDiffOn_childATap_H_col tr).contDiffAt
        ((isOpen_childATap_H_colDom tr).mem_nhds hdom)).differentiableAt (by simp)
      have hγ_d : HasDerivAt (fun u => euc4FstCLM (childATap_H_col tr ((θ, w), u)))
          (euc4FstCLM (dH_t ((θ, w), s))) s :=
        (euc4FstCLM.hasFDerivAt.comp ((θ, w), s) hdH.hasFDerivAt).comp_hasDerivAt s
          ((hasDerivAt_const s (θ, w)).prodMk (hasDerivAt_id s))
      have hsq_d : HasDerivAt (fun u => ‖euc4FstCLM (childATap_H_col tr ((θ, w), u))‖ ^ 2)
          (2 * ⟪euc4FstCLM (childATap_H_col tr ((θ, w), s)), euc4FstCLM (dH_t ((θ, w), s))⟫) s := by
        have hEq : (fun u => ‖euc4FstCLM (childATap_H_col tr ((θ, w), u))‖ ^ 2) =
            fun u => ⟪euc4FstCLM (childATap_H_col tr ((θ, w), u)),
              euc4FstCLM (childATap_H_col tr ((θ, w), u))⟫ :=
          funext fun u => (real_inner_self_eq_norm_sq _).symm
        rw [hEq]
        have hi := hγ_d.inner ℝ hγ_d
        have h2 : 2 * ⟪euc4FstCLM (childATap_H_col tr ((θ, w), s)), euc4FstCLM (dH_t ((θ, w), s))⟫ =
            ⟪euc4FstCLM (childATap_H_col tr ((θ, w), s)), euc4FstCLM (dH_t ((θ, w), s))⟫ +
              ⟪euc4FstCLM (dH_t ((θ, w), s)), euc4FstCLM (childATap_H_col tr ((θ, w), s))⟫ := by
          rw [real_inner_comm (euc4FstCLM (dH_t ((θ, w), s)))]; ring
        rw [h2]; exact hi
      have hlin_d : HasDerivAt (fun u : ℝ => 1 - (3 / 2 : ℝ) * a_min * u) (-(3 / 2 : ℝ) * a_min) s := by
        have h1 := (hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_id s).const_mul ((3 / 2 : ℝ) * a_min))
        convert h1 using 1
        · funext u; rfl
        · ring
      exact hlin_d.sub hsq_d
    have hmono : MonotoneOn ψ (Set.Icc (0 : ℝ) t) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) t)
        (fun s hs => (hψ_d s hs).continuousAt.continuousWithinAt)
        (fun s hs => (hψ_d s (interior_subset hs)).differentiableAt.differentiableWithinAt)
        fun s hs => ?_
      have hsI := interior_subset hs
      rw [(hψ_d s hsI).deriv]
      have hg_lt : ⟪θ, euc4FstCLM (dH_t ((θ, w), s))⟫ < -a_min :=
        (hgood_of hθ hw hsI.1 (hsI.2.trans ht1)).1.1.2
      have hdiff_le : ‖euc4FstCLM (childATap_H_col tr ((θ, w), s)) - θ‖ ≤ M_H * s := by
        have hEq : euc4FstCLM (childATap_H_col tr ((θ, w), s)) - θ =
            euc4FstCLM (childATap_H_col tr ((θ, w), s) - euc2ProdToEuc4 (θ, w)) := by
          rw [map_sub, childATap_fst_euc2Prod]
        rw [hEq]
        exact (childATap_norm_euc4Fst_le _).trans (hDist_le hθ hw hsI.1 (hsI.2.trans ht1))
      have herr_le : |⟪euc4FstCLM (childATap_H_col tr ((θ, w), s)) - θ, euc4FstCLM (dH_t ((θ, w), s))⟫| ≤
          a_min / 4 := by
        have hcs := abs_real_inner_le_norm (euc4FstCLM (childATap_H_col tr ((θ, w), s)) - θ)
          (euc4FstCLM (dH_t ((θ, w), s)))
        have hdt := (childATap_norm_euc4Fst_le _).trans (hDt_norm hθ hw hsI.1 (hsI.2.trans ht1))
        have hδ_M : M_H ^ 2 * δ_H ≤ a_min / 4 := by
          have h1 : δ_H ≤ a_min / (4 * M_H ^ 2) := (min_le_right _ _).trans (min_le_left _ _)
          have hM2 : 0 < 4 * M_H ^ 2 := by positivity
          have h2 := (le_div_iff₀ hM2).mp h1
          linarith
        have hs_le : s ≤ δ_H := hsI.2.trans ht1
        calc |⟪euc4FstCLM (childATap_H_col tr ((θ, w), s)) - θ, euc4FstCLM (dH_t ((θ, w), s))⟫|
            ≤ (M_H * s) * M_H := hcs.trans (mul_le_mul hdiff_le hdt (norm_nonneg _) (mul_nonneg (by linarith) hsI.1))
          _ = M_H ^ 2 * s := by ring
          _ ≤ M_H ^ 2 * δ_H := by nlinarith
          _ ≤ a_min / 4 := hδ_M
      have hdecomp : ⟪euc4FstCLM (childATap_H_col tr ((θ, w), s)), euc4FstCLM (dH_t ((θ, w), s))⟫ =
          ⟪θ, euc4FstCLM (dH_t ((θ, w), s))⟫ +
            ⟪euc4FstCLM (childATap_H_col tr ((θ, w), s)) - θ, euc4FstCLM (dH_t ((θ, w), s))⟫ := by
        rw [← inner_add_left, add_sub_cancel]
      linarith [(abs_le.mp herr_le).2]
    have hψ0 : ψ 0 = 0 := by
      dsimp only [ψ]
      rw [(childATap_H_col_at_zero tr hθ (hw.trans (by norm_num))).2, childATap_fst_euc2Prod, hθ]
      ring
    have hψt : 0 ≤ ψ t := hψ0 ▸ hmono ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
    have hsq_le : ‖euc4FstCLM (childATap_H_col tr ((θ, w), t))‖ ^ 2 ≤ (1 - (a_min / 2) * t) ^ 2 := by
      dsimp only [ψ] at hψt
      nlinarith [sq_nonneg ((a_min / 2) * t)]
    have hpos_rhs : 0 ≤ 1 - (a_min / 2) * t := by
      have h1 : δ_H ≤ 1 / (2 * a_min) := (min_le_right _ _).trans (min_le_right _ _)
      have h2 := (le_div_iff₀ (show 0 < 2 * a_min by positivity)).mp h1
      nlinarith
    nlinarith [norm_nonneg (euc4FstCLM (childATap_H_col tr ((θ, w), t)))]
  exact ⟨⟨δ_H, a_min, M_H, hδH_pos, hδH_le1.trans (min_le_right _ _), ha_pos, hM_ge4, hM_ge1,
    fun hθ hw ht0 ht1 => (hgood_of hθ hw ht0 ht1).1.1.1,
    fun hθ hw ht0 ht1 => (hgood_of hθ hw ht0 ht1).1.1.2.le,
    hDt_norm, hDist_le, hFst_norm_le,
    fun hθ hw ht0 ht1 => (hgood_of hθ hw ht0 ht1).1.2.2.le,
    fun {θ w t} hθ hw ht0 ht1 dw => by
      have hlt := (hgood_of hθ hw ht0 ht1).2.2
      have hle := (dH_w ((θ, w), t) - inr4).le_opNorm dw
      have hEq : (dH_w ((θ, w), t) - inr4) dw =
          fderiv ℝ (childATap_H_col tr) ((θ, w), t) ((0, dw), 0) - euc2ProdToEuc4 (0, dw) := rfl
      rw [hEq] at hle
      exact hle.trans (mul_le_mul_of_nonneg_right hlt.le (norm_nonneg dw))⟩⟩

end ChildATapCollarBoundsSec

#print axioms Poincare4DModern.Core.contDiffOn_childATap_H_col
#print axioms Poincare4DModern.Core.childATap_exists_collar_bounds

end Poincare4DModern.Core
