/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_InstB_03A2_ZadaptBarrierAndDisj4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_98B_V3BInteriorWallContract4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Step 2 `Φ_sub`-Inversion Disjointness & Base/Bend Helpers (`SwFinal_InstB_03A3`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_InstB_03A3_BendAdaptDisjAndHelpers4D`)

Compact (`≤ 22 KB`), `SwFinal_99B`-independent slice 3 of Step-2 adapter/splice assembly:
1. `swFinalInstB03A_bend_adapt_disj_ext`: `Φ_sub`-inversion disjointness of any strict-side
   bend/adapter subset against `A_ext_raw` via `SwP1Wire_03C3`'s `Z_adapt` dichotomy (zero `r_inj`).
2. `swFinalInstB03A_baseAll_isClosed`: closedness of `swFinalCrossABAllBasePunc C u δ`.
3. `swFinalInstB03A_bend_inRim_mem_base`: every inner-rim point (`‖u‖ = 1`) of `A_bend i` lies in
   the owning punctured base `swFinalBasePunc C u δ (swFinalGroupF_owner Sel i)`.
4. `swFinalInstB03A_bend_ownExt_disj`: full disjointness `A_bend i ⊥ A_ext_raw i`.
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

section BendAdaptDisj

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- **`Φ_sub`-Inversion Disjointness (`swFinalInstB03A_bend_adapt_disj_ext`)**:
Proves `hBend_ownExt` and `hAdapt_open_ownExt` directly from `SwP1Wire_03C3`'s `Z_adapt` dichotomy
and `InjOn (Φ_sub i.2) swFinalGroupA4Usub` — zero torus-thickening `r_inj` needed! -/
theorem swFinalInstB03A_bend_adapt_disj_ext
    (Φ_sub T_map : Euc4 → M) (isB isPos : Bool)
    {t_p lam c_tot : ℝ} (hlam0 : 0 < lam) (hctot0 : 0 < c_tot)
    (hΦ_inj : Set.InjOn Φ_sub swFinalGroupA4Usub)
    (hΦ_eval : ∀ (s₁ s₂ r_v : ℝ) (u_d : Euc 2), 3 / 4 ≤ r_v → ‖u_d‖ = 1 →
      Φ_sub (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • u_d)) =
        T_map (if isB then
          torusThickMap (rotAngle2D (swV3BGlue06ThetaAng s₂) torusAntiE0)
            (rotAngle2D (lam * s₁) (rotAngle2D t_p torusBaseE0))
            ((1 + c_tot * (r_v - 1)) • tgReflX2D false u_d)
        else
          torusThickMap (rotAngle2D (lam * s₁) (rotAngle2D t_p torusBaseE0))
            (rotAngle2D s₂ torusAntiE0)
            ((1 + c_tot * (r_v - 1)) • u_d)))
    (A_seg A_ext : Cdx25B2RegularAnnulus M) {S_dom : Set Euc4}
    (hSeg_strict : ∀ z ∈ S_dom, ∃ w ∈ swFinalGroupA4Usub, A_seg.F z = Φ_sub w ∧
      (if isPos then (1 : ℝ) else -1) * (w 1 - swFinalSeamAB_s2Wire isPos) < 0)
    (hExt_dich : ∀ z ∈ cdx25B_annulus, A_ext.F z ∉ A_seg.F '' S_dom ∨
      ∃ a v : Euc 2,
        ‖a - WithLp.toLp 2 ![swFinalSeamAB_thetaExit isB isPos t_p, swFinalSeamAB_phiExit isB isPos t_p]‖ <
          min (lam / 16) (1 / 64) ∧
        1 < ‖v‖ ∧ ‖v‖ < 1 + c_tot / 16 ∧
        0 ≤ (if isPos then (1 : ℝ) else -1) *
          ((if isB then a 0 else a 1) -
            (if isB then swFinalSeamAB_thetaExit isB isPos t_p else swFinalSeamAB_phiExit isB isPos t_p)) ∧
        A_ext.F z = T_map (sub24Prot_torAngleChart (euc2ProdToEuc4 (a, v)))) :
    Disjoint (A_seg.F '' S_dom) (A_ext.F '' cdx25B_annulus) := by
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨z_s, hzs, rfl⟩ ⟨z_e, hze, hEq⟩
  rcases hExt_dich z_e hze with hnot | ⟨a, v, ha_near, hv1, hv_hi, hdir, hT⟩
  · exact hnot ⟨z_s, hzs, hEq.symm⟩
  · obtain ⟨w, hwU, hSw, hw1_lt⟩ := hSeg_strict z_s hzs
    let a₀ : Euc 2 := WithLp.toLp 2 ![swFinalSeamAB_thetaExit isB isPos t_p, swFinalSeamAB_phiExit isB isPos t_p]
    have ha0_d : |a 0 - a₀ 0| < min (lam / 16) (1 / 64) :=
      lt_of_le_of_lt (by simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (a - a₀) (0 : Fin 2)) ha_near
    have ha1_d : |a 1 - a₀ 1| < min (lam / 16) (1 / 64) :=
      lt_of_le_of_lt (by simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (a - a₀) (1 : Fin 2)) ha_near
    let s₁ : ℝ := ((if isB then a 1 else a 0) - t_p) / lam
    let s₂ : ℝ := swFinalSeamAB_s2Wire isPos +
      (if isB then (6 / 25 : ℝ) * (a 0 - a₀ 0) else a 1 - a₀ 1)
    let r_v : ℝ := 1 + (‖v‖ - 1) / c_tot
    let u_raw : Euc 2 := ‖v‖⁻¹ • v
    let u_d : Euc 2 := if isB then tgReflX2D false u_raw else u_raw
    have hvpos : 0 < ‖v‖ := by linarith
    have huraw_n : ‖u_raw‖ = 1 := by
      dsimp only [u_raw]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvpos.le), inv_mul_cancel₀ hvpos.ne']
    have hud_n : ‖u_d‖ = 1 := by cases isB <;> simp [u_d, tgReflX2D_norm, huraw_n]
    have hrv_gt1 : 1 < r_v := by dsimp only [r_v]; linarith [div_pos (sub_pos.mpr hv1) hctot0]
    have hrv_lt : r_v < 17 / 16 := by
      dsimp only [r_v]
      have : (‖v‖ - 1) / c_tot < 1 / 16 := (div_lt_iff₀ hctot0).mpr (by linarith)
      linarith
    let w_a : Euc4 := euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • u_d)
    have hwaU : w_a ∈ swFinalGroupA4Usub := by
      refine ⟨?_, ?_, ?_⟩
      · change |s₁| < 3 / 16
        have hnum : |(if isB then a 1 else a 0) - t_p| < lam / 16 := by
          cases isB
          · simpa [a₀, swFinalSeamAB_thetaExit] using lt_of_lt_of_le ha0_d (min_le_left _ _)
          · simpa [a₀, swFinalSeamAB_phiExit] using lt_of_lt_of_le ha1_d (min_le_left _ _)
        dsimp only [s₁]; rw [abs_div, abs_of_pos hlam0, div_lt_iff₀ hlam0]; linarith
      · change |s₂| < 11 / 16
        have hd : |s₂ - swFinalSeamAB_s2Wire isPos| < 1 / 64 := by
          dsimp only [s₂]; rw [add_sub_cancel_left]
          cases isB <;> simp only [Bool.false_eq_true, ↓reduceIte]
          · exact lt_of_lt_of_le ha1_d (min_le_right _ _)
          · rw [abs_mul, abs_of_pos (by norm_num)]
            linarith [lt_of_lt_of_le ha0_d (min_le_right _ _)]
        have hwire : |swFinalSeamAB_s2Wire isPos| = 133 / 256 := by
          cases isPos <;> norm_num [swFinalSeamAB_s2Wire]
        have htri := abs_add_le (s₂ - swFinalSeamAB_s2Wire isPos) (swFinalSeamAB_s2Wire isPos)
        rw [sub_add_cancel, hwire] at htri; linarith
      · have hsn : euc4SndCLM w_a = r_v • u_d := by
          dsimp only [w_a, euc4SndCLM]; simp [euc4ToEuc2Prod_euc2ProdToEuc4]
        rw [hsn, norm_smul, Real.norm_of_nonneg (by linarith), hud_n, mul_one]; linarith
    have hPhi_wa : Φ_sub w_a = T_map (sub24Prot_torAngleChart (euc2ProdToEuc4 (a, v))) := by
      dsimp only [w_a]
      rw [hΦ_eval s₁ s₂ r_v u_d (by linarith) hud_n]
      have hlam_s1 : lam * s₁ = (if isB then a 1 else a 0) - t_p := mul_div_cancel₀ _ hlam0.ne'
      have hrv_c : 1 + c_tot * (r_v - 1) = ‖v‖ := by
        dsimp only [r_v]; rw [add_sub_cancel_left, mul_div_cancel₀ _ hctot0.ne']; ring
      have hv_eq : ‖v‖ • u_raw = v := by dsimp only [u_raw]; rw [smul_smul, mul_inv_cancel₀ hvpos.ne', one_smul]
      have hrefl_id : tgReflX2D false (tgReflX2D false u_raw) = u_raw := by
        ext j; fin_cases j <;> simp [tgReflX2D]
      have hrot_other : rotAngle2D (lam * s₁) (rotAngle2D t_p torusBaseE0) =
          rotAngle2D (if isB then a 1 else a 0) torusBaseE0 := by
        rw [← rotAngle2D_add, hlam_s1, sub_add_cancel]
      simp only [sub24Prot_torAngleChart, euc4ToEuc2Prod_euc2ProdToEuc4]
      cases isB <;> cases isPos <;> simp only [Bool.false_eq_true, ↓reduceIte, hrv_c, u_d, hrefl_id, hv_eq] at hrot_other ⊢
      · rw [hrot_other, swFinalInstB03A_rotAnti_add]
        have hs2e : s₂ + Real.pi = a 1 := by
          simp [s₂, a₀, swFinalSeamAB_s2Wire, swFinalSeamAB_phiExit]; ring
        rw [hs2e]
      · rw [hrot_other, swFinalInstB03A_rotAnti_sub]
        have hs2e : s₂ - Real.pi = a 1 := by
          simp [s₂, a₀, swFinalSeamAB_s2Wire, swFinalSeamAB_phiExit]; ring
        rw [hs2e]
      · rw [hrot_other, swFinalInstB03A_rotAnti_add]
        have hs2e : swV3BGlue06ThetaAng s₂ + Real.pi = a 0 := by
          simp [s₂, a₀, swFinalSeamAB_s2Wire, swFinalSeamAB_thetaExit, swV3BGlue06ThetaAng]; ring
        rw [hs2e]
      · rw [hrot_other, swFinalInstB03A_rotAnti_sub]
        have hs2e : swV3BGlue06ThetaAng s₂ - Real.pi = a 0 := by
          simp [s₂, a₀, swFinalSeamAB_s2Wire, swFinalSeamAB_thetaExit, swV3BGlue06ThetaAng]; ring
        rw [hs2e]
    have hweq : w = w_a := hΦ_inj hwU hwaU (by rw [← hSw, ← hEq, hT, hPhi_wa])
    have hw1_ge : 0 ≤ (if isPos then (1 : ℝ) else -1) * (w_a 1 - swFinalSeamAB_s2Wire isPos) := by
      have hwa1 : w_a 1 = s₂ := by simp [w_a, euc2ProdToEuc4]
      rw [hwa1]; dsimp only [s₂]; rw [add_sub_cancel_left]
      cases isB <;> simp only [Bool.false_eq_true, ↓reduceIte, a₀, Matrix.cons_val_zero, Matrix.cons_val_one] at hdir ⊢
      · exact hdir
      · rw [show (if isPos then (1 : ℝ) else -1) * ((6 / 25 : ℝ) * (a 0 - swFinalSeamAB_thetaExit true isPos t_p)) =
          (6 / 25 : ℝ) * ((if isPos then (1 : ℝ) else -1) * (a 0 - swFinalSeamAB_thetaExit true isPos t_p)) by ring]
        nlinarith
    rw [hweq] at hw1_lt; linarith

section Helpers

variable [SecondCountableTopology M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-- Closedness of the union of all punctured positive-branch base caps. -/
theorem swFinalInstB03A_baseAll_isClosed
    {oc : Sub24OutwardCaps Qv hLift} {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G}
    (C : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1))
    (u : ∀ x, Fin (swFinalGroupF_g Sel x) → Euc 2) (δ : ∀ x, Fin (swFinalGroupF_g Sel x) → ℝ)
    (hBase_lf : LocallyFinite (swFinalBasePunc C u δ)) :
    IsClosed (⋃ x : SwFinalGroupFPosIdx Sel, swFinalBasePunc C u δ x) := by
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let _ : CompactSpace StandardHandle := instCompactSpaceProd
  refine hBase_lf.isClosed_iUnion fun x => ?_
  have hS : IsClosed {p : StandardHandle | ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖} := by
    rw [show {p : StandardHandle | ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖} =
        ⋂ j : Fin (swFinalGroupF_g Sel x), {p : StandardHandle | δ x j ≤ ‖(p.1 : Euc 2) - u x j‖} by ext p; simp]
    exact isClosed_iInter fun j => isClosed_le continuous_const
      (((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm)
  exact (hS.isCompact.image (C x).disc.framing.continuous).isClosed

/-- Every inner-rim point (`‖u‖ = 1`) of `A_bend i` lies in its owning punctured base cap. -/
theorem swFinalInstB03A_bend_inRim_mem_base
    {oc : Sub24OutwardCaps Qv hLift} {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G}
    (C : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1))
    {R_src : SwFinalGroupFPosIdx Sel → ℝ}
    (u : ∀ x, Fin (swFinalGroupF_g Sel x) → Euc 2) (δ : ∀ x, Fin (swFinalGroupF_g Sel x) → ℝ)
    {ε_p : ∀ x, Fin (swFinalGroupF_g Sel x) → ℝ}
    (hCollar : SwFinalGroupA3CollarFields Sel R_src u δ ε_p)
    (A_bend : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M)
    (hRim_bend : ∀ x (j : Fin (swFinalGroupF_g Sel x)) (q : attachingRegion),
      (A_bend (swFinalGroupF_slot Sel x j)).F (handleToEuc4 q.1) =
        (C x).disc.extMap (euc2ProdToEuc4 (u x j + δ x j • q.1.1.1, q.1.2.1)))
    (i : Bool × S2BPuncIdx Sel) (z : Euc4) (hz : z ∈ cdx25B_annulus) (h1 : ‖(euc4ToEuc2Prod z).1‖ = 1) :
    (A_bend i).F z ∈ swFinalBasePunc C u δ (swFinalGroupF_owner Sel i) := by
  obtain ⟨⟨x, j⟩, hxj⟩ := (swFinalGroupF_slot_bijective Sel).2 i
  have hx_eq : swFinalGroupF_owner Sel i = x := by rw [← hxj]; exact swFinalGroupF_owner_slot Sel x j
  rw [hx_eq, ← hxj]
  let q : attachingRegion := ⟨(⟨(euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr h1.le⟩,
    ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hz.2.2⟩), mem_sphere_zero_iff_norm.mpr h1⟩
  have hzeq : z = handleToEuc4 q.1 := by rw [← euc2ProdToEuc4_euc4ToEuc2Prod z]; rfl
  rw [hzeq, hRim_bend x j q]
  have hδ0 : 0 < δ x j := hCollar.hδ0 x j
  have hε0 : 0 < ε_p x j := hCollar.hε0 x j
  have hq1 : ‖q.1.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
  have hu_in : ‖u x j + δ x j • q.1.1.1‖ < 1 := by
    have ht := norm_add_le (u x j) (δ x j • q.1.1.1)
    rw [norm_smul, Real.norm_of_nonneg hδ0.le, hq1, mul_one] at ht
    nlinarith [hCollar.hu_col_in x j, hCollar.hRsrc1 x, hδ0, hε0]
  let p_h : StandardHandle := (⟨u x j + δ x j • q.1.1.1, mem_closedBall_zero_iff.mpr hu_in.le⟩, q.1.2)
  refine ⟨p_h, fun k => ?_, by rw [← (C x).disc.extMap_eq]; rfl⟩
  by_cases hkj : k = j
  · subst hkj; change δ x k ≤ ‖(u x k + δ x k • q.1.1.1) - u x k‖
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ0.le, hq1, mul_one]
  · have hsep := hCollar.hu_col_disj x (Ne.symm hkj)
    have htri2 := norm_add_le (u x j - (u x j + δ x j • q.1.1.1)) ((u x j + δ x j • q.1.1.1) - u x k)
    rw [sub_add_sub_cancel] at htri2
    have hdn : ‖u x j - (u x j + δ x j • q.1.1.1)‖ = δ x j := by
      rw [show u x j - (u x j + δ x j • q.1.1.1) = -(δ x j • q.1.1.1) by module,
        norm_neg, norm_smul, Real.norm_of_nonneg hδ0.le, hq1, mul_one]
    have hεk : 0 < ε_p x k := hCollar.hε0 x k
    have hδk : 0 < δ x k := hCollar.hδ0 x k
    change δ x k ≤ ‖(u x j + δ x j • q.1.1.1) - u x k‖; nlinarith [htri2, hdn, hsep]

/-- Full disjointness `Disjoint ((A_bend i).F '' cdx25B_annulus) ((A_ext_raw i).F '' cdx25B_annulus)`
via inner-rim base exclusion + `Φ_sub`-inversion (`swFinalInstB03A_bend_adapt_disj_ext`). -/
theorem swFinalInstB03A_bend_ownExt_disj
    {oc : Sub24OutwardCaps Qv hLift} {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G}
    (C : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1))
    {R_src : SwFinalGroupFPosIdx Sel → ℝ}
    (u : ∀ x, Fin (swFinalGroupF_g Sel x) → Euc 2) (δ : ∀ x, Fin (swFinalGroupF_g Sel x) → ℝ)
    {ε_p : ∀ x, Fin (swFinalGroupF_g Sel x) → ℝ}
    (hCollar : SwFinalGroupA3CollarFields Sel R_src u δ ε_p)
    (t_p lam c_tot scale dv_fac : S2BPuncIdx Sel → ℝ) (σ_n : S2BPuncIdx Sel → Bool)
    (Φ_sub : S2BPuncIdx Sel → Euc4 → M)
    (A_bend A_ext_raw : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M)
    (R_v δ_eff : Bool × S2BPuncIdx Sel → ℝ) (i : Bool × S2BPuncIdx Sel)
    (hP : 0 < lam i.2 ∧ lam i.2 ≤ 1 / 4 ∧ 0 < c_tot i.2 ∧ c_tot i.2 ≤ 1 / 16 ∧
      0 < scale i.2 ∧ scale i.2 ≤ 1 / 8192 ∧ 0 < dv_fac i.2 ∧ dv_fac i.2 ≤ 1)
    (hRv_lo : 1 < R_v i - δ_eff i)
    (hΦ_inj : Set.InjOn (Φ_sub i.2) swFinalGroupA4Usub)
    (hΦ_eval : ∀ (s₁ s₂ r_v : ℝ) (u_d : Euc 2), 3 / 4 ≤ r_v → ‖u_d‖ = 1 →
      Φ_sub i.2 (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • u_d)) =
        (S1.t (swFinalGroupA4Tor Sel i.2).1).torusMap (swFinalGroupA4Tor Sel i.2).2
          (if swFinalGroupA4IsB Sel i.2 then
            torusThickMap (rotAngle2D (swV3BGlue06ThetaAng s₂) torusAntiE0)
              (rotAngle2D (lam i.2 * s₁) (rotAngle2D (t_p i.2) torusBaseE0))
              ((1 + c_tot i.2 * (r_v - 1)) • tgReflX2D false u_d)
          else
            torusThickMap (rotAngle2D (lam i.2 * s₁) (rotAngle2D (t_p i.2) torusBaseE0))
              (rotAngle2D s₂ torusAntiE0)
              ((1 + c_tot i.2 * (r_v - 1)) • u_d)))
    (hRim_bend : ∀ x (j : Fin (swFinalGroupF_g Sel x)) (q : attachingRegion),
      (A_bend (swFinalGroupF_slot Sel x j)).F (handleToEuc4 q.1) =
        (C x).disc.extMap (euc2ProdToEuc4 (u x j + δ x j • q.1.1.1, q.1.2.1)))
    (hBend_outerRim : ∀ (q : attachingRegion),
      (A_bend i).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) = Φ_sub i.2 (euc2ProdToEuc4
        (WithLp.toLp 2 ![scale i.2 * q.1.2.1 0, swFinalSeamAB_s2Bend i.1],
         (67 / 64 + (if σ_n i.2 then (1 : ℝ) else -1) * (dv_fac i.2 * (scale i.2 / 9)) * q.1.2.1 1) •
           tgReflX2D i.1 q.1.1.1)))
    (hBend_inU : ∀ z ∈ cdx25B_annulus, ∃ w ∈ swFinalGroupA4Usub, (A_bend i).F z = Φ_sub i.2 w ∧
      (if i.1 then 3 / 8 < w 1 ∧ w 1 < 5 / 8 else -(5 / 8) < w 1 ∧ w 1 < -(3 / 8)) ∧
      1 < ‖euc4SndCLM w‖ ∧ (1 < ‖euc4FstCLM z‖ → ‖euc4SndCLM w‖ < 17 / 16) ∧
      (z ∈ cdx25B_openAnnulus → (if i.1 then (1 : ℝ) else -1) * (w 1 - swFinalSeamAB_s2Bend i.1) < 0))
    (hExt_ownBase : Disjoint ((A_ext_raw i).F '' cdx25B_annulus) (swFinalBasePunc C u δ (swFinalGroupF_owner Sel i)))
    (hExt_dich : ∀ z ∈ cdx25B_annulus,
      (A_ext_raw i).F z ∉ swFinalInstB03AZadapt Φ_sub A_bend i ∨
        let isB := swFinalGroupA4IsB Sel i.2;
        ∃ a v : Euc 2,
          ‖a - WithLp.toLp 2 ![swFinalSeamAB_thetaExit isB i.1 (t_p i.2), swFinalSeamAB_phiExit isB i.1 (t_p i.2)]‖ <
            min (lam i.2 / 16) (1 / 64) ∧
          R_v i - δ_eff i ≤ ‖v‖ ∧ ‖v‖ < 1 + c_tot i.2 / 16 ∧
          0 ≤ (if i.1 then (1 : ℝ) else -1) *
            ((if isB then a 0 else a 1) -
              (if isB then swFinalSeamAB_thetaExit isB i.1 (t_p i.2) else swFinalSeamAB_phiExit isB i.1 (t_p i.2))) ∧
          (A_ext_raw i).F z = (S1.t (swFinalGroupA4Tor Sel i.2).1).torusMap (swFinalGroupA4Tor Sel i.2).2
            (sub24Prot_torAngleChart (euc2ProdToEuc4 (a, v)))) :
    Disjoint ((A_bend i).F '' cdx25B_annulus) ((A_ext_raw i).F '' cdx25B_annulus) := by
  refine Set.disjoint_left.mpr ?_
  rintro y ⟨zb, hzb, rfl⟩ ⟨ze, hze, hEq⟩
  by_cases h1 : ‖(euc4ToEuc2Prod zb).1‖ = 1
  · exact Set.disjoint_left.mp hExt_ownBase ⟨ze, hze, hEq⟩
      (swFinalInstB03A_bend_inRim_mem_base C u δ hCollar A_bend hRim_bend i zb hzb h1)
  · have hgt1 : 1 < ‖(euc4ToEuc2Prod zb).1‖ := lt_of_le_of_ne hzb.1 (Ne.symm h1)
    have hDisj := swFinalInstB03A_bend_adapt_disj_ext (Φ_sub i.2)
      ((S1.t (swFinalGroupA4Tor Sel i.2).1).torusMap (swFinalGroupA4Tor Sel i.2).2)
      (swFinalGroupA4IsB Sel i.2) i.1 hP.1 hP.2.2.1 hΦ_inj hΦ_eval
      (A_bend i) (A_ext_raw i) (S_dom := {z ∈ cdx25B_annulus | 1 < ‖(euc4ToEuc2Prod z).1‖})
      (fun z ⟨hz, _⟩ => by
        obtain ⟨w, hwU, hBw, _, _, _, hopen⟩ := hBend_inU z hz
        refine ⟨w, hwU, hBw, ?_⟩
        by_cases h32 : ‖(euc4ToEuc2Prod z).1‖ < 3 / 2
        · have hlt := hopen ⟨hz.1, h32, hz.2.2⟩
          cases hP1 : i.1 <;> simp only [hP1, Bool.false_eq_true, ↓reduceIte, swFinalSeamAB_s2Bend, swFinalSeamAB_s2Wire] at hlt ⊢ <;>
            linarith
        · have h32eq : ‖(euc4ToEuc2Prod z).1‖ = 3 / 2 := le_antisymm hz.2.1 (not_lt.mp h32)
          let q : attachingRegion := ⟨(⟨(2 / 3 : ℝ) • (euc4ToEuc2Prod z).1, mem_closedBall_zero_iff.mpr (by
              rw [norm_smul, Real.norm_of_nonneg (by norm_num), h32eq]; norm_num)⟩,
            ⟨(euc4ToEuc2Prod z).2, mem_closedBall_zero_iff.mpr hz.2.2⟩),
            mem_sphere_zero_iff_norm.mpr (by rw [norm_smul, Real.norm_of_nonneg (by norm_num), h32eq]; norm_num)⟩
          have hzeq : z = euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1) := by
            rw [← euc2ProdToEuc4_euc4ToEuc2Prod z]; congr 1; refine Prod.ext ?_ rfl
            change (euc4ToEuc2Prod z).1 = (3 / 2 : ℝ) • ((2 / 3 : ℝ) • (euc4ToEuc2Prod z).1)
            rw [smul_smul]; norm_num
          have hOuter := hBend_outerRim q; rw [← hzeq, hBw] at hOuter
          let w₀ : Euc4 := euc2ProdToEuc4
            (WithLp.toLp 2 ![scale i.2 * q.1.2.1 0, swFinalSeamAB_s2Bend i.1],
             (67 / 64 + (if σ_n i.2 then (1 : ℝ) else -1) * (dv_fac i.2 * (scale i.2 / 9)) * q.1.2.1 1) •
               tgReflX2D i.1 q.1.1.1)
          have hw0U : w₀ ∈ swFinalGroupA4Usub := by
            have hq0 : |q.1.2.1 0| ≤ 1 :=
              (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 (0 : Fin 2)).trans (mem_closedBall_zero_iff.mp q.1.2.2)
            have hq1 : |q.1.2.1 1| ≤ 1 :=
              (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 (1 : Fin 2)).trans (mem_closedBall_zero_iff.mp q.1.2.2)
            have hsc := hP.2.2.2.2.1; have hsch := hP.2.2.2.2.2.1
            have hdv0 := hP.2.2.2.2.2.2.1; have hdv1 := hP.2.2.2.2.2.2.2
            refine ⟨?_, ?_, ?_⟩
            · change |scale i.2 * q.1.2.1 0| < 3 / 16; rw [abs_mul, abs_of_pos hsc]; nlinarith
            · change |swFinalSeamAB_s2Bend i.1| < 11 / 16; cases i.1 <;> norm_num [swFinalSeamAB_s2Bend]
            · have hsn : euc4SndCLM w₀ = (67 / 64 + (if σ_n i.2 then (1 : ℝ) else -1) * (dv_fac i.2 * (scale i.2 / 9)) * q.1.2.1 1) •
                  tgReflX2D i.1 q.1.1.1 := by dsimp only [w₀, euc4SndCLM]; simp [euc4ToEuc2Prod_euc2ProdToEuc4]
              rw [hsn, norm_smul, tgReflX2D_norm, mem_sphere_zero_iff_norm.mp q.2, mul_one]
              have hbd : |(if σ_n i.2 then (1 : ℝ) else -1) * (dv_fac i.2 * (scale i.2 / 9)) * q.1.2.1 1| ≤ 1 / (8192 * 9) := by
                rw [abs_mul, abs_mul, show |(if σ_n i.2 then (1 : ℝ) else -1)| = 1 by cases σ_n i.2 <;> norm_num,
                  one_mul, abs_of_pos (by positivity)]
                have hdv_sc : dv_fac i.2 * (scale i.2 / 9) ≤ 1 / (8192 * 9) := by nlinarith
                nlinarith [abs_nonneg (q.1.2.1 1)]
              rw [Real.norm_eq_abs, abs_of_pos (by linarith [(abs_le.mp hbd).1])]; linarith [(abs_le.mp hbd).2]
          have hweq : w = w₀ := hΦ_inj hwU hw0U hOuter
          rw [hweq]; change (if i.1 then (1 : ℝ) else -1) * (swFinalSeamAB_s2Bend i.1 - swFinalSeamAB_s2Wire i.1) < 0
          cases i.1 <;> norm_num [swFinalSeamAB_s2Bend, swFinalSeamAB_s2Wire])
      (fun z hz => by
        rcases hExt_dich z hz with hnot | ⟨a, v, ha, hvlo, hvhi, hdir, hT⟩
        · exact Or.inl fun ⟨z', hz', hEq'⟩ => hnot (Or.inl ⟨z', hz'.1, hEq'⟩)
        · exact Or.inr ⟨a, v, ha, lt_of_lt_of_le hRv_lo hvlo, hvhi, hdir, hT⟩)
    exact Set.disjoint_left.mp hDisj ⟨zb, ⟨hzb, hgt1⟩, rfl⟩ ⟨ze, hze, hEq⟩

end Helpers

/-- Pairwise disjointness of `A_adapt`, cross-slot `A_bend i ⊥ A_adapt j`, and open-annulus
`A_bend i (open) ⊥ A_adapt i` via `Φ_sub` injectivity and sign separation. -/
theorem swFinalInstB03A_adapt_and_bend_disj {PIdx : Type}
    (Φ_sub : PIdx → Euc4 → M)
    (A_bend A_adapt : Bool × PIdx → Cdx25B2RegularAnnulus M)
    (hΦ_inj : ∀ p, Set.InjOn (Φ_sub p) swFinalGroupA4Usub)
    (hΦ_pw : Pairwise (Disjoint on fun p => Φ_sub p '' swFinalGroupA4Usub))
    (hBend_inU : ∀ i : Bool × PIdx, ∀ z ∈ cdx25B_annulus, ∃ w ∈ swFinalGroupA4Usub, (A_bend i).F z = Φ_sub i.2 w ∧
      (if i.1 then 3 / 8 < w 1 ∧ w 1 < 5 / 8 else -(5 / 8) < w 1 ∧ w 1 < -(3 / 8)) ∧
      (z ∈ cdx25B_openAnnulus → (if i.1 then (1 : ℝ) else -1) * (w 1 - swFinalSeamAB_s2Bend i.1) < 0))
    (hAd_inU : ∀ i : Bool × PIdx, ∀ z ∈ cdx25B_annulus, ∃ w ∈ swFinalGroupA4Usub, (A_adapt i).F z = Φ_sub i.2 w ∧
      (if i.1 then swFinalSeamAB_s2Bend true ≤ w 1 ∧ w 1 ≤ swFinalSeamAB_s2Wire true
        else swFinalSeamAB_s2Wire false ≤ w 1 ∧ w 1 ≤ swFinalSeamAB_s2Bend false)) :
    Pairwise (Disjoint on fun i : Bool × PIdx => (A_adapt i).F '' cdx25B_annulus) ∧
    (∀ i j : Bool × PIdx, j ≠ i → Disjoint ((A_bend i).F '' cdx25B_annulus) ((A_adapt j).F '' cdx25B_annulus)) ∧
    (∀ i : Bool × PIdx, Disjoint ((A_bend i).F '' cdx25B_openAnnulus) ((A_adapt i).F '' cdx25B_annulus)) := by
  have hOpen : cdx25B_openAnnulus ⊆ cdx25B_annulus := fun _ hz => ⟨hz.1, hz.2.1.le, hz.2.2⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij; refine Set.disjoint_left.mpr fun _ ⟨zi, hzi, hEq1⟩ ⟨zj, hzj, hEq2⟩ => ?_
    obtain ⟨wi, hwiU, hAi, hwi1⟩ := hAd_inU i zi hzi
    obtain ⟨wj, hwjU, hAj, hwj1⟩ := hAd_inU j zj hzj
    by_cases hp : i.2 = j.2
    · have hb : i.1 ≠ j.1 := fun h => hij (Prod.ext h hp)
      have hweq : wi = wj := hΦ_inj i.2 hwiU hwjU (by rw [← hAi, hEq1, ← hEq2, hAj, hp])
      rw [hweq] at hwi1
      cases h1 : i.1 <;> cases h2 : j.1 <;>
        simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, swFinalSeamAB_s2Bend, swFinalSeamAB_s2Wire] at hb hwi1 hwj1
      · exact hb rfl
      · linarith [hwi1.2, hwj1.1]
      · linarith [hwi1.1, hwj1.2]
      · exact hb rfl
    · exact Set.disjoint_left.mp (hΦ_pw hp) ⟨wi, hwiU, hAi.symm.trans hEq1⟩ ⟨wj, hwjU, hAj.symm.trans hEq2⟩
  · intro i j hji; refine Set.disjoint_left.mpr fun _ ⟨zi, hzi, hEq1⟩ ⟨zj, hzj, hEq2⟩ => ?_
    obtain ⟨wi, hwiU, hBi, hwi1, _⟩ := hBend_inU i zi hzi
    obtain ⟨wj, hwjU, hAj, hwj1⟩ := hAd_inU j zj hzj
    by_cases hp : i.2 = j.2
    · have hb : i.1 ≠ j.1 := fun h => hji (Prod.ext h.symm hp.symm)
      have hweq : wi = wj := hΦ_inj i.2 hwiU hwjU (by rw [← hBi, hEq1, ← hEq2, hAj, hp])
      rw [hweq] at hwi1
      cases h1 : i.1 <;> cases h2 : j.1 <;>
        simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, swFinalSeamAB_s2Bend, swFinalSeamAB_s2Wire] at hb hwi1 hwj1
      · exact hb rfl
      · linarith [hwi1.2, hwj1.1]
      · linarith [hwi1.1, hwj1.2]
      · exact hb rfl
    · exact Set.disjoint_left.mp (hΦ_pw hp) ⟨wi, hwiU, hBi.symm.trans hEq1⟩ ⟨wj, hwjU, hAj.symm.trans hEq2⟩
  · intro i; refine Set.disjoint_left.mpr fun _ ⟨zi, hzi, hEq1⟩ ⟨zj, hzj, hEq2⟩ => ?_
    obtain ⟨wi, hwiU, hBi, _, hlt⟩ := hBend_inU i zi (hOpen hzi)
    obtain ⟨wj, hwjU, hAj, hwj1⟩ := hAd_inU i zj hzj
    have hweq : wi = wj := hΦ_inj i.2 hwiU hwjU (by rw [← hBi, hEq1, ← hEq2, hAj])
    have hlt' := hlt hzi; rw [hweq] at hlt'
    cases hP : i.1 <;> simp only [hP, Bool.false_eq_true, ↓reduceIte, swFinalSeamAB_s2Bend] at hwj1 hlt' <;>
      linarith [hwj1.1, hwj1.2]

end BendAdaptDisj

#print axioms Poincare4DModern.Core.swFinalInstB03A_bend_adapt_disj_ext
#print axioms Poincare4DModern.Core.swFinalInstB03A_baseAll_isClosed
#print axioms Poincare4DModern.Core.swFinalInstB03A_bend_inRim_mem_base
#print axioms Poincare4DModern.Core.swFinalInstB03A_bend_ownExt_disj
#print axioms Poincare4DModern.Core.swFinalInstB03A_adapt_and_bend_disj

end Poincare4DModern.Core
