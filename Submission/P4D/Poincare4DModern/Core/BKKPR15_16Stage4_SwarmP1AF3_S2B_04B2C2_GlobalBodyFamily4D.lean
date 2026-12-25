import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S2B_04B2C1_GluedNecksAndOuterShells4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Stage-4 `Sub2.5` — S2B Module 04B2C2: Global Stage-2 Body Family
(`BKKPR15_16Stage4_SwarmP1AF3_S2B_04B2C2_GlobalBodyFamily4D`)

Builds the complete, globally pairwise-disjoint Stage-2 pushed-cap body family `S2BGlobalBodyData`
from `S2BGlobalShellPlan` and `S2BGluedNeckAndOuterData`:

1. **Radial-Derivative Open-Cap vs Own-Torus Clearance (`s2b_open_cap_disj_own_torus`)**:
   Uses `S2BCollarTransition.hRad_neg` to prove `‖torusThickInvV (tr.H (handleToEuc4 p))‖ > 1` on
   an outer collar `{r_rad ≤ ‖p.1‖ < 1}` at full normal width, combined with `G.open_disj` normal
   thinning on `{‖p.1‖ ≤ r_rad}`, yielding `hC_punc_lower` and `hOpen_lower`.
2. **Full Outer-Collar Inclusion (`s2b_outerCollar_subset_closedHalf_union_retBase`)**:
   Every full outer collar lies inside `outerCollarClosedHalf ∪ swarmRetainedBase`, giving
   automatic `parOwnCollar` and `parForeignCollar` clearances for all Stage-2 necks and shells.
3. **Global Body Family (`S2BGlobalBodyData`, `s2b_exists_globalBodyData`)**:
   - Voronoi separates kept cores + boundaries (`KeepCoreBdy x`) across all branches `x`.
   - Thins every `G.C x` via `s2b_pushed_punctured_cap_body_of_glued` (when `Sel.P x ≠ ∅`) or
     `exists_thinNormal_injOn_punctured_v5` + `s2b_exists_thinNormal_disj_closed` (when `Sel.P x = ∅`).
   - Proves global pairwise disjointness of all Stage-2 bodies (`hBody_pw`), closedness & local
     finiteness (`hBody_lf`, `hBody_union_cl`), body diameter at `extra05E_r1BodyRadius η_fill`
     (`05E_04B0.extra05E_sub25_bodyCarrier_small`), and ALL obstacle clearances (`S1.T`, `outerCollar`,
     `localFill`, `M_A1`, `exactDualCore`, `crescent`, `stage3WhitneyObstacle`, and Obstruction-16-free
     `s2bThinCapBdyB Qv ρ_B`)!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: Open-Cap vs Own-Torus Clearance & Outer-Collar Inclusion -/

section OpenCapAndCollarHelpers

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

omit [SecondCountableTopology M] in
/-- **Radial-Derivative Open-Cap vs Own-Torus Separation (`s2b_open_cap_disj_own_torus`)**:
Uses `tr.hRad_neg` to show `‖torusThickInvV (tr.H (handleToEuc4 p))‖ > 1` on `{r_rad ≤ ‖p.1‖ < 1}`
at full normal width, plus normal thinning on `{‖p.1‖ ≤ r_rad}` from `hCore_disj`. -/
theorem s2b_open_cap_disj_own_torus
    {G : Euc4 → M} {UG V_inj : Set Euc4}
    (hG_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ G UG)
    (hMod_UG : modelPuncturedTorus4D ⊆ UG)
    (hMod_Vinj : modelPuncturedTorus4D ⊆ V_inj)
    (hG_inj : Set.InjOn G V_inj)
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    {C : SmoothCap4D b} {isB : Bool}
    (tr : S2BCollarTransition G V_inj C isB)
    (hCore_disj : Disjoint (C.disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2})
      (G '' modelPuncturedTorus4D)) :
    ∃ (r_open ρ_open : ℝ), 1 / 2 ≤ r_open ∧ r_open < 1 ∧ 0 < ρ_open ∧ ρ_open ≤ 1 ∧
      ∀ {ρ' r₀ : ℝ} (hρ'0 : 0 < ρ') (hρ'1 : ρ' ≤ 1) (hr0 : 0 < r₀) (hr1 : r₀ < 1),
        r_open ≤ r₀ → ρ' ≤ ρ_open →
        Disjoint ((C.thinNormal hρ'0 hρ'1 hr0 hr1).disc.framing ''
          {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) (G '' modelPuncturedTorus4D) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let g : Euc4 → ℝ := fun z => ‖torusThickInvV (tr.H z)‖ ^ 2 - 1
  have hg_cd : ContDiffOn ℝ ∞ g tr.W_col :=
    (s2b_contDiff_norm_sq_euc2'.comp_contDiffOn
      (((contDiff_snd.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).comp tr.hH_cd
        fun _ hz => tr.hV_sub_dom (tr.hH_mapsTo hz))).sub contDiffOn_const
  let radVec : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (euc4FstCLM z, 0)
  have hradVec_cont : Continuous radVec :=
    euc2ProdToEuc4CLM.continuous.comp (euc4FstCLM.continuous.prodMk continuous_const)
  let dg : Euc4 → ℝ := fun z => fderiv ℝ g z (radVec z)
  have hdg_cont : ContinuousOn dg tr.W_col :=
    (hg_cd.continuousOn_fderiv_of_isOpen tr.hW_open (by simp)).clm_apply hradVec_cont.continuousOn
  let U_neg : Set Euc4 := tr.W_col ∩ dg ⁻¹' Set.Iio 0
  have hUneg_open : IsOpen U_neg := hdg_cont.isOpen_inter_preimage tr.hW_open isOpen_Iio
  have hAtt_Uneg : s2bAttachingCompact ⊆ U_neg := fun z hz => ⟨tr.hAtt_sub hz, tr.hRad_neg z hz⟩
  obtain ⟨δ_r, hδr0, hδr_sub⟩ := s2bAttachingCompact_isCompact.exists_thickening_subset_open hUneg_open hAtt_Uneg
  let r_rad : ℝ := max (1 / 2) (1 - δ_r / 2)
  have hrrad_ge : 1 / 2 ≤ r_rad := le_max_left _ _
  have hrrad_lt1 : r_rad < 1 := max_lt (by norm_num) (by linarith only [hδr0])
  -- Outer open annulus `{r_rad ≤ ‖p.1‖ < 1}` avoids `G '' modelPuncturedTorus4D` at full normal width!
  have hOuter_disj : ∀ p : StandardHandle, r_rad ≤ ‖(p.1 : Euc 2)‖ → ‖(p.1 : Euc 2)‖ < 1 →
      C.disc.framing p ∉ G '' modelPuncturedTorus4D := by
    intro p hp_ge hp_lt hmem
    rcases hmem with ⟨z_m, hzm_mod, hEq⟩
    have hrp_pos : 0 < ‖(p.1 : Euc 2)‖ := lt_of_lt_of_le (by norm_num) (hrrad_ge.trans hp_ge)
    set r_p : ℝ := ‖(p.1 : Euc 2)‖
    let θ : Euc 2 := r_p⁻¹ • (p.1 : Euc 2)
    have hθ_n : ‖θ‖ = 1 := by
      dsimp only [θ]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrp_pos.le), inv_mul_cancel₀ hrp_pos.ne']
    let γ : ℝ → Euc4 := fun t => euc2ProdToEuc4 (t • θ, p.2.1)
    have hγ_rp : γ r_p = handleToEuc4 p := by
      dsimp only [γ, θ, handleToEuc4]
      rw [smul_smul, mul_inv_cancel₀ hrp_pos.ne', one_smul]
    let p_att : attachingRegion :=
      ⟨(⟨θ, mem_closedBall_zero_iff.mpr hθ_n.le⟩, p.2), mem_sphere_zero_iff_norm.mpr hθ_n⟩
    have hγ_1 : γ 1 = handleToEuc4 p_att.1 := by dsimp only [γ, p_att, handleToEuc4]; rw [one_smul]
    have hγ1_att : γ 1 ∈ s2bAttachingCompact :=
      ⟨by change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1‖ = 1; rw [euc4ToEuc2Prod_euc2ProdToEuc4, one_smul, hθ_n],
       by change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).2‖ ≤ 1; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_closedBall_zero_iff.mp p.2.2⟩
    have hγ_Uneg : ∀ t ∈ Set.Icc r_p 1, γ t ∈ U_neg := fun t ht => by
      apply hδr_sub; refine Metric.mem_thickening_iff.mpr ⟨γ 1, hγ1_att, ?_⟩
      rw [dist_eq_norm]
      have hsub : γ t - γ 1 = euc2ProdToEuc4 ((t - 1) • θ, 0) := by
        dsimp only [γ]; rw [sub_smul, one_smul]; ext i; fin_cases i <;> simp [euc2ProdToEuc4, mkEuc4]
      rw [hsub]
      have hsq : ‖euc2ProdToEuc4 ((t - 1) • θ, (0 : Euc 2))‖ ^ 2 = (1 - t) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
        simp only [euc2ProdToEuc4, mkEuc4, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Real.norm_eq_abs, sq_abs]
        have h1 : θ 0 ^ 2 + θ 1 ^ 2 = 1 := by
          have := EuclideanSpace.norm_sq_eq θ; rw [Fin.sum_univ_two, hθ_n] at this
          simpa [Real.norm_eq_abs] using this.symm
        nlinarith only [h1]
      have hnm : ‖euc2ProdToEuc4 ((t - 1) • θ, (0 : Euc 2))‖ = 1 - t := by
        nlinarith only [hsq, ht.2, norm_nonneg (euc2ProdToEuc4 ((t - 1) • θ, (0 : Euc 2)))]
      rw [hnm]; linarith only [ht.1, (le_max_right (1 / 2) (1 - δ_r / 2)).trans hp_ge, hδr0]
    have hγ_deriv (t : ℝ) : HasDerivAt γ (euc2ProdToEuc4 (θ, 0)) t := by
      have hγ_eq : γ = fun t : ℝ => t • euc2ProdToEuc4 (θ, 0) + euc2ProdToEuc4 (0, p.2.1) := by
        ext s i; fin_cases i <;> simp [γ, euc2ProdToEuc4, mkEuc4]
      rw [hγ_eq]
      have h1 := ((hasDerivAt_id t).smul_const (euc2ProdToEuc4 (θ, (0 : Euc 2)))).add_const
        (euc2ProdToEuc4 ((0 : Euc 2), p.2.1))
      rwa [one_smul] at h1
    have hcomp_deriv (t : ℝ) (ht : t ∈ Set.Icc r_p 1) :
        HasDerivAt (g ∘ γ) (fderiv ℝ g (γ t) (euc2ProdToEuc4 (θ, 0))) t :=
      ((hg_cd.contDiffAt (tr.hW_open.mem_nhds (hγ_Uneg t ht).1)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
        t (hγ_deriv t)
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (g ∘ γ)
      (fun t => fderiv ℝ g (γ t) (euc2ProdToEuc4 (θ, 0))) hp_lt
      (fun t ht => (hcomp_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht => hcomp_deriv t ⟨ht.1.le, ht.2.le⟩)
    have hξ_pos : 0 < ξ := lt_trans hrp_pos hξ.1
    have hrad_eq : radVec (γ ξ) = ξ • euc2ProdToEuc4 (θ, 0) := by
      dsimp only [radVec, γ]
      have hf : euc4FstCLM (euc2ProdToEuc4 (ξ • θ, p.2.1)) = ξ • θ := by
        change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      rw [hf]; ext i; fin_cases i <;> simp [euc2ProdToEuc4, mkEuc4]
    have hdg_neg : fderiv ℝ g (γ ξ) (euc2ProdToEuc4 (θ, 0)) < 0 := by
      have h1 : dg (γ ξ) < 0 := (hγ_Uneg ξ ⟨hξ.1.le, hξ.2.le⟩).2
      change fderiv ℝ g (γ ξ) (radVec (γ ξ)) < 0 at h1
      rw [hrad_eq, map_smul, smul_eq_mul] at h1
      nlinarith only [h1, hξ_pos]
    have hg1 : g (γ 1) = 0 := by
      dsimp only [g]; rw [hγ_1, tr.hH_att p_att]
      cases isB
      · simp only [Bool.false_eq_true, ↓reduceIte, torusBasisAMap]
        set v := rotAngle2D ((1 / 8 : ℝ) * (p_att.1.2 : Euc 2) 1) torusBaseE0
        have hv : ‖v‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
        have hinv := torusThickInv_leftInverse_open
          (θ := p_att.1.1.1) (φ := rotAngle2D ((1 / 8 : ℝ) * (p_att.1.2 : Euc 2) 0) torusAntiE0) (v := v)
          (mem_sphere_zero_iff_norm.mp p_att.2) (by rw [norm_rotAngle2D, norm_torusAntiE0])
          (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v (0 : Fin 2)).trans_eq hv).trans_lt (by norm_num))
          (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v (1 : Fin 2)).trans_eq hv).trans_lt (by norm_num))
        rw [hinv.2.2.1, hv]; norm_num
      · simp only [↓reduceIte, torusBasisBMap]
        set v := rotAngle2D ((1 / 8 : ℝ) * (p_att.1.2 : Euc 2) 1) torusAntiE0
        have hv : ‖v‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
        have hinv := torusThickInv_leftInverse_open
          (θ := rotAngle2D ((1 / 8 : ℝ) * (p_att.1.2 : Euc 2) 0) torusAntiE0) (φ := p_att.1.1.1) (v := v)
          (by rw [norm_rotAngle2D, norm_torusAntiE0]) (mem_sphere_zero_iff_norm.mp p_att.2)
          (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v (0 : Fin 2)).trans_eq hv).trans_lt (by norm_num))
          (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v (1 : Fin 2)).trans_eq hv).trans_lt (by norm_num))
        rw [hinv.2.2.1, hv]; norm_num
    have hmul := congrArg (· * (1 - r_p)) hslope
    rw [div_mul_cancel₀ _ (by linarith only [hp_lt] : (1 : ℝ) - r_p ≠ 0)] at hmul
    have hgrp_pos : 0 < g (γ r_p) := by
      dsimp only [Function.comp_apply] at hmul; rw [hg1] at hmul; nlinarith only [hmul, hdg_neg, hp_lt]
    rw [hγ_rp] at hgrp_pos
    have hHp_W : handleToEuc4 p ∈ tr.W_col := hγ_rp ▸ (hγ_Uneg r_p ⟨le_rfl, hp_lt.le⟩).1
    have hGH := tr.hGH _ hHp_W
    rw [C.disc.extMap_eq p] at hGH
    have hHzm : tr.H (handleToEuc4 p) = z_m :=
      hG_inj (tr.hV_sub_inj (tr.hH_mapsTo hHp_W)) (hMod_Vinj hzm_mod) (hGH.trans hEq.symm)
    rcases hzm_mod with ⟨⟨⟨θm, φm⟩, vm⟩, _, rfl⟩
    have hvm : ‖vm.1‖ ≤ 1 := mem_closedBall_zero_iff.mp vm.2
    have hinv := torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θm.2)
      (mem_sphere_zero_iff_norm.mp φm.2) hvm
    dsimp only [g] at hgrp_pos
    rw [hHzm, hinv.2.2] at hgrp_pos
    nlinarith only [hgrp_pos, hvm, norm_nonneg vm.1]
  -- Inner compact disk `{‖u‖ ≤ r_rad}` avoids closed `G '' modelPuncturedTorus4D` via normal thinning!
  have hTor_cl : IsClosed (G '' modelPuncturedTorus4D) :=
    (s2b_isCompact_modelPuncturedTorus4D.image_of_continuousOn (hG_cd.continuousOn.mono hMod_UG)).isClosed
  let A_in : Set Euc4 := (fun u : ClosedD2 => euc2ProdToEuc4 (u.1, 0)) '' {u : ClosedD2 | ‖(u : Euc 2)‖ ≤ r_rad}
  have hAin_cpt : IsCompact A_in :=
    (isClosed_le continuous_subtype_val.norm continuous_const).isCompact.image
      (euc2ProdToEuc4CLM.continuous.comp (continuous_subtype_val.prodMk continuous_const))
  have hAin_sub : A_in ⊆ C.disc.extMap ⁻¹' (G '' modelPuncturedTorus4D)ᶜ := by
    rintro _ ⟨u, hu, rfl⟩
    change C.disc.extMap (handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩)) ∉ G '' modelPuncturedTorus4D
    rw [C.disc.extMap_eq]
    exact Set.disjoint_left.mp hCore_disj ⟨u, mem_ball_zero_iff.mpr (hu.trans_lt hrrad_lt1), rfl⟩
  obtain ⟨δ_in, hδin0, hδin_sub⟩ := hAin_cpt.exists_thickening_subset_open
    (hTor_cl.isOpen_compl.preimage C.disc.contMDiff_extMap.continuous) hAin_sub
  let ρ_open : ℝ := min 1 (δ_in / 2)
  refine ⟨r_rad, ρ_open, hrrad_ge, hrrad_lt1, lt_min zero_lt_one (half_pos hδin0), min_le_left _ _,
    fun {ρ' r₀} hρ'0 hρ'1 hr0 hr1 hr_le hρ_le => ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨p, hpOpen, rfl⟩ hmem
  by_cases hge : r_rad ≤ ‖(p.1 : Euc 2)‖
  · let s : ℝ := thinNormalScale ρ' r₀ ‖(p.1 : Euc 2)‖
    have hs0 : 0 ≤ s := le_trans hρ'0.le (thinNormalScale_bounds hρ'1 _).1
    have hs1 : s ≤ 1 := (thinNormalScale_bounds hρ'1 _).2
    let p_s : StandardHandle := (p.1, ⟨s • p.2.1, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hs0]
      nlinarith only [hs0, hs1, mem_closedBall_zero_iff.mp p.2.2]⟩)
    exact hOuter_disj p_s hge (mem_ball_zero_iff.mp hpOpen) hmem
  · push Not at hge
    have hle_r0 : ‖(p.1 : Euc 2)‖ ≤ r₀ := hge.le.trans hr_le
    rw [← (C.thinNormal hρ'0 hρ'1 hr0 hr1).disc.extMap_eq p] at hmem
    have heq := SwarmV5.r2p_thinNormal_extMap_eq_of_le C hρ'0 hρ'1 hr0 hr1 (v := p.2.1) hle_r0
    change C.disc.extMap (thinNormalMap4D ρ' r₀ (handleToEuc4 p)) ∈ G '' modelPuncturedTorus4D at hmem
    have heq' : C.disc.extMap (thinNormalMap4D ρ' r₀ (handleToEuc4 p)) =
        C.disc.extMap (euc2ProdToEuc4 (p.1.1, ρ' • p.2.1)) := heq
    rw [heq'] at hmem
    refine hδin_sub (Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (p.1.1, 0), ⟨p.1, hge.le, rfl⟩, ?_⟩) hmem
    rw [dist_eq_norm]
    have hsub : euc2ProdToEuc4 (p.1.1, ρ' • p.2.1) - euc2ProdToEuc4 (p.1.1, 0) = euc2ProdToEuc4 (0, ρ' • p.2.1) := by
      ext i; fin_cases i <;> simp [euc2ProdToEuc4]
    rw [hsub]
    have hsq : ‖euc2ProdToEuc4 ((0 : Euc 2), ρ' • p.2.1)‖ ^ 2 = ‖ρ' • p.2.1‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
      simp [euc2ProdToEuc4, Real.norm_eq_abs]
    have hnm : ‖euc2ProdToEuc4 ((0 : Euc 2), ρ' • p.2.1)‖ = ‖ρ' • p.2.1‖ := by
      nlinarith only [hsq, norm_nonneg (euc2ProdToEuc4 ((0 : Euc 2), ρ' • p.2.1)), norm_nonneg (ρ' • p.2.1)]
    have hρp : ‖ρ' • p.2.1‖ ≤ ρ' := by
      rw [norm_smul, Real.norm_of_nonneg hρ'0.le]
      exact mul_le_of_le_one_right hρ'0.le (mem_closedBall_zero_iff.mp p.2.2)
    have hρlt : ρ' < δ_in := lt_of_le_of_lt (hρ_le.trans (min_le_right _ _)) (half_lt_self hδin0)
    linarith only [hnm, hρp, hρlt]

/-- Every full outer collar lies inside `outerCollarClosedHalf ∪ swarmRetainedBase` (hence inside
both `s2bZopen Qv S1` and `s2bShellObs` for every Stage-1 torus!). -/
lemma s2b_outerCollar_subset_closedHalf_union_retBase
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) (l : Qv.Q.S.κ) :
    Set.range (Qv.Q.S.outerCollar l).collarMap ⊆
      ((Qv.Q.S.outerCollar l).collarMap '' outerCollarClosedHalf) ∪ S1.B.swarmRetainedBase S1.ρ l := by
  rintro _ ⟨p, rfl⟩
  by_cases hp : (1 / 2 : ℝ) ≤ ‖(p.1.1 : Euc 2)‖
  · exact Or.inl ⟨p, hp, rfl⟩
  · push Not at hp
    right
    rw [(S1.B.base l).closed_inward_match (S1.ρ l) (S1.B.a_room l).2 p hp.le]
    let u2 : ClosedD2 := ⟨(2 : ℝ) • p.1.1.1, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      linarith⟩
    refine ⟨handleToEuc4 (u2, p.1.2), ⟨(u2, p.1.2), fun j => ?_, rfl⟩, rfl⟩
    have hp_ge : (1 / 4 : ℝ) ≤ ‖(p.1.1 : Euc 2)‖ := p.2
    have hu2_ge : (1 / 2 : ℝ) ≤ ‖(u2 : Euc 2)‖ := by
      change (1 / 2 : ℝ) ≤ ‖(2 : ℝ) • p.1.1.1‖
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; linarith
    have hhalf := (S1.C l).size_half (S1.δ l) j
    have htri : ‖(u2 : Euc 2)‖ - ‖(S1.C l).u j‖ ≤ ‖(u2 : Euc 2) - (S1.C l).u j‖ := norm_sub_norm_le _ _
    change (S1.δ l).1 j ≤ ‖(u2 : Euc 2) - (S1.C l).u j‖; linarith

lemma s2b_parBdry_pw
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {hG_eq : ∀ k, (S1.T k).stage.toThickened.genus = (S1.C k).g} :
    Pairwise (Disjoint on fun x : SwarmV5.SwarmOblig2BParBranchIdx S1 hG_eq => Set.range (s2bParBdry x).map) := by
  rintro ⟨k₁, ⟨i₁, h₁⟩⟩ ⟨k₂, ⟨i₂, h₂⟩⟩ hne
  dsimp only [Function.onFun]
  by_cases hk : k₁ = k₂
  · subst hk
    have hi_ne : i₁ ≠ i₂ := fun h => hne (by subst h; rfl)
    rcases i₁ with a | a <;> rcases i₂ with b | b <;>
      exact (S1.T k₁).stage.toThickened.basis_pairwiseDisjoint hi_ne
  · refine (S1.stage1_pw hk).mono ?_ ?_
    · rcases i₁ with a | a
      · exact (S1.T k₁).stage.toThickened.basisA_subset a
      · exact (S1.T k₁).stage.toThickened.basisB_subset a
    · rcases i₂ with b | b
      · exact (S1.T k₂).stage.toThickened.basisA_subset b
      · exact (S1.T k₂).stage.toThickened.basisB_subset b

end OpenCapAndCollarHelpers

/-! ## Section 2: Global Stage-2 Body Data Package (`S2BGlobalBodyData`) -/

section GlobalBodyData

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Per-branch Stage-2 pushed-cap body data (punctured or embedded), keeping direct links
`puncIdx : Fin g → S2BPuncIdx Sel` into `Plan` and `GN` for `S2B_05A`, `S2B_05B`, `S2B_05C`! -/
structure S2BBranchBodyData
    {η η_cap η_pre2 η_sep η_tor η_arm : ControlRadius} (η_body : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G}
    {V : S2BParTorusVoronoiData η_tor Qv hLift S1}
    {ρ_B : Qv.Q.S.κ → ℝ}
    {Plan : S2BGlobalShellPlan η_tor Qv hLift S1 sep G Sel V ρ_B}
    (GN : S2BGluedNeckAndOuterData η_arm Plan)
    (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) where
  C' : SmoothCap4D (s2bParBdry x)
  hSub_G : Set.range C'.disc.framing ⊆ Set.range (G.C x).disc.framing
  g : ℕ
  puncEquiv : Fin g ≃ Sel.P x
  ρ_x : ℝ
  hρx0 : 0 < ρ_x
  hρx_le : ∀ j : Fin g, ρ_x ≤ GN.ρ_cap ⟨x, puncEquiv j⟩
  hu_in : ∀ j : Fin g, ‖((puncEquiv j).1 : Euc 2)‖ + (GN.glued ⟨x, puncEquiv j⟩).r < 1
  hu_disj : Pairwise fun j₁ j₂ : Fin g =>
    (GN.glued ⟨x, puncEquiv j₁⟩).r + (GN.glued ⟨x, puncEquiv j₂⟩).r <
      ‖((puncEquiv j₁).1 : Euc 2) - ((puncEquiv j₂).1 : Euc 2)‖
  hC_inj : Set.InjOn C'.disc.extMap
    (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin g,
      (GN.glued ⟨x, puncEquiv j⟩).r ≤ ‖(p.1 : Euc 2) - ((puncEquiv j).1 : Euc 2)‖})
  hseam_glue : ∀ (j : Fin g) (p : attachingRegion),
    C'.disc.extMap (handleToEuc4 (⟨((puncEquiv j).1 : Euc 2) + (GN.glued ⟨x, puncEquiv j⟩).r • (p.1.1 : Euc 2), by
      rw [mem_closedBall_zero_iff]
      calc ‖((puncEquiv j).1 : Euc 2) + (GN.glued ⟨x, puncEquiv j⟩).r • (p.1.1 : Euc 2)‖
          ≤ ‖((puncEquiv j).1 : Euc 2)‖ + ‖(GN.glued ⟨x, puncEquiv j⟩).r • (p.1.1 : Euc 2)‖ := norm_add_le _ _
        _ = ‖((puncEquiv j).1 : Euc 2)‖ + (GN.glued ⟨x, puncEquiv j⟩).r := by
            rw [norm_smul, Real.norm_of_nonneg (GN.glued ⟨x, puncEquiv j⟩).hr_pos.le,
              mem_sphere_zero_iff_norm.mp p.2, mul_one]
        _ ≤ 1 := (hu_in j).le⟩, p.1.2)) =
    (GN.glued ⟨x, puncEquiv j⟩).torusMap ρ_x (torusThickMap
      ((GN.glued ⟨x, puncEquiv j⟩).seamParam ⟨p.1.1.1, p.2⟩).1.1.1
      ((GN.glued ⟨x, puncEquiv j⟩).seamParam ⟨p.1.1.1, p.2⟩).1.2.1 p.1.2.1)
  hbase_inter_torus : ∀ j : Fin g,
    (C'.disc.extMap '' (handleToEuc4 '' {p : StandardHandle | ∀ l : Fin g,
        (GN.glued ⟨x, puncEquiv l⟩).r ≤ ‖(p.1 : Euc 2) - ((puncEquiv l).1 : Euc 2)‖})) ∩
      ((GN.glued ⟨x, puncEquiv j⟩).torusMap ρ_x '' modelPuncturedTorus4D) =
    C'.disc.extMap '' (handleToEuc4 '' {p : StandardHandle |
      ‖(p.1 : Euc 2) - ((puncEquiv j).1 : Euc 2)‖ = (GN.glued ⟨x, puncEquiv j⟩).r})
  hseam_open : ∀ (j : Fin g) (p : StandardHandle),
    ‖(p.1 : Euc 2) - ((puncEquiv j).1 : Euc 2)‖ = (GN.glued ⟨x, puncEquiv j⟩).r → (p.2 : Euc 2) ∈ OpenD2 →
    ∃ W : Set M, IsOpen W ∧ C'.disc.extMap (handleToEuc4 p) ∈ W ∧
      W ⊆ C'.disc.extMap '' (handleToEuc4 '' (handleInterior ∩
            {q : StandardHandle | ∀ l : Fin g,
              (GN.glued ⟨x, puncEquiv l⟩).r < ‖(q.1 : Euc 2) - ((puncEquiv l).1 : Euc 2)‖})) ∪
          ((GN.glued ⟨x, puncEquiv j⟩).torusMap ρ_x '' modelPuncturedTorus4DInt) ∪
          C'.disc.extMap '' (handleToEuc4 '' ({q : StandardHandle |
              ‖(q.1 : Euc 2) - ((puncEquiv j).1 : Euc 2)‖ = (GN.glued ⟨x, puncEquiv j⟩).r} ∩
            {q : StandardHandle | (q.2 : Euc 2) ∈ OpenD2}))
  bA : Fin g → FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')
  bB : Fin g → FramedDiskBoundary M (stage3WhitneyObstacle P Qv.Q.S.F')
  hbA_eq : ∀ j (p : attachingRegion),
    (bA j).map p = (GN.glued ⟨x, puncEquiv j⟩).torusMap ρ_x (torusBasisAMap p)
  hbB_eq : ∀ j (p : attachingRegion),
    (bB j).map p = (GN.glued ⟨x, puncEquiv j⟩).torusMap ρ_x (torusBasisBMap p)
  -- Body carrier, compactness, diameter, and obstacle clearances
  bodyEnv : Set M
  hBody_eq : bodyEnv =
    C'.disc.framing '' {p : StandardHandle | ∀ j : Fin g,
      (GN.glued ⟨x, puncEquiv j⟩).r ≤ ‖(p.1 : Euc 2) - ((puncEquiv j).1 : Euc 2)‖} ∪
    ⋃ j : Fin g, (GN.glued ⟨x, puncEquiv j⟩).torusMap ρ_x '' modelPuncturedTorus4D
  hBody_cpt : IsCompact bodyEnv
  hBody_small : HasControlDiameter r η_body bodyEnv
  hC_open_lower : Disjoint
    (C'.disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2 ∧ ∀ j : Fin g,
      (GN.glued ⟨x, puncEquiv j⟩).r ≤ ‖(p.1 : Euc 2) - ((puncEquiv j).1 : Euc 2)‖})
    (S1.T x.1).stage.toThickened.thickening
  htor_lower : ∀ j : Fin g,
    Disjoint ((GN.glued ⟨x, puncEquiv j⟩).torusMap ρ_x '' modelPuncturedTorus4D)
      (S1.T x.1).stage.toThickened.thickening
  htor_K : ∀ j : Fin g,
    Disjoint ((GN.glued ⟨x, puncEquiv j⟩).torusMap ρ_x '' modelPuncturedTorus4D)
      (stage3WhitneyObstacle P Qv.Q.S.F')
  htor_pw : Pairwise fun j₁ j₂ : Fin g =>
    Disjoint ((GN.glued ⟨x, puncEquiv j₁⟩).torusMap ρ_x '' modelPuncturedTorus4D)
      ((GN.glued ⟨x, puncEquiv j₂⟩).torusMap ρ_x '' modelPuncturedTorus4D)
  hBody_clear_foreign_stage1 : ∀ l : Qv.Q.S.κ, l ≠ x.1 →
    Disjoint bodyEnv (S1.T l).stage.toThickened.thickening
  hBody_clear_ownCollar : Disjoint bodyEnv ((Qv.Q.S.outerCollar x.1).collarMap '' outerCollarClosedHalf)
  hBody_clear_foreignCollar : ∀ l : Qv.Q.S.κ, l ≠ x.1 →
    Disjoint bodyEnv (Set.range (Qv.Q.S.outerCollar l).collarMap)
  hBody_clear_localFill : Disjoint bodyEnv (s2bLocalFillGropeUnion S1)
  hBody_clear_MA1_exact : ∀ m : Qv.Q.S.κ,
    Disjoint bodyEnv (Set.range (sep.M_A1 m).disc.core ∪ SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))
  hBody_clear_crescent : Disjoint bodyEnv (extra05E_crescentUnion Qv)
  hBody_clear_thinB : Disjoint bodyEnv (s2bThinCapBdyB Qv ρ_B)
  hBody_clear_whitObs : Disjoint bodyEnv (stage3WhitneyObstacle P Qv.Q.S.F')

/-- Global Stage-2 body family across all `.parallelTorus` Stage-1 branches `x`. -/
structure S2BGlobalBodyData
    {η η_cap η_pre2 η_sep η_tor η_arm : ControlRadius} (η_body : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G}
    {V : S2BParTorusVoronoiData η_tor Qv hLift S1}
    {ρ_B : Qv.Q.S.κ → ℝ}
    {Plan : S2BGlobalShellPlan η_tor Qv hLift S1 sep G Sel V ρ_B}
    (GN : S2BGluedNeckAndOuterData η_arm Plan) where
  branch : ∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq, S2BBranchBodyData η_body GN x
  hBody_pw : Pairwise (Disjoint on fun x => (branch x).bodyEnv)
  hBody_lf : LocallyFinite fun x => (branch x).bodyEnv
  hBody_union_cl : IsClosed (⋃ x, (branch x).bodyEnv)

omit [SecondCountableTopology M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
private lemma s2b_framedDiskBoundary_of_glued
    {K_obs : Set M} {U : Set Euc4} {T : Euc4 → M}
    (_hU_open : IsOpen U) (hMod_U : modelPuncturedTorus4D ⊆ U)
    (hT_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ T U)
    (_hT_bij : ∀ z ∈ U, Function.Bijective (fderiv ℝ (chartAt Euc4 (T z) ∘ T) z))
    (hT_inj : Set.InjOn T modelPuncturedTorus4D)
    (hT_K : Disjoint (T '' modelPuncturedTorus4D) K_obs) :
    ∃ (bA bB : FramedDiskBoundary M K_obs),
      (∀ p : attachingRegion, bA.map p = T (torusBasisAMap p)) ∧
      (∀ p : attachingRegion, bB.map p = T (torusBasisBMap p)) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace StandardHandle := inferInstance
  have : CompactSpace attachingRegion :=
    isCompact_iff_compactSpace.mp
      (isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)).isCompact
  let f_att : attachingRegion → (Euc 2 × Euc 2) × ℝ := fun p => ((p.1.1.1, p.1.2.1), 0)
  have hf_att : Continuous f_att :=
    ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))).prodMk continuous_const
  have hA_cont : Continuous (fun p : attachingRegion => T (torusBasisAMap p)) := by
    have hcd : Continuous (fun p : attachingRegion => torusBasisAMap p) := by
      have hEq : (fun p : attachingRegion => torusBasisAMap p) =
          (fun q : (Euc 2 × Euc 2) × ℝ => s2bCollarOutPt false q.1.1 q.1.2 q.2) ∘ f_att :=
        funext fun p => (s2bCollarOutPt_zero false p).symm
      rw [hEq]
      exact (s2b_contDiff_collarOutPt false).continuous.comp hf_att
    exact (hT_cd.continuousOn.mono hMod_U).comp_continuous hcd (fun p => s2bCollarOutPt_mem_model false p)
  have hB_cont : Continuous (fun p : attachingRegion => T (torusBasisBMap p)) := by
    have hcd : Continuous (fun p : attachingRegion => torusBasisBMap p) := by
      have hEq : (fun p : attachingRegion => torusBasisBMap p) =
          (fun q : (Euc 2 × Euc 2) × ℝ => s2bCollarOutPt true q.1.1 q.1.2 q.2) ∘ f_att :=
        funext fun p => (s2bCollarOutPt_zero true p).symm
      rw [hEq]
      exact (s2b_contDiff_collarOutPt true).continuous.comp hf_att
    exact (hT_cd.continuousOn.mono hMod_U).comp_continuous hcd (fun p => s2bCollarOutPt_mem_model true p)
  have hsin_inj : ∀ {a b : ℝ}, |a| ≤ 1 → |b| ≤ 1 → Real.sin ((1 / 8 : ℝ) * a) = Real.sin ((1 / 8 : ℝ) * b) → a = b := by
    intro a b ha hb hEq
    have hpi : (1 / 8 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
    have ha' : (1 / 8 : ℝ) * a ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [(abs_le.mp ha).1, hpi], by linarith [(abs_le.mp ha).2, hpi]⟩
    have hb' : (1 / 8 : ℝ) * b ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [(abs_le.mp hb).1, hpi], by linarith [(abs_le.mp hb).2, hpi]⟩
    have hmul : (1 / 8 : ℝ) * a = (1 / 8 : ℝ) * b := Real.strictMonoOn_sin.injOn ha' hb' hEq
    linarith
  have hA_inj : Function.Injective (fun p : attachingRegion => T (torusBasisAMap p)) := fun p q h => by
    have hm := hT_inj (s2bCollarOutPt_mem_model false p) (s2bCollarOutPt_mem_model false q) h
    simp only [Bool.false_eq_true, ↓reduceIte] at hm
    have hp1 : ‖(p.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    have hq1 : ‖(q.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    have hpv := torusThickInv_leftInverse
      (θ := p.1.1.1)
      (φ := rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0)
      (v := rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusBaseE0)
      hp1 (by rw [norm_rotAngle2D, norm_torusAntiE0])
      (by rw [norm_rotAngle2D, norm_torusBaseE0])
    have hqv := torusThickInv_leftInverse
      (θ := q.1.1.1)
      (φ := rotAngle2D ((1 / 8 : ℝ) * (q.1.2 : Euc 2) 0) torusAntiE0)
      (v := rotAngle2D ((1 / 8 : ℝ) * (q.1.2 : Euc 2) 1) torusBaseE0)
      hq1 (by rw [norm_rotAngle2D, norm_torusAntiE0])
      (by rw [norm_rotAngle2D, norm_torusBaseE0])
    have hθ : (p.1.1 : Euc 2) = (q.1.1 : Euc 2) := by
      have := congrArg torusThickInvTheta hm; dsimp only [torusBasisAMap] at this; rw [hpv.1, hqv.1] at this; exact this
    have hφ : rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0 =
        rotAngle2D ((1 / 8 : ℝ) * (q.1.2 : Euc 2) 0) torusAntiE0 := by
      have := congrArg torusThickInvPhi hm; dsimp only [torusBasisAMap] at this; rw [hpv.2.1, hqv.2.1] at this; exact this
    have hv : rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusBaseE0 =
        rotAngle2D ((1 / 8 : ℝ) * (q.1.2 : Euc 2) 1) torusBaseE0 := by
      have := congrArg torusThickInvV hm; dsimp only [torusBasisAMap] at this; rw [hpv.2.2, hqv.2.2] at this; exact this
    have hp20 : |(p.1.2 : Euc 2) 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.2.1 0).trans (mem_closedBall_zero_iff.mp p.1.2.2)
    have hq20 : |(q.1.2 : Euc 2) 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 0).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hp21 : |(p.1.2 : Euc 2) 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.2.1 1).trans (mem_closedBall_zero_iff.mp p.1.2.2)
    have hq21 : |(q.1.2 : Euc 2) 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 1).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have h0 : (p.1.2 : Euc 2) 0 = (q.1.2 : Euc 2) 0 := hsin_inj hp20 hq20 (by
      have := congrArg (fun x : Euc 2 => x 1) hφ; simpa [rotAngle2D, torusAntiE0, one_div] using this)
    have h1 : (p.1.2 : Euc 2) 1 = (q.1.2 : Euc 2) 1 := hsin_inj hp21 hq21 (by
      have := congrArg (fun x : Euc 2 => x 1) hv; simpa [rotAngle2D, torusBaseE0, one_div] using this)
    exact Subtype.ext (Prod.ext (Subtype.ext hθ) (Subtype.ext (by ext i; fin_cases i; exact h0; exact h1)))
  have hB_inj : Function.Injective (fun p : attachingRegion => T (torusBasisBMap p)) := fun p q h => by
    have hm := hT_inj (s2bCollarOutPt_mem_model true p) (s2bCollarOutPt_mem_model true q) h
    simp only [↓reduceIte] at hm
    have hp1 : ‖(p.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
    have hq1 : ‖(q.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
    have hpv := torusThickInv_leftInverse
      (θ := rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0)
      (φ := p.1.1.1)
      (v := rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusAntiE0)
      (by rw [norm_rotAngle2D, norm_torusAntiE0]) hp1
      (by rw [norm_rotAngle2D, norm_torusAntiE0])
    have hqv := torusThickInv_leftInverse
      (θ := rotAngle2D ((1 / 8 : ℝ) * (q.1.2 : Euc 2) 0) torusAntiE0)
      (φ := q.1.1.1)
      (v := rotAngle2D ((1 / 8 : ℝ) * (q.1.2 : Euc 2) 1) torusAntiE0)
      (by rw [norm_rotAngle2D, norm_torusAntiE0]) hq1
      (by rw [norm_rotAngle2D, norm_torusAntiE0])
    have hφ : (p.1.1 : Euc 2) = (q.1.1 : Euc 2) := by
      have := congrArg torusThickInvPhi hm; dsimp only [torusBasisBMap] at this; rw [hpv.2.1, hqv.2.1] at this; exact this
    have hθ : rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 0) torusAntiE0 =
        rotAngle2D ((1 / 8 : ℝ) * (q.1.2 : Euc 2) 0) torusAntiE0 := by
      have := congrArg torusThickInvTheta hm; dsimp only [torusBasisBMap] at this; rw [hpv.1, hqv.1] at this; exact this
    have hv : rotAngle2D ((1 / 8 : ℝ) * (p.1.2 : Euc 2) 1) torusAntiE0 =
        rotAngle2D ((1 / 8 : ℝ) * (q.1.2 : Euc 2) 1) torusAntiE0 := by
      have := congrArg torusThickInvV hm; dsimp only [torusBasisBMap] at this; rw [hpv.2.2, hqv.2.2] at this; exact this
    have hp20 : |(p.1.2 : Euc 2) 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.2.1 0).trans (mem_closedBall_zero_iff.mp p.1.2.2)
    have hq20 : |(q.1.2 : Euc 2) 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 0).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have hp21 : |(p.1.2 : Euc 2) 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le p.1.2.1 1).trans (mem_closedBall_zero_iff.mp p.1.2.2)
    have hq21 : |(q.1.2 : Euc 2) 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 1).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    have h0 : (p.1.2 : Euc 2) 0 = (q.1.2 : Euc 2) 0 := hsin_inj hp20 hq20 (by
      have := congrArg (fun x : Euc 2 => x 1) hθ; simpa [rotAngle2D, torusAntiE0, one_div] using this)
    have h1 : (p.1.2 : Euc 2) 1 = (q.1.2 : Euc 2) 1 := hsin_inj hp21 hq21 (by
      have := congrArg (fun x : Euc 2 => x 1) hv; simpa [rotAngle2D, torusAntiE0, one_div] using this)
    exact Subtype.ext (Prod.ext (Subtype.ext hφ) (Subtype.ext (by ext i; fin_cases i; exact h0; exact h1)))
  refine ⟨⟨fun p => T (torusBasisAMap p), (hA_cont.isClosedEmbedding hA_inj).isEmbedding,
      hT_K.mono_left (by rintro _ ⟨p, rfl⟩; exact ⟨_, s2bCollarOutPt_mem_model false p, rfl⟩)⟩,
    ⟨fun p => T (torusBasisBMap p), (hB_cont.isClosedEmbedding hB_inj).isEmbedding,
      hT_K.mono_left (by rintro _ ⟨p, rfl⟩; exact ⟨_, s2bCollarOutPt_mem_model true p, rfl⟩)⟩,
    fun _ => rfl, fun _ => rfl⟩

set_option maxHeartbeats 1600000 in
/-- **Unconditional Existence of `S2BGlobalBodyData` (`s2b_exists_globalBodyData`)**:
Builds the full Stage-2 body family across all `.parallelTorus` Stage-1 branches with global
pairwise disjointness, local finiteness, exact `extra05E_r1BodyRadius η_fill` diameter, and all
obstacle clearances including Obstruction-16-free `s2bThinCapBdyB Qv ρ_B`. -/
theorem s2b_exists_globalBodyData
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise (Disjoint on fun m : Qv.Q.S.κ => (Qv.Q.cornerChart m).chart.imgBall))
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hCr_sub : extra05E_crescentUnion Qv ⊆ Z_extra)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClear : P1AStage4Stage1Clear ε Z_extra S1)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (Sel : Extra05EPunctureSelection G)
    (V : S2BParTorusVoronoiData (stage4TwoRoundEta_v4 η_fill) Qv hLift S1)
    {ρ_B : Qv.Q.S.κ → ℝ} (hρB_cl : IsClosed (s2bThinCapBdyB Qv ρ_B))
    (hρB_disj : ∀ k j, S1.isParTorus k j →
      Disjoint ((S1.t k).torusMap j '' modelPuncturedTorus4D) (s2bThinCapBdyB Qv ρ_B))
    (Plan : S2BGlobalShellPlan (stage4TwoRoundEta_v4 η_fill) Qv hLift S1 sep G Sel V ρ_B)
    (GN : S2BGluedNeckAndOuterData (extra05_r1WhitRadius η_fill) Plan) :
    Nonempty (S2BGlobalBodyData (extra05E_r1BodyRadius η_fill) GN) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace StandardHandle := inferInstance
  have : CompactSpace attachingRegion :=
    isCompact_iff_compactSpace.mp
      (isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)).isCompact
  have : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp
    (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact
  let Idx := SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq
  -- Helper: `Set.range (s2bParBdry x).map` lies inside `(S1.t x.1).torusMap t_x.2.1 '' modelPuncturedTorus4D`.
  have hBdy_tor (x : Idx) :
      Set.range (s2bParBdry x).map ⊆
        (S1.t x.1).torusMap (s2bParBranchTorusIdx x).2.1 '' modelPuncturedTorus4D := by
    rintro _ ⟨q, rfl⟩
    rcases x with ⟨kx, ⟨jx | jx, hx⟩⟩
    · exact ⟨torusBasisAMap q, s2bCollarOutPt_mem_model false q, rfl⟩
    · exact ⟨torusBasisBMap q, s2bCollarOutPt_mem_model true q, rfl⟩
  have hBdy_T (x : Idx) : Set.range (s2bParBdry x).map ⊆ (S1.T x.1).stage.toThickened.thickening := fun y hy =>
    S1.stage1_thickening_eq x.1 ▸ Or.inr (mem_iUnion.mpr ⟨(s2bParBranchTorusIdx x).2.1, hBdy_tor x hy⟩)
  -- Helper: `Set.range (s2bParBdry x).map` is disjoint from `S1.B.swarmRetainedBase S1.ρ x.1` and other tori on `x.1`.
  have hBdy_disj_ret (x : Idx) : Disjoint (Set.range (s2bParBdry x).map) (S1.B.swarmRetainedBase S1.ρ x.1) := by
    rcases x with ⟨kx, ⟨jx | jx, hx⟩⟩
    · refine (s2b_stage1ParTorus_away_clear_retBase S1 kx (jx.cast (sep.hG_eq kx)) true).mono_left ?_
      rintro _ ⟨q, rfl⟩
      refine ⟨torusBasisAMap q, ⟨s2bCollarOutPt_mem_model false q, (1 / 8 : ℝ) * (q.1.2 : Euc 2) 0, ?_, ?_⟩, rfl⟩
      · have h1 : |(q.1.2 : Euc 2) 0| ≤ 1 :=
          (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 0).trans (mem_closedBall_zero_iff.mp q.1.2.2)
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]; linarith only [h1]
      · simp only [↓reduceIte, torusBasisAMap]
        set v := rotAngle2D ((1 / 8 : ℝ) * (q.1.2 : Euc 2) 1) torusBaseE0
        have hv : ‖v‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
        exact (torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp q.2)
          (by rw [norm_rotAngle2D, norm_torusAntiE0]) hv.le).2.1
    · refine (s2b_stage1ParTorus_away_clear_retBase S1 kx (jx.cast (sep.hG_eq kx)) false).mono_left ?_
      rintro _ ⟨q, rfl⟩
      refine ⟨torusBasisBMap q, ⟨s2bCollarOutPt_mem_model true q, (1 / 8 : ℝ) * (q.1.2 : Euc 2) 0, ?_, ?_⟩, rfl⟩
      · have h1 : |(q.1.2 : Euc 2) 0| ≤ 1 :=
          (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 0).trans (mem_closedBall_zero_iff.mp q.1.2.2)
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]; linarith only [h1]
      · simp only [Bool.false_eq_true, ↓reduceIte, torusBasisBMap]
        set v := rotAngle2D ((1 / 8 : ℝ) * (q.1.2 : Euc 2) 1) torusAntiE0
        have hv : ‖v‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
        exact (torusThickInv_leftInverse (by rw [norm_rotAngle2D, norm_torusAntiE0])
          (mem_sphere_zero_iff_norm.mp q.2) hv.le).1
  -- Step 1: Kept cores `K_base x` and Voronoi open neighborhoods `U_base x ⊇ KeepCoreBdy x`.
  let K_base (x : Idx) : Set ClosedD2 :=
    {u : ClosedD2 | ∀ p : Sel.P x, (GN.glued ⟨x, p⟩).r ≤ ‖(u : Euc 2) - (p.1 : Euc 2)‖}
  have hKbase_cl (x : Idx) : IsClosed (K_base x) := by
    have hEq : K_base x = ⋂ p : Sel.P x, {u : ClosedD2 | (GN.glued ⟨x, p⟩).r ≤ ‖(u : Euc 2) - (p.1 : Euc 2)‖} := by
      ext u; simp [K_base]
    rw [hEq]
    exact isClosed_iInter fun p =>
      isClosed_le continuous_const (continuous_subtype_val.sub continuous_const).norm
  have hKbase_notP (x : Idx) {u : ClosedD2} (hu : u ∈ K_base x) : u ∉ Sel.P x := fun hmem => by
    have hle := hu ⟨u, hmem⟩; rw [sub_self, norm_zero] at hle; linarith only [hle, (GN.glued ⟨x, ⟨u, hmem⟩⟩).hr_pos]
  let KeepCoreBdy (x : Idx) : Set M := (G.C x).disc.core '' K_base x ∪ Set.range (s2bParBdry x).map
  have hKeep_cpt (x : Idx) : IsCompact (KeepCoreBdy x) :=
    ((hKbase_cl x).isCompact.image (G.C x).disc.core.continuous).union
      (isCompact_range (s2bParBdry x).isEmbedding.continuous)
  have hKeep_ne (x : Idx) : (KeepCoreBdy x).Nonempty := ⟨(s2bParBdry x).map extra05E_baseAttPt, Or.inr ⟨_, rfl⟩⟩
  have hKeep_lf : LocallyFinite KeepCoreBdy :=
    G.lf.subset fun x => union_subset ((Set.image_subset_range _ _).trans (G.C x).disc.range_core_subset)
      (by rintro _ ⟨q, rfl⟩; exact ⟨q.1, (G.C x).disc.agrees_boundary q⟩)
  have hKeep_pw : Pairwise (Disjoint on KeepCoreBdy) := fun x₁ x₂ hne => by
    dsimp only [Function.onFun]
    have hB_pw := s2b_parBdry_pw S1 (hG_eq := sep.hG_eq) hne
    rw [Set.disjoint_left]
    rintro pt (⟨u₁, hu₁, rfl⟩ | hB₁) (⟨u₂, hu₂, hEq⟩ | hB₂)
    · exact Sel.pair_disj_off_P x₁ x₂ hne u₁ u₂ (hKbase_notP x₁ hu₁) (hKbase_notP x₂ hu₂) hEq.symm
    · by_cases h1 : (u₁ : Euc 2) ∈ OpenD2
      · exact G.open_disj x₁ u₁ h1 (Or.inl (Or.inl (mem_iUnion.mpr ⟨x₂.1, hBdy_T x₂ hB₂⟩)))
      · have hn1 : ‖(u₁ : Euc 2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u₁.2)
          (le_of_not_gt fun h => h1 (mem_ball_zero_iff.mpr h))
        let q : attachingRegion := ⟨(u₁, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hn1⟩
        exact Set.disjoint_left.mp hB_pw ⟨q, ((G.C x₁).disc.agrees_boundary q).symm⟩ hB₂
    · by_cases h2 : (u₂ : Euc 2) ∈ OpenD2
      · rw [← hEq] at hB₁
        exact G.open_disj x₂ u₂ h2 (Or.inl (Or.inl (mem_iUnion.mpr ⟨x₁.1, hBdy_T x₁ hB₁⟩)))
      · have hn2 : ‖(u₂ : Euc 2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u₂.2)
          (le_of_not_gt fun h => h2 (mem_ball_zero_iff.mpr h))
        let q : attachingRegion := ⟨(u₂, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hn2⟩
        exact Set.disjoint_left.mp hB_pw hB₁ ⟨q, ((G.C x₂).disc.agrees_boundary q).symm.trans hEq⟩
    · exact Set.disjoint_left.mp hB_pw hB₁ hB₂
  obtain ⟨U_base, hUbase_open, hUbase_sub, hUbase_pw⟩ :=
    exists_pairwise_disjoint_open_nhds_of_locallyFinite_closed_Boost KeepCoreBdy hKeep_lf
      (fun x => (hKeep_cpt x).isClosed) hKeep_ne hKeep_pw
  -- Step 2: Closed base obstacle `Z_base x` avoided by `KeepCoreBdy x` (so `s2b_exists_thinNormal_disj_closed` applies!).
  have hAllOuter_cl : IsClosed (⋃ p : S2BPuncIdx Sel, GN.outerShell p) :=
    GN.hOuter_lf.isClosed_iUnion fun p => (GN.hOuter_cpt p).isClosed
  let Z_base (x : Idx) : Set M :=
    (U_base x)ᶜ ∪
    (⋃ p : S2BPuncIdx Sel, GN.outerShell p) ∪
    (⋃ p : {p : S2BPuncIdx Sel // p.1 ≠ x}, (GN.glued p.1).K_neck) ∪
    (⋃ m : Qv.Q.S.κ, Set.range (sep.M_A1 m).disc.core ∪ SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) ∪
    s2bLocalFillGropeUnion S1 ∪
    extra05E_crescentUnion Qv ∪
    s2bThinCapBdyB Qv ρ_B ∪
    ((Qv.Q.S.outerCollar x.1).collarMap '' outerCollarClosedHalf ∪
      ⋃ l : {l : Qv.Q.S.κ // l ≠ x.1}, Set.range (Qv.Q.S.outerCollar l.1).collarMap) ∪
    (⋃ l : {l : Qv.Q.S.κ // l ≠ x.1}, (S1.T l.1).stage.toThickened.thickening) ∪
    S1.B.swarmRetainedBase S1.ρ x.1 ∪
    (⋃ j' : {j' : Fin (S1.C x.1).g // j' ≠ (s2bParBranchTorusIdx x).2.1},
      (S1.t x.1).torusMap j'.1 '' modelPuncturedTorus4D)
  have hZbase_cl (x : Idx) : IsClosed (Z_base x) := by
    have h1 : IsClosed (U_base x)ᶜ := (hUbase_open x).isClosed_compl
    have h3 : IsClosed (⋃ p : {p : S2BPuncIdx Sel // p.1 ≠ x}, (GN.glued p.1).K_neck) :=
      (GN.hKneck_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun p => (GN.glued p.1).hK_compact.isClosed
    have h8 : IsClosed ((Qv.Q.S.outerCollar x.1).collarMap '' outerCollarClosedHalf ∪
        ⋃ l : {l : Qv.Q.S.κ // l ≠ x.1}, Set.range (Qv.Q.S.outerCollar l.1).collarMap) :=
      (isCompact_outerCollarClosedHalf.image (Qv.Q.S.outerCollar x.1).isEmbedding.continuous).isClosed.union
        ((Qv.Q.S.outerCollar_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun l =>
          (isCompact_range (Qv.Q.S.outerCollar l.1).isEmbedding.continuous).isClosed)
    have h9 : IsClosed (⋃ l : {l : Qv.Q.S.κ // l ≠ x.1}, (S1.T l.1).stage.toThickened.thickening) :=
      ((s2b_stage1_thickening_lf S1).comp_injective Subtype.val_injective).isClosed_iUnion fun l =>
        (S1.T l.1).stage.toThickened.isCompact_thickening.isClosed
    have h11 : IsClosed (⋃ j' : {j' : Fin (S1.C x.1).g // j' ≠ (s2bParBranchTorusIdx x).2.1},
        (S1.t x.1).torusMap j'.1 '' modelPuncturedTorus4D) :=
      isClosed_iUnion_of_finite fun j' =>
        (s2b_isCompact_modelPuncturedTorus4D.image_of_continuousOn
          (((S1.t x.1).htor_cd j'.1).continuousOn.mono ((S1.t x.1).htor_dom j'.1))).isClosed
    exact (((((((((h1.union hAllOuter_cl).union h3).union (s2b_isClosed_iUnion_MA1_exactDualCore sep)).union
      (s2bLocalFillGropeUnion_isClosed S1)).union (extra05E_crescentUnion_isClosed Qv hLift hFull)).union
      hρB_cl).union h8).union h9).union (s2b_isCompact_swarmRetainedBase S1 x.1).isClosed).union h11
  have hKeep_disj_Zbase (x : Idx) : Disjoint (KeepCoreBdy x) (Z_base x) := by
    have hZbase_bdy : Disjoint (Set.range (s2bParBdry x).map) (Z_base x) := by
      rw [Set.disjoint_left]; rintro pt hB hz
      rcases hz with ((((((((((h1 | h2) | h3) | h4) | h5) | h6) | h7) | (h8a | h8b)) | h9) | h10) | h11)
      · exact h1 (hUbase_sub x (Or.inr hB))
      · rcases mem_iUnion.mp h2 with ⟨p, hp⟩; exact Set.disjoint_left.mp (GN.hOuter_disj_bdy p x) hp hB
      · rcases mem_iUnion.mp h3 with ⟨p, hp⟩
        exact Set.disjoint_left.mp (GN.hKneck_disj_zopen p.1) hp (Or.inl (Or.inl (mem_iUnion.mpr ⟨x.1, hBdy_T x hB⟩)))
      · rcases mem_iUnion.mp h4 with ⟨m, hm⟩
        exact Set.disjoint_left.mp (sep.hM1_clear_stage1Tor m x.1 (s2bParBranchTorusIdx x).2.1) (hBdy_tor x hB) hm
      · exact Set.disjoint_left.mp (s2b_stage1ParTorus_clear_localFillGrope S1 (s2bParBranchTorusIdx x).2.2) (hBdy_tor x hB) h5
      · exact Set.disjoint_left.mp (s2b_stage1ParTorus_clear_crescent Qv hLift hCorner_pw hCr_sub hClear (s2bParBranchTorusIdx x).2.2)
          (hBdy_tor x hB) h6
      · exact Set.disjoint_left.mp (hρB_disj x.1 (s2bParBranchTorusIdx x).2.1 (s2bParBranchTorusIdx x).2.2) (hBdy_tor x hB) h7
      · exact Set.disjoint_left.mp (S1.torus_own_collar x.1 (s2bParBranchTorusIdx x).2.1) (hBdy_tor x hB) h8a
      · rcases mem_iUnion.mp h8b with ⟨⟨l, hne⟩, hl⟩
        exact Set.disjoint_left.mp (S1.torus_foreign_collar x.1 l hne.symm (s2bParBranchTorusIdx x).2.1) (hBdy_tor x hB) hl
      · rcases mem_iUnion.mp h9 with ⟨⟨l, hne⟩, hl⟩
        exact Set.disjoint_left.mp (S1.stage1_pw hne.symm) (hBdy_T x hB) hl
      · exact Set.disjoint_left.mp (hBdy_disj_ret x) hB h10
      · rcases mem_iUnion.mp h11 with ⟨⟨j', hne⟩, hj'⟩
        exact Set.disjoint_left.mp ((S1.t x.1).htor_pw hne.symm) (hBdy_tor x hB) hj'
    rw [Set.disjoint_left]; rintro pt (⟨u, hu, rfl⟩ | hB) hz
    · rcases hz with ((((((((((h1 | h2) | h3) | h4) | h5) | h6) | h7) | (h8a | h8b)) | h9) | h10) | h11)
      · exact h1 (hUbase_sub x (Or.inl ⟨u, hu, rfl⟩))
      · rcases mem_iUnion.mp h2 with ⟨p, hp⟩; exact Set.disjoint_left.mp (GN.hOuter_disj_core p x) hp ⟨u, rfl⟩
      · rcases mem_iUnion.mp h3 with ⟨⟨p, hne⟩, hp⟩
        exact Set.disjoint_left.mp (GN.hKneck_disj_core_other p x hne.symm) hp ⟨u, rfl⟩
      · exact Set.disjoint_left.mp (G.core_disj x) ⟨u, rfl⟩ (Or.inr h4)
      · refine Set.disjoint_left.mp (G.core_disj x) ⟨u, rfl⟩ (Or.inl (Or.inl (Or.inr ?_)))
        rcases mem_iUnion.mp h5 with ⟨⟨k₂, j₂⟩, hy₂⟩
        refine mem_iUnion.mpr ⟨k₂, mem_iUnion.mpr ⟨j₂, ?_⟩⟩
        cases hk2 : S1.kind k₂ j₂ with
        | parallelTorus => simp [hk2] at hy₂
        | localFill _ fill _ _ _ _ _ _ =>
          simp only [hk2] at hy₂ ⊢
          obtain ⟨_, ⟨q, ⟨hq1, _⟩, rfl⟩, hqEq⟩ := (union_subset fill.hGA_sub fill.hGB_sub) hy₂
          exact ⟨handleToEuc4 q, ⟨q, hq1.le, rfl⟩, hqEq⟩
      · by_cases hopen : (u : Euc 2) ∈ OpenD2
        · exact G.open_disj x u hopen (Or.inr h6)
        · have hn1 : ‖(u : Euc 2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2)
            (le_of_not_gt fun h => hopen (mem_ball_zero_iff.mpr h))
          let q : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hn1⟩
          exact Set.disjoint_left.mp hZbase_bdy ⟨q, ((G.C x).disc.agrees_boundary q).symm⟩
            (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h6))))))
      · by_cases hopen : (u : Euc 2) ∈ OpenD2
        · refine G.open_disj x u hopen (Or.inl (Or.inr (Or.inl (Or.inr ?_))))
          rcases mem_iUnion.mp h7 with ⟨m, q, _, hqEq⟩
          exact mem_iUnion.mpr ⟨m, Or.inr ⟨q, hqEq⟩⟩
        · have hn1 : ‖(u : Euc 2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2)
            (le_of_not_gt fun h => hopen (mem_ball_zero_iff.mpr h))
          let q : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hn1⟩
          exact Set.disjoint_left.mp hZbase_bdy ⟨q, ((G.C x).disc.agrees_boundary q).symm⟩
            (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h7)))))
      · exact Set.disjoint_left.mp (G.core_disj x) ⟨u, rfl⟩ (Or.inl (Or.inr (Or.inl h8a)))
      · exact Set.disjoint_left.mp (G.core_disj x) ⟨u, rfl⟩ (Or.inl (Or.inr (Or.inr h8b)))
      · exact Set.disjoint_left.mp (G.core_disj x) ⟨u, rfl⟩ (Or.inl (Or.inl (Or.inl h9)))
      · by_cases hopen : (u : Euc 2) ∈ OpenD2
        · exact G.open_disj x u hopen (Or.inl (Or.inl (mem_iUnion.mpr ⟨x.1, S1.stage1_thickening_eq x.1 ▸ Or.inl h10⟩)))
        · have hn1 : ‖(u : Euc 2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2)
            (le_of_not_gt fun h => hopen (mem_ball_zero_iff.mpr h))
          let q : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hn1⟩
          exact Set.disjoint_left.mp hZbase_bdy ⟨q, ((G.C x).disc.agrees_boundary q).symm⟩ (Or.inl (Or.inr h10))
      · by_cases hopen : (u : Euc 2) ∈ OpenD2
        · rcases mem_iUnion.mp h11 with ⟨⟨j', _⟩, hj'⟩
          exact G.open_disj x u hopen (Or.inl (Or.inl (mem_iUnion.mpr ⟨x.1,
            S1.stage1_thickening_eq x.1 ▸ Or.inr (mem_iUnion.mpr ⟨j', hj'⟩)⟩)))
        · have hn1 : ‖(u : Euc 2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2)
            (le_of_not_gt fun h => hopen (mem_ball_zero_iff.mpr h))
          let q : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hn1⟩
          exact Set.disjoint_left.mp hZbase_bdy ⟨q, ((G.C x).disc.agrees_boundary q).symm⟩ (Or.inr h11)
    · exact Set.disjoint_left.mp hZbase_bdy hB hz
  -- Step 3: Build each branch `x : Idx` (splitting `g = 0` vs `1 ≤ g`), recording kept-base `Z_base x` avoidance!
  have hBranch_ex (x : Idx) :
      Nonempty { B : S2BBranchBodyData (extra05E_r1BodyRadius η_fill) GN x //
        Disjoint (B.C'.disc.framing '' {p : StandardHandle | ∀ j : Fin B.g,
          (GN.glued ⟨x, B.puncEquiv j⟩).r ≤ ‖(p.1 : Euc 2) - ((B.puncEquiv j).1 : Euc 2)‖}) (Z_base x) } := by
    let g : ℕ := (Sel.P x).card
    let eP : Fin g ≃ Sel.P x := (Sel.P x).equivFin.symm
    -- Thinning threshold 1: avoid `Z_base x` on `K_base x`
    obtain ⟨r_Zb, ρ_Zb, hrZb_lo, hrZb_lt1, hρZb0, hρZb1, hThin_Zb⟩ :=
      s2b_exists_thinNormal_disj_closed (G.C x) (hKbase_cl x) (hZbase_cl x)
        ((hKeep_disj_Zbase x).mono_left subset_union_left)
        ((hKeep_disj_Zbase x).mono_left subset_union_right)
    -- Thinning threshold 2: avoid own Stage-1 torus on `OpenD2` via `s2b_open_cap_disj_own_torus`
    set t_x := s2bParBranchTorusIdx x
    obtain ⟨r_ow, ρ_ow, _hrow_lo, hrow_lt1, hρow0, hρow1, hThin_ow⟩ :=
      s2b_open_cap_disj_own_torus ((S1.t x.1).htor_cd t_x.2.1) ((S1.t x.1).htor_dom t_x.2.1)
        (V.hMod_Vinj t_x) (V.hVinj_inj t_x) (Plan.tr x)
        (by rw [Set.disjoint_left]; rintro _ ⟨u, hu, rfl⟩ htor
            exact G.open_disj x u hu (Or.inl (Or.inl (mem_iUnion.mpr ⟨x.1,
              S1.stage1_thickening_eq x.1 ▸ Or.inr (mem_iUnion.mpr ⟨t_x.2.1, htor⟩)⟩))))
    -- Thinning threshold 3: avoid `⋃ j, outerShell (x, eP j)` on ALL of `ClosedD2` (for `s2b_pushed_punctured_cap_body_of_glued`!)
    obtain ⟨r_out, ρ_out, _hrout_lo, hrout_lt1, hρout0, hρout1, hThin_out⟩ :=
      s2b_exists_thinNormal_disj_closed (G.C x) isClosed_univ hAllOuter_cl
        (by rw [Set.disjoint_left]; rintro _ ⟨u, _, rfl⟩ hO
            rcases mem_iUnion.mp hO with ⟨p, hp⟩
            exact Set.disjoint_left.mp (GN.hOuter_disj_core p x) hp ⟨u, rfl⟩)
        (by rw [Set.disjoint_left]; rintro _ hB hO
            rcases mem_iUnion.mp hO with ⟨p, hp⟩
            exact Set.disjoint_left.mp (GN.hOuter_disj_bdy p x) hp hB)
    -- Thinning threshold 4: for each `j : Fin g`, avoid own `K_neck (x, eP j)` on `{r_H / 2 ≤ ‖u - u_j‖}`!
    have hKown_ex (j : Fin g) :
        ∃ (r_j ρ_j : ℝ), 1 / 2 ≤ r_j ∧ r_j < 1 ∧ 0 < ρ_j ∧ ρ_j ≤ 1 ∧
          ∀ {ρ' r₀ : ℝ} (hρ'0 : 0 < ρ') (hρ'1 : ρ' ≤ 1) (hr0 : 0 < r₀) (hr1 : r₀ < 1),
            r_j ≤ r₀ → ρ' ≤ ρ_j →
            Disjoint (((G.C x).thinNormal hρ'0 hρ'1 hr0 hr1).disc.framing ''
              {p : StandardHandle | Plan.r_H ⟨x, eP j⟩ / 2 ≤ ‖(p.1 : Euc 2) - ((eP j).1 : Euc 2)‖})
              (GN.glued ⟨x, eP j⟩).K_neck :=
      s2b_exists_thinNormal_disj_closed (G.C x)
        (isClosed_le continuous_const (continuous_subtype_val.sub continuous_const).norm)
        (GN.glued ⟨x, eP j⟩).hK_compact.isClosed
        (GN.hKneck_disj_core_own_far ⟨x, eP j⟩).symm
        ((GN.hKneck_disj_zopen ⟨x, eP j⟩).mono_right
          (fun _ h => Or.inl (Or.inl (mem_iUnion.mpr ⟨x.1, hBdy_T x h⟩)))).symm
    choose r_kj ρ_kj _hrkj_lo hrkj_lt1 hρkj0 _hρkj1 hThin_kj using hKown_ex
    -- Helper: shell torus clearances for any `p = ⟨x, eP j⟩` and `0 < ρ' ≤ GN.ρ_cap p`.
    have hTor_clear_all (j : Fin g) {ρ' : ℝ} (hρ'0 : 0 < ρ') (hρ'le : ρ' ≤ GN.ρ_cap ⟨x, eP j⟩) :
        let p : S2BPuncIdx Sel := ⟨x, eP j⟩
        let Tset : Set M := (GN.glued p).torusMap ρ' '' modelPuncturedTorus4D
        Disjoint Tset (S1.T x.1).stage.toThickened.thickening ∧
        Disjoint Tset (stage3WhitneyObstacle P Qv.Q.S.F') ∧
        (∀ l, l ≠ x.1 → Disjoint Tset (S1.T l).stage.toThickened.thickening) ∧
        Disjoint Tset ((Qv.Q.S.outerCollar x.1).collarMap '' outerCollarClosedHalf) ∧
        (∀ l, l ≠ x.1 → Disjoint Tset (Set.range (Qv.Q.S.outerCollar l).collarMap)) ∧
        Disjoint Tset (s2bLocalFillGropeUnion S1) ∧
        (∀ m, Disjoint Tset (Set.range (sep.M_A1 m).disc.core ∪ SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))) ∧
        Disjoint Tset (extra05E_crescentUnion Qv) ∧
        Disjoint Tset (s2bThinCapBdyB Qv ρ_B) := by
      intro p Tset
      have hsub := GN.hTorus_sub_neck_outer p hρ'0 hρ'le
      have hOsh : GN.outerShell p ⊆
          ((S1.t (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1).1).torusMap
            (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1).2.1 ∘
            s2bShellPinched (Sel.partner p.1 p.2).1.2.1.isRight (Plan.τ_star p) (Plan.φ_star p)
              (Plan.s_star p) (Plan.ε_s p) (Plan.ε_t0 p) (Plan.ε_t1 p) (GN.glued p).sgnV1) ''
            swarmFullThickTorus4D := by
        exact GN.hOuter_sub_shell p
      have hSh_T (l : Qv.Q.S.κ) : Disjoint (GN.outerShell p) (S1.T l).stage.toThickened.thickening := by
        set tp := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
        by_cases hlt : l = tp.1
        · subst hlt
          rw [S1.stage1_thickening_eq tp.1]
          refine Disjoint.union_right
            ((Plan.hShell_disj_obs p (GN.glued p).sgnV1).mono hOsh
              (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))
            (disjoint_iUnion_right.mpr fun j' => ?_)
          by_cases hj : j' = tp.2.1
          · subst hj; exact (Plan.hShell_disj_ownMod p (GN.glued p).sgnV1).mono_left hOsh
          · exact (Plan.hShell_disj_obs p (GN.glued p).sgnV1).mono hOsh
              (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨j', hj⟩, h⟩))))))))
        · exact (Plan.hShell_disj_obs p (GN.glued p).sgnV1).mono hOsh
            (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨l, hlt⟩, h⟩)))))))))
      have hSh_col (l : Qv.Q.S.κ) : Disjoint (GN.outerShell p) (Set.range (Qv.Q.S.outerCollar l).collarMap) := by
        set tp := s2bParBranchTorusIdx (Sel.partner p.1 p.2).1
        by_cases hlt : l = tp.1
        · subst hlt
          refine Disjoint.mono_right (s2b_outerCollar_subset_closedHalf_union_retBase Qv S1 tp.1)
            (Disjoint.union_right
              ((Plan.hShell_disj_obs p (GN.glued p).sgnV1).mono hOsh
                (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))))))
              ((Plan.hShell_disj_obs p (GN.glued p).sgnV1).mono hOsh
                (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))
        · exact (Plan.hShell_disj_obs p (GN.glued p).sgnV1).mono hOsh
            (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨l, hlt⟩, h⟩))))))))))
      have hK_col (l : Qv.Q.S.κ) : Disjoint (GN.glued p).K_neck (Set.range (Qv.Q.S.outerCollar l).collarMap) :=
        Disjoint.mono_right (s2b_outerCollar_subset_closedHalf_union_retBase Qv S1 l)
          (Disjoint.union_right
            ((GN.hKneck_disj_zopen p).mono_right fun _ h =>
              Or.inl (Or.inr (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨l, h⟩))))))
            ((GN.hKneck_disj_zopen p).mono_right fun _ h =>
              Or.inl (Or.inl (mem_iUnion.mpr ⟨l, S1.stage1_thickening_eq l ▸ Or.inl h⟩))))
      refine ⟨(Disjoint.union_left ((GN.hKneck_disj_zopen p).mono_right fun _ h => Or.inl (Or.inl (mem_iUnion.mpr ⟨x.1, h⟩)))
          (hSh_T x.1)).mono_left hsub,
        (Disjoint.union_left ((GN.hKneck_disj_zopen p).mono_right fun _ h => Or.inl (Or.inr (Or.inl (Or.inl (Or.inl h)))))
          ((Plan.hShell_disj_obs p (GN.glued p).sgnV1).mono hOsh fun _ h =>
            Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))))))).mono_left hsub,
        fun l _ => (Disjoint.union_left ((GN.hKneck_disj_zopen p).mono_right fun _ h => Or.inl (Or.inl (mem_iUnion.mpr ⟨l, h⟩)))
          (hSh_T l)).mono_left hsub,
        ((Disjoint.union_left (hK_col x.1) (hSh_col x.1)).mono_right (Set.image_subset_range _ _)).mono_left hsub,
        fun l _ => (Disjoint.union_left (hK_col l) (hSh_col l)).mono_left hsub,
        (Disjoint.union_left (GN.hKneck_disj_localFill p)
          ((Plan.hShell_disj_obs p (GN.glued p).sgnV1).mono hOsh fun _ h =>
            Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))).mono_left hsub,
        fun m => (Disjoint.union_left (GN.hKneck_disj_MA1_exact p m)
          ((Plan.hShell_disj_obs p (GN.glued p).sgnV1).mono hOsh fun _ h =>
            Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨m, h⟩)))))).mono_left hsub,
        (Disjoint.union_left ((GN.hKneck_disj_zopen p).mono_right fun _ h => Or.inr h)
          ((Plan.hShell_disj_obs p (GN.glued p).sgnV1).mono hOsh fun _ h =>
            Or.inl (Or.inl (Or.inr h)))).mono_left hsub,
        (Disjoint.union_left ((GN.hKneck_disj_zopen p).mono_right fun _ h => by
            rcases mem_iUnion.mp h with ⟨m, q, _, rfl⟩
            exact Or.inl (Or.inr (Or.inl (Or.inr (mem_iUnion.mpr ⟨m, Or.inr ⟨q, rfl⟩⟩)))))
          ((Plan.hShell_disj_obs p (GN.glued p).sgnV1).mono hOsh fun _ h =>
            Or.inl (Or.inr h))).mono_left hsub⟩
    -- Helper: body diameter at `extra05E_r1BodyRadius η_fill` via `05E_04B0.extra05E_sub25_bodyCarrier_small`.
    have hBody_diam {C' : SmoothCap4D (s2bParBdry x)} (hSub : Set.range C'.disc.framing ⊆ Set.range (G.C x).disc.framing)
        {ρ' : ℝ} (hρ'0 : 0 < ρ') (hρ'le : ∀ j : Fin g, ρ' ≤ GN.ρ_cap ⟨x, eP j⟩) :
        HasControlDiameter r (extra05E_r1BodyRadius η_fill)
          (C'.disc.framing '' {p : StandardHandle | ∀ j : Fin g,
              (GN.glued ⟨x, eP j⟩).r ≤ ‖(p.1 : Euc 2) - ((eP j).1 : Euc 2)‖} ∪
            ⋃ j : Fin g, (GN.glued ⟨x, eP j⟩).torusMap ρ' '' modelPuncturedTorus4D) := by
      have hCx_small : HasControlDiameter r (extra05_r1WhitRadius η_fill) (Set.range (G.C x).disc.framing) := by
        rcases x with ⟨kx, ⟨jx | jx, hx⟩⟩
        · exact (sep.hCpar_small kx jx hx).1.mono (G.sub ⟨kx, ⟨.inl jx, hx⟩⟩)
        · exact (sep.hCpar_small kx jx hx).2.mono (G.sub ⟨kx, ⟨.inr jx, hx⟩⟩)
      let T_arm (j : Fin g) : Set M := GN.W_arm (Sel.partner x (eP j)).1
      let S_sh (j : Fin g) : Set M := s2bPlanTEnd Plan ⟨x, eP j⟩ (GN.glued ⟨x, eP j⟩).sgnV1 '' swarmFullThickTorus4D
      refine extra05E_sub25_bodyCarrier_small η_fill hCx_small (T_arm := T_arm) (S_shell := S_sh)
        (fun j => GN.hWarm_small _) (fun j => Plan.hShell_small ⟨x, eP j⟩ (GN.glued ⟨x, eP j⟩).sgnV1)
        (fun j => ⟨(G.C x).disc.core (eP j).1, (G.C x).disc.range_core_subset ⟨(eP j).1, rfl⟩,
          GN.hWarm_sub _ ((G.C (Sel.partner x (eP j)).1).disc.range_core_subset
            ⟨(Sel.partner x (eP j)).2, (Sel.partner_hit x (eP j)).symm⟩)⟩)
        (fun j => ?_) ?_
      · set p : S2BPuncIdx Sel := ⟨x, eP j⟩
        set y := (Sel.partner p.1 p.2).1
        have hch0 : torusChordMap 0 ∈ swarmFullThickTorus4D := by
          have hcs : chordS1 0 = torusBaseE0 := by
            ext i; fin_cases i <;> simp [chordS1, torusBaseE0]
          have hc : torusChordMap (0 : Euc4) = torusThickMap torusBaseE0 torusBaseE0 0 := by
            unfold torusChordMap
            have h0 : euc4ToEuc2Prod (0 : Euc4) = (0, 0) := by ext i <;> fin_cases i <;> rfl
            rw [h0]; simp only [PiLp.zero_apply, hcs]
          rw [hc]
          exact ⟨torusBaseE0, torusBaseE0, 0, norm_torusBaseE0, norm_torusBaseE0, by simp, rfl⟩
        refine ⟨s2bPlanTEnd Plan p (GN.glued p).sgnV1 (torusChordMap 0), ?_, ⟨torusChordMap 0, hch0, rfl⟩⟩
        have hhit := Plan.hS_hit p (GN.glued p).sgnV1
        have hGH := (Plan.tr y).hGH _ (Plan.hRay_hit_W p)
        have hu_mem : ‖Plan.r_hit p • rotAngle2D (Plan.τ_p p) torusAntiE0‖ ≤ 1 := by
          rw [norm_smul, Real.norm_of_nonneg (by linarith only [Plan.hr_lo_ge y, Plan.hr_lo_r1 y, Plan.hr1_rcol p, Plan.hrcol_rhit p]),
            norm_rotAngle2D, norm_torusAntiE0, mul_one]
          exact (Plan.hrhit_lt1 p).le
        let u_hit : ClosedD2 := ⟨Plan.r_hit p • rotAngle2D (Plan.τ_p p) torusAntiE0, mem_closedBall_zero_iff.mpr hu_mem⟩
        have hEq : s2bPlanTEnd Plan p (GN.glued p).sgnV1 (torusChordMap 0) = (G.C y).disc.core u_hit := by
          change (S1.t (s2bParBranchTorusIdx y).1).torusMap (s2bParBranchTorusIdx y).2.1
            (s2bShellPinched y.2.1.isRight (Plan.τ_star p) (Plan.φ_star p) (Plan.s_star p)
              (Plan.ε_s p) (Plan.ε_t0 p) (Plan.ε_t1 p) (GN.glued p).sgnV1 (torusChordMap 0)) = _
          rw [hhit]
          exact hGH.trans ((G.C y).disc.extMap_eq (u_hit, ⟨0, mem_closedBall_self zero_le_one⟩))
        rw [hEq]; exact GN.hWarm_sub y ((G.C y).disc.range_core_subset ⟨u_hit, rfl⟩)
      · refine union_subset ((Set.image_subset_range _ _).trans (hSub.trans subset_union_left))
          (iUnion_subset fun j => ((GN.hTorus_sub_neck_outer ⟨x, eP j⟩ hρ'0 (hρ'le j)).trans
            (union_subset_union (GN.hKneck_Warm ⟨x, eP j⟩) (GN.hOuter_sub_shell ⟨x, eP j⟩))).trans
            ((subset_iUnion (fun l => T_arm l ∪ S_sh l) j).trans subset_union_right))
    -- Now split on `g = 0` (embedded) vs `1 ≤ g` (punctured)!
    by_cases hg0 : g = 0
    · have hEmpty : IsEmpty (Fin g) := ⟨fun j => Nat.not_lt_zero j.1 (hg0 ▸ j.2)⟩
      have hCore_inj : Set.InjOn (G.C x).disc.core Set.univ := fun u _ v _ hEq => by
        by_contra hne
        have hu : u ∉ Sel.P x := fun h => hEmpty.false (eP.symm ⟨u, h⟩)
        have hv : v ∉ Sel.P x := fun h => hEmpty.false (eP.symm ⟨v, h⟩)
        exact Sel.self_inj_off_P x u v hu hv hne hEq
      obtain ⟨r_inj, ρ_inj, _hrinj0, hrinj1, hρinj0, _hρinj1, hThinInj⟩ :=
        (G.C x).exists_thinNormal_injOn_punctured_v5 isClosed_univ hCore_inj
      let r₀ : ℝ := max (max r_Zb r_ow) r_inj
      let ρ' : ℝ := min (min ρ_Zb ρ_ow) ρ_inj
      have hr0_pos : 0 < r₀ := lt_of_lt_of_le (by linarith only [hrZb_lo]) ((le_max_left _ _).trans (le_max_left _ _))
      have hr0_lt1 : r₀ < 1 := max_lt (max_lt hrZb_lt1 hrow_lt1) hrinj1
      have hρ'0 : 0 < ρ' := lt_min (lt_min hρZb0 hρow0) hρinj0
      have hρ'1 : ρ' ≤ 1 := ((min_le_left _ _).trans (min_le_left _ _)).trans hρZb1
      let C' : SmoothCap4D (s2bParBdry x) := (G.C x).thinNormal hρ'0 hρ'1 hr0_pos hr0_lt1
      have hSub_G : Set.range C'.disc.framing ⊆ Set.range (G.C x).disc.framing :=
        (G.C x).thinNormal_range_subset hρ'0 hρ'1 hr0_pos hr0_lt1
      have hZb_disj : Disjoint (Set.range C'.disc.framing) (Z_base x) := by
        have hEq : Set.range C'.disc.framing = C'.disc.framing '' {p : StandardHandle | p.1 ∈ K_base x} := by
          ext y; constructor
          · rintro ⟨p, rfl⟩; exact ⟨p, fun q => (hEmpty.false (eP.symm q)).elim, rfl⟩
          · rintro ⟨p, _, rfl⟩; exact ⟨p, rfl⟩
        rw [hEq]
        exact hThin_Zb hρ'0 hρ'1 hr0_pos hr0_lt1 ((le_max_left _ _).trans (le_max_left _ _))
          ((min_le_left _ _).trans (min_le_left _ _))
      have hBody_eq_range :
          C'.disc.framing '' {p : StandardHandle | ∀ j : Fin g,
              (GN.glued ⟨x, eP j⟩).r ≤ ‖(p.1 : Euc 2) - ((eP j).1 : Euc 2)‖} ∪
            ⋃ j : Fin g, (GN.glued ⟨x, eP j⟩).torusMap ρ' '' modelPuncturedTorus4D =
          Set.range C'.disc.framing := by
        ext y; constructor
        · rintro (⟨p, _, rfl⟩ | hU)
          · exact ⟨p, rfl⟩
          · rcases mem_iUnion.mp hU with ⟨j, _⟩; exact (hEmpty.false j).elim
        · rintro ⟨p, rfl⟩; exact Or.inl ⟨p, fun j => (hEmpty.false j).elim, rfl⟩
      refine ⟨⟨{
        C' := C', hSub_G := hSub_G, g := g, puncEquiv := eP, ρ_x := ρ', hρx0 := hρ'0
        hρx_le := fun j => (hEmpty.false j).elim
        hu_in := fun j => (hEmpty.false j).elim
        hu_disj := fun j => (hEmpty.false j).elim
        hC_inj := (hThinInj hρ'0 hρ'1 hr0_pos hr0_lt1 (le_max_right _ _) (min_le_right _ _)).mono (by
          rintro _ ⟨p, _, rfl⟩; exact ⟨p, trivial, rfl⟩)
        hseam_glue := fun j => (hEmpty.false j).elim
        hbase_inter_torus := fun j => (hEmpty.false j).elim
        hseam_open := fun j => (hEmpty.false j).elim
        bA := fun j => (hEmpty.false j).elim
        bB := fun j => (hEmpty.false j).elim
        hbA_eq := fun j => (hEmpty.false j).elim
        hbB_eq := fun j => (hEmpty.false j).elim
        bodyEnv := _
        hBody_eq := rfl
        hBody_cpt := hBody_eq_range ▸ isCompact_range C'.disc.framing.continuous
        hBody_small := hBody_diam hSub_G hρ'0 (fun j => (hEmpty.false j).elim)
        hC_open_lower := by
          rw [S1.stage1_thickening_eq x.1]
          refine Disjoint.union_right
            (hZb_disj.mono (Set.image_subset_range _ _) (fun _ h => Or.inl (Or.inr h)))
            (disjoint_iUnion_right.mpr fun j' => ?_)
          by_cases hj : j' = t_x.2.1
          · subst hj
            exact (hThin_ow hρ'0 hρ'1 hr0_pos hr0_lt1 ((le_max_right _ _).trans (le_max_left _ _))
              ((min_le_left _ _).trans (min_le_right _ _))).mono_left (Set.image_mono (by exact fun _ h => h.1))
          · exact hZb_disj.mono (Set.image_subset_range _ _)
              (fun _ h => Or.inr (mem_iUnion.mpr ⟨⟨j', hj⟩, h⟩))
        htor_lower := fun j => (hEmpty.false j).elim
        htor_K := fun j => (hEmpty.false j).elim
        htor_pw := fun j => (hEmpty.false j).elim
        hBody_clear_foreign_stage1 := fun l hne => hBody_eq_range ▸
          hZb_disj.mono_right (fun _ h => Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨l, hne⟩, h⟩))))
        hBody_clear_ownCollar := hBody_eq_range ▸
          hZb_disj.mono_right (fun _ h => Or.inl (Or.inl (Or.inl (Or.inr (Or.inl h)))))
        hBody_clear_foreignCollar := fun l hne => hBody_eq_range ▸
          hZb_disj.mono_right (fun _ h => Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (mem_iUnion.mpr ⟨⟨l, hne⟩, h⟩))))))
        hBody_clear_localFill := hBody_eq_range ▸
          hZb_disj.mono_right (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))
        hBody_clear_MA1_exact := fun m => hBody_eq_range ▸
          hZb_disj.mono_right (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨m, h⟩)))))))))
        hBody_clear_crescent := hBody_eq_range ▸
          hZb_disj.mono_right (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))
        hBody_clear_thinB := hBody_eq_range ▸
          hZb_disj.mono_right (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
        hBody_clear_whitObs := hBody_eq_range ▸ C'.disc.disjoint_K },
        hZb_disj.mono_left (Set.image_subset_range _ _)⟩⟩
    · -- Punctured case `1 ≤ g`!
      have hg1 : 1 ≤ g := Nat.one_le_iff_ne_zero.mpr hg0
      have hFin_ne : (Finset.univ : Finset (Fin g)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hg1⟩⟩
      let r_ext : ℝ := max (max (max r_Zb r_ow) r_out) (Finset.univ.sup' hFin_ne r_kj)
      let ρ_ext : ℝ := min (min (min ρ_Zb ρ_ow) ρ_out)
        (min (Finset.univ.inf' hFin_ne ρ_kj) (Finset.univ.inf' hFin_ne fun j => GN.ρ_cap ⟨x, eP j⟩))
      have hrext0 : 0 < r_ext :=
        lt_of_lt_of_le (by linarith only [hrZb_lo]) (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
      have hrext1 : r_ext < 1 := max_lt (max_lt (max_lt hrZb_lt1 hrow_lt1) hrout_lt1)
        ((Finset.sup'_lt_iff hFin_ne).mpr fun j _ => hrkj_lt1 j)
      have hρext0 : 0 < ρ_ext := lt_min (lt_min (lt_min hρZb0 hρow0) hρout0)
        (lt_min ((Finset.lt_inf'_iff hFin_ne).mpr fun j _ => hρkj0 j)
          ((Finset.lt_inf'_iff hFin_ne).mpr fun j _ => GN.hρcap0 ⟨x, eP j⟩))
      have hρext1 : ρ_ext ≤ 1 := (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)).trans hρZb1
      have hρext_cap (j : Fin g) : ρ_ext ≤ GN.ρ_cap ⟨x, eP j⟩ :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ j)))
      obtain ⟨ρ', r₀, hρ'0, hρ'1, hr0, hr1, hr_ext_le, hρ_ext_le, _hρ_max, hu_in, hC_inj,
          hseam_glue, hbase_inter, hseam_open⟩ :=
        s2b_pushed_punctured_cap_body_of_glued (G.C x) hg1 (fun j => ((eP j).1 : Euc 2))
          (fun j => GN.glued ⟨x, eP j⟩)
          (fun j => Plan.hrH_in ⟨x, eP j⟩)
          (fun j₁ j₂ hne => GN.hr_gap x (eP j₁) (eP j₂) (fun h => hne (eP.injective h)))
          (fun u hu v hv hEq => by
            by_contra hne
            have huP : u ∉ Sel.P x := fun h => hu (eP.symm ⟨u, h⟩) (congrArg (fun q : Sel.P x => q.1.1) (eP.apply_symm_apply ⟨u, h⟩)).symm
            have hvP : v ∉ Sel.P x := fun h => hv (eP.symm ⟨v, h⟩) (congrArg (fun q : Sel.P x => q.1.1) (eP.apply_symm_apply ⟨v, h⟩)).symm
            exact Sel.self_inj_off_P x u v huP hvP hne hEq)
          hrext0 hrext1 hρext0 hρext1
          (fun hρ0 hρ1 h0 h1 hrle hρle j =>
            (hThin_kj j hρ0 hρ1 h0 h1
              ((Finset.le_sup' r_kj (Finset.mem_univ j)).trans ((le_max_right _ _).trans hrle))
              (hρle.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (Finset.inf'_le _ (Finset.mem_univ j)))))).mono_left
              (Set.image_mono fun (p : StandardHandle) (h : Plan.r_H ⟨x, eP j⟩ / 2 < ‖(p.1 : Euc 2) - ((eP j).1 : Euc 2)‖) => h.le))
          (fun hρ0 hρ1 h0 h1 hrle hρle j =>
            (hThin_out hρ0 hρ1 h0 h1
              (((le_max_right _ _).trans (le_max_left _ _)).trans hrle)
              (hρle.trans ((min_le_left _ _).trans (min_le_right _ _)))).mono
              (by rintro _ ⟨p, rfl⟩; exact ⟨p, trivial, rfl⟩)
              (fun pt hpt => mem_iUnion.mpr ⟨⟨x, eP j⟩, by
                rw [GN.hOuter_eq ⟨x, eP j⟩]
                rcases hpt with hFar | ⟨_, ⟨w, ⟨h1, h2, h3⟩, rfl⟩, rfl⟩
                · exact Or.inl hFar
                · exact Or.inr ⟨torusChordMap w, ⟨w, ⟨h1, h2, h3.trans (hρle.trans (hρext_cap j))⟩, rfl⟩, rfl⟩⟩))
      let C' : SmoothCap4D (s2bParBdry x) := (G.C x).thinNormal hρ'0 hρ'1 hr0 hr1
      have hSub_G : Set.range C'.disc.framing ⊆ Set.range (G.C x).disc.framing :=
        (G.C x).thinNormal_range_subset hρ'0 hρ'1 hr0 hr1
      have hρ'_cap (j : Fin g) : ρ' ≤ GN.ρ_cap ⟨x, eP j⟩ := hρ_ext_le.trans (hρext_cap j)
      have hZb_disj : Disjoint
          (C'.disc.framing '' {p : StandardHandle | ∀ j : Fin g,
            (GN.glued ⟨x, eP j⟩).r ≤ ‖(p.1 : Euc 2) - ((eP j).1 : Euc 2)‖}) (Z_base x) := by
        refine (hThin_Zb hρ'0 hρ'1 hr0 hr1
          ((((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hr_ext_le)
          (hρ_ext_le.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)))).mono_left ?_
        refine Set.image_mono fun p hp q => ?_
        have h := hp (eP.symm q); rwa [eP.apply_symm_apply] at h
      have hBdy_ex (j : Fin g) := s2b_framedDiskBoundary_of_glued
        ((GN.glued ⟨x, eP j⟩).htor_open hρ'0 ((hρ'_cap j).trans (GN.hρcap_le_max _)))
        ((GN.glued ⟨x, eP j⟩).htor_dom hρ'0 ((hρ'_cap j).trans (GN.hρcap_le_max _)))
        ((GN.glued ⟨x, eP j⟩).htor_cd hρ'0 ((hρ'_cap j).trans (GN.hρcap_le_max _)))
        ((GN.glued ⟨x, eP j⟩).htor_bij hρ'0 ((hρ'_cap j).trans (GN.hρcap_le_max _)))
        ((GN.glued ⟨x, eP j⟩).htor_inj hρ'0 ((hρ'_cap j).trans (GN.hρcap_le_max _)))
        (hTor_clear_all j hρ'0 (hρ'_cap j)).2.1
      choose bA bB hbA_eq hbB_eq using hBdy_ex
      have hBase_cpt : IsCompact (C'.disc.framing '' {p : StandardHandle | ∀ j : Fin g,
          (GN.glued ⟨x, eP j⟩).r ≤ ‖(p.1 : Euc 2) - ((eP j).1 : Euc 2)‖}) := by
        have hcl : IsClosed {p : StandardHandle | ∀ j : Fin g,
            (GN.glued ⟨x, eP j⟩).r ≤ ‖(p.1 : Euc 2) - ((eP j).1 : Euc 2)‖} := by
          have hEq : {p : StandardHandle | ∀ j : Fin g,
              (GN.glued ⟨x, eP j⟩).r ≤ ‖(p.1 : Euc 2) - ((eP j).1 : Euc 2)‖} =
              ⋂ j : Fin g, {p : StandardHandle | (GN.glued ⟨x, eP j⟩).r ≤ ‖(p.1 : Euc 2) - ((eP j).1 : Euc 2)‖} := by
            ext p; simp
          rw [hEq]
          exact isClosed_iInter fun j =>
            isClosed_le continuous_const ((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm
        exact hcl.isCompact.image C'.disc.framing.continuous
      have hTor_cpt (j : Fin g) : IsCompact ((GN.glued ⟨x, eP j⟩).torusMap ρ' '' modelPuncturedTorus4D) :=
        s2b_isCompact_modelPuncturedTorus4D.image_of_continuousOn
          (((GN.glued ⟨x, eP j⟩).htor_cd hρ'0 ((hρ'_cap j).trans (GN.hρcap_le_max _))).continuousOn.mono
            ((GN.glued ⟨x, eP j⟩).htor_dom hρ'0 ((hρ'_cap j).trans (GN.hρcap_le_max _))))
      refine ⟨⟨{
        C' := C', hSub_G := hSub_G, g := g, puncEquiv := eP, ρ_x := ρ', hρx0 := hρ'0
        hρx_le := hρ'_cap, hu_in := hu_in
        hu_disj := fun j₁ j₂ hne => GN.hr_gap x (eP j₁) (eP j₂) (fun h => hne (eP.injective h))
        hC_inj := hC_inj, hseam_glue := hseam_glue, hbase_inter_torus := hbase_inter, hseam_open := hseam_open
        bA := bA, bB := bB, hbA_eq := hbA_eq, hbB_eq := hbB_eq
        bodyEnv := _, hBody_eq := rfl
        hBody_cpt := hBase_cpt.union (isCompact_iUnion hTor_cpt)
        hBody_small := hBody_diam hSub_G hρ'0 hρ'_cap
        hC_open_lower := by
          rw [S1.stage1_thickening_eq x.1]
          refine Disjoint.union_right
            (hZb_disj.mono (Set.image_mono (by exact fun _ h => h.2)) (fun _ h => Or.inl (Or.inr h)))
            (disjoint_iUnion_right.mpr fun j' => ?_)
          by_cases hj : j' = t_x.2.1
          · subst hj
            exact (hThin_ow hρ'0 hρ'1 hr0 hr1
              ((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hr_ext_le)
              (hρ_ext_le.trans (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)))).mono_left
              (Set.image_mono (by exact fun _ h => h.1))
          · exact hZb_disj.mono (Set.image_mono (by exact fun _ h => h.2))
              (fun _ h => Or.inr (mem_iUnion.mpr ⟨⟨j', hj⟩, h⟩))
        htor_lower := fun j => (hTor_clear_all j hρ'0 (hρ'_cap j)).1
        htor_K := fun j => (hTor_clear_all j hρ'0 (hρ'_cap j)).2.1
        htor_pw := fun j₁ j₂ hne => by
          have hpne : (⟨x, eP j₁⟩ : S2BPuncIdx Sel) ≠ ⟨x, eP j₂⟩ := fun h => hne (eP.injective (eq_of_heq (Sigma.mk.inj h).2))
          refine (Disjoint.union_left
            (Disjoint.union_right (GN.hKneck_pw hpne) (GN.hKneck_disj_outer_ne _ _ hpne))
            (Disjoint.union_right (GN.hKneck_disj_outer_ne _ _ hpne.symm).symm (GN.hOuter_pw hpne))).mono
            (GN.hTorus_sub_neck_outer _ hρ'0 (hρ'_cap j₁)) (GN.hTorus_sub_neck_outer _ hρ'0 (hρ'_cap j₂))
        hBody_clear_foreign_stage1 := fun l hne => Disjoint.union_left
          (hZb_disj.mono_right (fun _ h => Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨l, hne⟩, h⟩)))))
          (disjoint_iUnion_left.mpr fun j => (hTor_clear_all j hρ'0 (hρ'_cap j)).2.2.1 l hne)
        hBody_clear_ownCollar := Disjoint.union_left
          (hZb_disj.mono_right (fun _ h => Or.inl (Or.inl (Or.inl (Or.inr (Or.inl h))))))
          (disjoint_iUnion_left.mpr fun j => (hTor_clear_all j hρ'0 (hρ'_cap j)).2.2.2.1)
        hBody_clear_foreignCollar := fun l hne => Disjoint.union_left
          (hZb_disj.mono_right (fun _ h => Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (mem_iUnion.mpr ⟨⟨l, hne⟩, h⟩)))))))
          (disjoint_iUnion_left.mpr fun j => (hTor_clear_all j hρ'0 (hρ'_cap j)).2.2.2.2.1 l hne)
        hBody_clear_localFill := Disjoint.union_left
          (hZb_disj.mono_right (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))))
          (disjoint_iUnion_left.mpr fun j => (hTor_clear_all j hρ'0 (hρ'_cap j)).2.2.2.2.2.1)
        hBody_clear_MA1_exact := fun m => Disjoint.union_left
          (hZb_disj.mono_right (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨m, h⟩))))))))))
          (disjoint_iUnion_left.mpr fun j => (hTor_clear_all j hρ'0 (hρ'_cap j)).2.2.2.2.2.2.1 m)
        hBody_clear_crescent := Disjoint.union_left
          (hZb_disj.mono_right (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))
          (disjoint_iUnion_left.mpr fun j => (hTor_clear_all j hρ'0 (hρ'_cap j)).2.2.2.2.2.2.2.1)
        hBody_clear_thinB := Disjoint.union_left
          (hZb_disj.mono_right (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))
          (disjoint_iUnion_left.mpr fun j => (hTor_clear_all j hρ'0 (hρ'_cap j)).2.2.2.2.2.2.2.2)
        hBody_clear_whitObs := Disjoint.union_left
          (C'.disc.disjoint_K.mono_left (Set.image_subset_range _ _))
          (disjoint_iUnion_left.mpr fun j => (hTor_clear_all j hρ'0 (hρ'_cap j)).2.1) }, hZb_disj⟩⟩
  -- Step 4: Package global `S2BGlobalBodyData` with global pairwise disjointness & local finiteness!
  let branch (x : Idx) : S2BBranchBodyData (extra05E_r1BodyRadius η_fill) GN x := (Classical.choice (hBranch_ex x)).1
  have hBase_Zb (x : Idx) :
      Disjoint ((branch x).C'.disc.framing '' {p : StandardHandle | ∀ j : Fin (branch x).g,
        (GN.glued ⟨x, (branch x).puncEquiv j⟩).r ≤ ‖(p.1 : Euc 2) - (((branch x).puncEquiv j).1 : Euc 2)‖})
        (Z_base x) := (Classical.choice (hBranch_ex x)).2
  have hBody_pw : Pairwise (Disjoint on fun x : Idx => (branch x).bodyEnv) := by
    intro x₁ x₂ hne
    dsimp only [Function.onFun]
    rw [(branch x₁).hBody_eq, (branch x₂).hBody_eq]
    have hB1_U : (branch x₁).C'.disc.framing '' {p : StandardHandle | ∀ j : Fin (branch x₁).g,
        (GN.glued ⟨x₁, (branch x₁).puncEquiv j⟩).r ≤ ‖(p.1 : Euc 2) - (((branch x₁).puncEquiv j).1 : Euc 2)‖} ⊆
        U_base x₁ := fun y hy => by
      by_contra hnot; exact Set.disjoint_left.mp (hBase_Zb x₁) hy
        (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hnot))))))))))
    have hB2_U : (branch x₂).C'.disc.framing '' {p : StandardHandle | ∀ j : Fin (branch x₂).g,
        (GN.glued ⟨x₂, (branch x₂).puncEquiv j⟩).r ≤ ‖(p.1 : Euc 2) - (((branch x₂).puncEquiv j).1 : Euc 2)‖} ⊆
        U_base x₂ := fun y hy => by
      by_contra hnot; exact Set.disjoint_left.mp (hBase_Zb x₂) hy
        (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hnot))))))))))
    refine Disjoint.union_left
      (Disjoint.union_right ((hUbase_pw hne).mono hB1_U hB2_U)
        (disjoint_iUnion_right.mpr fun j₂ => ?_))
      (disjoint_iUnion_left.mpr fun j₁ => Disjoint.union_right ?_
        (disjoint_iUnion_right.mpr fun j₂ => ?_))
    · let p₂ : S2BPuncIdx Sel := ⟨x₂, (branch x₂).puncEquiv j₂⟩
      have hKsub : (GN.glued p₂).K_neck ⊆ Z_base x₁ := fun _ h =>
        Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨p₂, hne.symm⟩, h⟩)))))))))
      have hOsub : GN.outerShell p₂ ⊆ Z_base x₁ := fun _ h =>
        Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨p₂, h⟩))))))))))
      refine (Disjoint.union_right ((hBase_Zb x₁).mono_right hKsub)
        ((hBase_Zb x₁).mono_right hOsub)).mono_right
        (GN.hTorus_sub_neck_outer p₂ (branch x₂).hρx0 ((branch x₂).hρx_le j₂))
    · let p₁ : S2BPuncIdx Sel := ⟨x₁, (branch x₁).puncEquiv j₁⟩
      have hKsub : (GN.glued p₁).K_neck ⊆ Z_base x₂ := fun _ h =>
        Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨p₁, hne⟩, h⟩)))))))))
      have hOsub : GN.outerShell p₁ ⊆ Z_base x₂ := fun _ h =>
        Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨p₁, h⟩))))))))))
      refine (Disjoint.union_right ((hBase_Zb x₂).mono_right hKsub)
        ((hBase_Zb x₂).mono_right hOsub)).symm.mono_left
        (GN.hTorus_sub_neck_outer p₁ (branch x₁).hρx0 ((branch x₁).hρx_le j₁))
    · let p₁ : S2BPuncIdx Sel := ⟨x₁, (branch x₁).puncEquiv j₁⟩
      let p₂ : S2BPuncIdx Sel := ⟨x₂, (branch x₂).puncEquiv j₂⟩
      have hpne : p₁ ≠ p₂ := fun h => hne (congrArg Sigma.fst h)
      refine (Disjoint.union_left
        (Disjoint.union_right (GN.hKneck_pw hpne) (GN.hKneck_disj_outer_ne p₁ p₂ hpne))
        (Disjoint.union_right (GN.hKneck_disj_outer_ne p₂ p₁ hpne.symm).symm (GN.hOuter_pw hpne))).mono
        (GN.hTorus_sub_neck_outer p₁ (branch x₁).hρx0 ((branch x₁).hρx_le j₁))
        (GN.hTorus_sub_neck_outer p₂ (branch x₂).hρx0 ((branch x₂).hρx_le j₂))
  have hBody_lf : LocallyFinite (fun x : Idx => (branch x).bodyEnv) := by
    refine s2b_lf_of_finite_fiber_and_control P.continuous_r P.proper_r
      (fun x : Idx => x.1) (fun k => ?_) (s2b_stage1_thickening_lf S1)
      (fun x => ?_) (fun x => (branch x).hBody_small)
    · let f : {i : Fin (S1.T k).stage.toThickened.genus ⊕ Fin (S1.T k).stage.toThickened.genus //
          S1.isParTorus k ((Sum.elim id id i).cast (sep.hG_eq k))} → Idx := fun p => ⟨k, p⟩
      refine (Set.finite_range f).subset ?_
      rintro ⟨k', p⟩ hk'; change k' = k at hk'; subst hk'; exact ⟨p, rfl⟩
    · refine ⟨(s2bParBdry x).map extra05E_baseAttPt, ?_, hBdy_T x ⟨extra05E_baseAttPt, rfl⟩⟩
      rw [(branch x).hBody_eq]; left
      refine ⟨extra05E_baseAttPt.1, fun j => ?_, (branch x).C'.disc.agrees_boundary extra05E_baseAttPt⟩
      have h1 : ‖(extra05E_baseAttPt.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp extra05E_baseAttPt.2
      have htri := norm_sub_norm_le (extra05E_baseAttPt.1.1 : Euc 2) (((branch x).puncEquiv j).1 : Euc 2)
      linarith only [htri, h1, (branch x).hu_in j]
  exact ⟨{
    branch := branch
    hBody_pw := hBody_pw
    hBody_lf := hBody_lf
    hBody_union_cl := hBody_lf.isClosed_iUnion fun x => (branch x).hBody_cpt.isClosed }⟩

end GlobalBodyData

#print axioms s2b_open_cap_disj_own_torus
#print axioms s2b_outerCollar_subset_closedHalf_union_retBase
#print axioms s2b_parBdry_pw
#print axioms s2b_exists_globalBodyData

end Poincare4DModern.Core
