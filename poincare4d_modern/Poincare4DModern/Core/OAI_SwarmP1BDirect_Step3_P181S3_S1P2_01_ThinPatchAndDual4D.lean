import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_P181S3_S1_01_RichStep1Assembly4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_26_ThinExteriorDual4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS2P2_14_ThinLinkedDual4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3A_RouteB_07A_LinkedP1InterfaceAndSplit4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step2_FramedSurfaceCharts4D
import Batteries.Tactic.OpenPrivate

/-!
# Prop. 18.1 Step 1 Piece 2 — Part 01: Patch & Exterior-Dual Base-Clearance Thinning
(`OAI_SwarmP1BDirect_Step3_P181S3_S1P2_01_ThinPatchAndDual4D`)

Given `P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0` and any closed `Z_Sclean` avoiding
`range (P1.D_pos3 h).disc.core`, constructs per-handle thinned planar patches `F_patch' h`
and thinned linked height-3 exterior duals `(F_pos3' h, D_pos3' h)` inside open rooms
`V_ext' h ⊆ P1.V_ext h` such that:
1. `range (F_patch' h).framing ∩ (P1.T6₁ h.1).baseCarrier = range (F_patch' h).core`
   (preserving `core`, `discCoreMap4D`, `Injective`, `Bijective fderiv`, `hF_transv_of_plane`);
2. `V_ext' h ∩ (⋃ l, (P1.T6₁ l).baseCarrier) ⊆ range (F_patch' h).core`;
3. `Disjoint (range (D_pos3' h).disc.framing) Z_Sclean`;
4. Round guard ball `closedBall z_guard r_g ⊆ ball 0 1 ∩ r₃.remainingPlane (closedDisk 2)`
   covering `range (D_pos3' h).disc.framing ∩ T6₁.Φ '' r₃.image` together with a safe point
   `x_safe ∈ OpenD2` outside `closedBall z_guard r_g`.

Zero `sorry`, zero `admit`, zero custom axioms.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real BigOperators Classical
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

open private cinfFramedDisc_of_global_smooth_l4 from
  Poincare4DModern.Core.OAI_SwarmL4Disk_SmoothApprox4D
open private uniDual_03C2B_isOpen_rem2 uniDual_03C2B_rem2_sub_chart from
  Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDual_03C2B_Half2SlotsAndFPlus4D

section ThinPatchAndDual

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

omit [SecondCountableTopology M] in
/-- Local diffeomorphism `F.extMap` maps the open handle box `OpenD2 × OpenD2` to an open set in `M`. -/
theorem s1p2_isOpen_extMap_openBox
    {K_obs : Set M} {b_F : FramedDiskBoundary M K_obs} (F : CInfFramedDisc b_F)
    (hF_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (F.extMap (handleToEuc4 p)) ∘ F.extMap) (handleToEuc4 p))) :
    IsOpen (F.extMap '' {z : Euc4 | (euc4ToEuc2Prod z).1 ∈ OpenD2 ∧ (euc4ToEuc2Prod z).2 ∈ OpenD2}) := by
  let B4 : Set Euc4 := {z : Euc4 | (euc4ToEuc2Prod z).1 ∈ OpenD2 ∧ (euc4ToEuc2Prod z).2 ∈ OpenD2}
  have hB4_open : IsOpen B4 :=
    (isOpen_ball.preimage euc4FstCLM.continuous).inter (isOpen_ball.preimage euc4SndCLM.continuous)
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z₀, ⟨hz1, hz2⟩, rfl⟩
  let p₀ : StandardHandle :=
    (⟨(euc4ToEuc2Prod z₀).1, ball_subset_closedBall hz1⟩,
     ⟨(euc4ToEuc2Prod z₀).2, ball_subset_closedBall hz2⟩)
  have hp₀_eq : handleToEuc4 p₀ = z₀ := by
    unfold handleToEuc4 p₀; exact euc2ProdToEuc4_euc4ToEuc2Prod z₀
  let e := chartAt Euc4 (F.extMap z₀)
  have hcd : ContDiffAt ℝ ∞ (e ∘ F.extMap) z₀ :=
    contMDiffAt_iff_contDiffAt.mp
      ((contMDiffOn_chart.contMDiffAt (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp z₀
        F.contMDiff_extMap.contMDiffAt)
  have hbij0 : Function.Bijective (fderiv ℝ (e ∘ F.extMap) z₀) := by
    dsimp only [e]; rw [← hp₀_eq]; exact hF_bij p₀
  let L : Euc4 ≃L[ℝ] Euc4 :=
    ContinuousLinearEquiv.ofBijective (fderiv ℝ (e ∘ F.extMap) z₀)
      (LinearMap.ker_eq_bot.mpr hbij0.1) (LinearMap.range_eq_top.mpr hbij0.2)
  have hfd : HasFDerivAt (e ∘ F.extMap) (L : Euc4 →L[ℝ] Euc4) z₀ :=
    (hcd.differentiableAt (by simp)).hasFDerivAt
  let ph := hcd.toOpenPartialHomeomorph (e ∘ F.extMap) hfd (by simp)
  have hz₀_ph : z₀ ∈ ph.source := hcd.mem_toOpenPartialHomeomorph_source hfd (by simp)
  have hph_coe : ∀ z, ph z = e (F.extMap z) := fun z =>
    congrFun (hcd.toOpenPartialHomeomorph_coe hfd (by simp)) z
  let U₀ : Set Euc4 := ph.source ∩ B4 ∩ F.extMap ⁻¹' e.source
  have hU₀_o : IsOpen U₀ :=
    (ph.open_source.inter hB4_open).inter (e.open_source.preimage F.contMDiff_extMap.continuous)
  have hz₀_U₀ : z₀ ∈ U₀ := ⟨⟨hz₀_ph, hz1, hz2⟩, mem_chart_source Euc4 _⟩
  have hphU₀_o : IsOpen (ph '' U₀) :=
    (ph.isOpen_image_iff_of_subset_source (inter_subset_left.trans inter_subset_left)).mpr hU₀_o
  let V : Set M := e.source ∩ e ⁻¹' (ph '' U₀)
  have hV_o : IsOpen V := e.continuousOn_toFun.isOpen_inter_preimage e.open_source hphU₀_o
  have hy_V : F.extMap z₀ ∈ V := ⟨mem_chart_source Euc4 _, ⟨z₀, hz₀_U₀, hph_coe z₀⟩⟩
  refine mem_of_superset (hV_o.mem_nhds hy_V) ?_
  rintro y ⟨hy_src, z, hzU, hzEq⟩
  rw [hph_coe z] at hzEq
  have hy_eq : F.extMap z = y := e.injOn hzU.2 hy_src hzEq
  exact ⟨z, hzU.1.2, hy_eq⟩

/-- Linear algebra + strict-derivative lemma: if `f : Euc4 → Euc2` is `C^∞` at `(u₀, 0)` (`u₀ ∈ ClosedD2`),
has surjective `fderiv ℝ f (u₀, 0)`, and vanishes on `ClosedD2 × {0}` near `u₀`, then `f(u', v') = 0`
implies `v' = 0` for `(u', v') ∈ ClosedD2 × Euc2` sufficiently close to `(u₀, 0)`! -/
private lemma s1p2_local_slice_zero_implies_v_zero
    {f : Euc4 → Euc2} {u₀ : Euc2} (hu₀ : u₀ ∈ ClosedD2)
    (hf_cd : ContDiffAt ℝ ∞ f (euc2ProdToEuc4 (u₀, 0)))
    (hf_surj : Function.Surjective (fderiv ℝ f (euc2ProdToEuc4 (u₀, 0))))
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hf_zero : ∀ u ∈ ClosedD2, dist u u₀ < r₀ → f (euc2ProdToEuc4 (u, 0)) = 0) :
    ∃ δ > 0, ∀ u ∈ ClosedD2, dist u u₀ < δ → ∀ v : Euc2, ‖v‖ < δ →
      f (euc2ProdToEuc4 (u, v)) = 0 → v = 0 := by
  let z₀ : Euc4 := euc2ProdToEuc4 (u₀, 0)
  let L : Euc4 →L[ℝ] Euc2 := fderiv ℝ f z₀
  have hL_strict : HasStrictFDerivAt f L z₀ := hf_cd.hasStrictFDerivAt (by simp)
  -- Step 1: `L (u, 0) = 0` for all `u : Euc2` (by convexity of `ClosedD2` around `ball 0 (1/2)`!).
  have hL_fst_zero : ∀ w : Euc2, L (euc2ProdToEuc4 (w, 0)) = 0 := by
    have hdir : ∀ x ∈ ball (0 : Euc2) (1 / 2), L (euc2ProdToEuc4 (x - u₀, 0)) = 0 := by
      intro x hx
      let γ : ℝ → Euc4 := fun t => z₀ + t • euc2ProdToEuc4 (x - u₀, 0)
      have hγ_deriv : HasDerivAt γ (euc2ProdToEuc4 (x - u₀, 0)) 0 := by
        have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const (euc2ProdToEuc4 (x - u₀, 0))).const_add z₀
        rwa [one_smul] at h1
      have hcomp : HasDerivAt (f ∘ γ) (L (euc2ProdToEuc4 (x - u₀, 0))) 0 := by
        have h0 : γ 0 = z₀ := by simp [γ]
        have hfγ : HasFDerivAt f L (γ 0) := by rw [h0]; exact hL_strict.hasFDerivAt
        exact hfγ.comp_hasDerivAt 0 hγ_deriv
      have hev : (f ∘ γ) =ᶠ[𝓝[>] (0 : ℝ)] (fun _ => (0 : Euc2)) := by
        let ε₁ : ℝ := min 1 (r₀ / (‖x - u₀‖ + 1))
        have hε₁ : 0 < ε₁ := lt_min zero_lt_one (div_pos hr₀ (by positivity))
        filter_upwards [Ioo_mem_nhdsGT hε₁] with t ⟨ht0, ht1⟩
        have ht_le1 : t ≤ 1 := ht1.le.trans (min_le_left _ _)
        have hpt_eq : γ t = euc2ProdToEuc4 (u₀ + t • (x - u₀), 0) := by
          dsimp only [γ, z₀]
          ext i; fin_cases i <;> simp [euc2ProdToEuc4, mkEuc4]
        have hmem_D : u₀ + t • (x - u₀) ∈ ClosedD2 := by
          rw [mem_closedBall_zero_iff]
          have hrew : u₀ + t • (x - u₀) = (1 - t) • u₀ + t • x := by
            ext i; simp; ring
          rw [hrew]
          calc ‖(1 - t) • u₀ + t • x‖ ≤ ‖(1 - t) • u₀‖ + ‖t • x‖ := norm_add_le _ _
            _ = (1 - t) * ‖u₀‖ + t * ‖x‖ := by
                rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg ht0.le]
            _ ≤ (1 - t) * 1 + t * 1 := by
                have hx1 : ‖x‖ ≤ 1 := (mem_ball_zero_iff.mp hx).le.trans (by norm_num)
                have hu1 : ‖u₀‖ ≤ 1 := mem_closedBall_zero_iff.mp hu₀
                nlinarith
            _ = 1 := by ring
        have hdist : dist (u₀ + t • (x - u₀)) u₀ < r₀ := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0.le]
          have ht_r : t < r₀ / (‖x - u₀‖ + 1) := lt_of_lt_of_le ht1 (min_le_right _ _)
          have hmul : t * (‖x - u₀‖ + 1) < r₀ := (lt_div_iff₀ (by positivity)).mp ht_r
          nlinarith
        change f (γ t) = 0
        rw [hpt_eq]; exact hf_zero _ hmem_D hdist
      have hderiv0 : HasDerivWithinAt (f ∘ γ) 0 (Ioi (0 : ℝ)) 0 :=
        (hasDerivWithinAt_const (0 : ℝ) (Ioi (0 : ℝ)) (0 : Euc2)).congr_of_eventuallyEq hev
          (by simpa [γ, z₀] using hf_zero u₀ hu₀ (by simpa using hr₀))
      have h1 := hcomp.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi (0 : ℝ))
      have h2 := hderiv0.derivWithin (uniqueDiffWithinAt_Ioi (0 : ℝ))
      exact h1.symm.trans h2
    intro w
    by_cases hw : w = 0
    · subst hw
      rw [show euc2ProdToEuc4 (0, 0) = (0 : Euc4) by ext i; fin_cases i <;> simp [euc2ProdToEuc4, mkEuc4], map_zero]
    · let c : ℝ := 1 / (4 * ‖w‖)
      have hc0 : 0 < c := div_pos one_pos (mul_pos (by norm_num) (norm_pos_iff.mpr hw))
      have hcw_in : c • w ∈ ball (0 : Euc2) (1 / 2) := by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hc0.le]
        dsimp [c]; field_simp [norm_ne_zero_iff.mpr hw]; norm_num
      have h0_in : (0 : Euc2) ∈ ball (0 : Euc2) (1 / 2) := mem_ball_self (by norm_num)
      have hdiff : euc2ProdToEuc4 (c • w, 0) =
          euc2ProdToEuc4 (c • w - u₀, 0) - euc2ProdToEuc4 (0 - u₀, 0) := by
        ext i; fin_cases i <;> simp [euc2ProdToEuc4, mkEuc4]
      have hLcw : L (euc2ProdToEuc4 (c • w, 0)) = 0 := by
        rw [hdiff, map_sub, hdir (c • w) hcw_in, hdir 0 h0_in, sub_self]
      have hsmul : euc2ProdToEuc4 (c • w, 0) = c • euc2ProdToEuc4 (w, 0) := by
        ext i; fin_cases i <;> simp [euc2ProdToEuc4, mkEuc4]
      rw [hsmul, map_smul] at hLcw
      exact (smul_eq_zero.mp hLcw).resolve_left hc0.ne'
  -- Step 2: `Lv := fun v => L (euc2ProdToEuc4 (0, v))` is surjective, hence invertible!
  let iSnd : Euc2 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp (ContinuousLinearMap.inr ℝ Euc2 Euc2)
  let Lv : Euc2 →L[ℝ] Euc2 := L.comp iSnd
  have hL_eq : ∀ z : Euc4, L z = Lv (euc4ToEuc2Prod z).2 := fun z => by
    have hz : z = euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0) + iSnd (euc4ToEuc2Prod z).2 := by
      ext i; fin_cases i <;> simp [iSnd, euc2ProdToEuc4CLM, euc2ProdToEuc4, euc4ToEuc2Prod, mkEuc4]
    conv_lhs => rw [hz]
    rw [map_add, hL_fst_zero, zero_add]; rfl
  have hLv_surj : Function.Surjective Lv := fun y => by
    obtain ⟨z, rfl⟩ := hf_surj y
    exact ⟨(euc4ToEuc2Prod z).2, (hL_eq z).symm⟩
  have hLv_bij : Function.Bijective Lv :=
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr hLv_surj, hLv_surj⟩
  let Lv_equiv : Euc2 ≃L[ℝ] Euc2 :=
    ContinuousLinearEquiv.ofBijective Lv
      (LinearMap.ker_eq_bot.mpr hLv_bij.1) (LinearMap.range_eq_top.mpr hLv_bij.2)
  -- Step 3: Strict derivative bound gives `‖f(u, v)‖ ≥ c * ‖v‖` near `(u₀, 0)`!
  have hK_pos : 0 < ‖(Lv_equiv.symm : Euc2 →L[ℝ] Euc2)‖ + 1 := by positivity
  let c : ℝ := 1 / (2 * (‖(Lv_equiv.symm : Euc2 →L[ℝ] Euc2)‖ + 1))
  have hc_pos : 0 < c := by positivity
  have hstrict_nhds := hL_strict.isLittleO.bound hc_pos
  rw [Filter.Eventually, nhds_prod_eq, Filter.mem_prod_iff] at hstrict_nhds
  obtain ⟨s₁, hs₁, s₂, hs₂, hsub⟩ := hstrict_nhds
  obtain ⟨δ₁, hδ₁, hB₁⟩ := Metric.mem_nhds_iff.mp hs₁
  obtain ⟨δ₂, hδ₂, hB₂⟩ := Metric.mem_nhds_iff.mp hs₂
  let δ : ℝ := min (min δ₁ δ₂ / 3) r₀
  have hδ_pos : 0 < δ := lt_min (div_pos (lt_min hδ₁ hδ₂) (by norm_num)) hr₀
  refine ⟨δ, hδ_pos, fun u hu hdu v hv hfv => ?_⟩
  have hdu_r0 : dist u u₀ < r₀ := lt_of_lt_of_le hdu (min_le_right _ _)
  have hdu_d : dist u u₀ < min δ₁ δ₂ / 3 := lt_of_lt_of_le hdu (min_le_left _ _)
  have hv_d : ‖v‖ < min δ₁ δ₂ / 3 := lt_of_lt_of_le hv (min_le_left _ _)
  let z₁ : Euc4 := euc2ProdToEuc4 (u, v)
  let z₂ : Euc4 := euc2ProdToEuc4 (u, 0)
  have hz₁_s₁ : z₁ ∈ s₁ := hB₁ (by
    rw [mem_ball, dist_eq_norm]
    calc ‖z₁ - z₀‖ ≤ ‖u - u₀‖ + ‖v - 0‖ := norm_euc2ProdToEuc4_sub_le u v u₀ 0
      _ = dist u u₀ + ‖v‖ := by rw [dist_eq_norm, sub_zero]
      _ < min δ₁ δ₂ / 3 + min δ₁ δ₂ / 3 := add_lt_add hdu_d hv_d
      _ < δ₁ := by linarith [min_le_left δ₁ δ₂, lt_min hδ₁ hδ₂])
  have hz₂_s₂ : z₂ ∈ s₂ := hB₂ (by
    rw [mem_ball, dist_eq_norm]
    calc ‖z₂ - z₀‖ ≤ ‖u - u₀‖ + ‖(0 : Euc2) - 0‖ := norm_euc2ProdToEuc4_sub_le u 0 u₀ 0
      _ = dist u u₀ := by rw [dist_eq_norm, sub_self, norm_zero, add_zero]
      _ < δ₂ := by linarith [min_le_right δ₁ δ₂, lt_min hδ₁ hδ₂])
  have hbd := hsub (mk_mem_prod hz₁_s₁ hz₂_s₂)
  have hdiff_z : z₁ - z₂ = euc2ProdToEuc4 (0, v) := by
    ext i; fin_cases i <;> simp [z₁, z₂, euc2ProdToEuc4, mkEuc4]
  have hnorm_diff : ‖z₁ - z₂‖ = ‖v‖ := by
    rw [hdiff_z, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    simp [Fin.sum_univ_four, Fin.sum_univ_two, euc2ProdToEuc4, mkEuc4]
  have hLv_eq : L (z₁ - z₂) = Lv v := by
    rw [hL_eq, hdiff_z, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hfz₁ : f z₁ = 0 := hfv
  have hfz₂ : f z₂ = 0 := hf_zero u hu hdu_r0
  change ‖f z₁ - f z₂ - L (z₁ - z₂)‖ ≤ c * ‖z₁ - z₂‖ at hbd
  rw [hfz₁, hfz₂, sub_zero, zero_sub, norm_neg, hLv_eq, hnorm_diff] at hbd
  have hinv_le : ‖v‖ ≤ ‖(Lv_equiv.symm : Euc2 →L[ℝ] Euc2)‖ * ‖Lv v‖ := by
    have hv_eq : v = Lv_equiv.symm (Lv v) := (Lv_equiv.symm_apply_apply v).symm
    conv_lhs => rw [hv_eq]
    exact (Lv_equiv.symm : Euc2 →L[ℝ] Euc2).le_opNorm (Lv v)
  have h2c : ‖(Lv_equiv.symm : Euc2 →L[ℝ] Euc2)‖ * c < 1 / 2 := by
    dsimp [c]
    have : ‖(Lv_equiv.symm : Euc2 →L[ℝ] Euc2)‖ < ‖(Lv_equiv.symm : Euc2 →L[ℝ] Euc2)‖ + 1 := by linarith
    rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hv0 : ‖v‖ ≤ 0 := by
    have h1 : ‖v‖ ≤ (‖(Lv_equiv.symm : Euc2 →L[ℝ] Euc2)‖ * c) * ‖v‖ := by
      calc ‖v‖ ≤ ‖(Lv_equiv.symm : Euc2 →L[ℝ] Euc2)‖ * ‖Lv v‖ := hinv_le
        _ ≤ ‖(Lv_equiv.symm : Euc2 →L[ℝ] Euc2)‖ * (c * ‖v‖) :=
            mul_le_mul_of_nonneg_left hbd (norm_nonneg _)
        _ = (‖(Lv_equiv.symm : Euc2 →L[ℝ] Euc2)‖ * c) * ‖v‖ := by ring
    nlinarith [norm_nonneg v]
  exact norm_eq_zero.mp (le_antisymm hv0 (norm_nonneg v))

set_option maxHeartbeats 2400000 in
/-- Normal-thins `F_patch` via `scaleV4D ρ` so `range F_patch'.framing ∩ T6.baseCarrier = range F_patch'.core`,
while keeping `core`, `discCoreMap4D`, `Injective`, and `Bijective fderiv` identical! -/
theorem s1p2_thin_Fpatch_inter_base
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet)
    (hCol_l : Disjoint (range T6.collar.collarMap ∪ T6.Φ '' T6.L) (T6.Φ '' (dec.h₁ i₁).support))
    {b_F : FramedDiskBoundary M OG.obstacleWExt}
    (F_patch : CInfFramedDisc b_F)
    (hF_inj : Function.Injective F_patch.framing)
    (hF_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (F_patch.extMap (handleToEuc4 p)) ∘ F_patch.extMap) (handleToEuc4 p)))
    (z_patch : ClosedD2 → ℂ)
    (hz_cont : Continuous z_patch)
    (hz_props : ∀ x : ClosedD2,
      z_patch x ∈ ball (0 : ℂ) 1 ∩ (dec.r₃ i₁ i₂).surface.sites.remainingPlane (closedDisk 2) ∧
      F_patch.core x = T6.Φ ((dec.r₃ i₁ i₂).surface.parametrization
        ((dec.r₃ i₁ i₂).surface.sites.planeInclusion (z_patch x)))) :
    ∃ (b_F' : FramedDiskBoundary M OG.obstacleWExt) (F_patch' : CInfFramedDisc b_F'),
      range F_patch'.framing ⊆ range F_patch.framing ∧
      Function.Injective F_patch'.framing ∧
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (F_patch'.extMap (handleToEuc4 p)) ∘ F_patch'.extMap) (handleToEuc4 p))) ∧
      (∀ u : ClosedD2, F_patch'.core u = F_patch.core u) ∧
      (∀ u : Euc2, F_patch'.extMap (euc2ProdToEuc4 (u, 0)) = F_patch.extMap (euc2ProdToEuc4 (u, 0))) ∧
      range F_patch'.framing ∩ T6.baseCarrier = range F_patch'.core := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have : CompactSpace StandardHandle := inferInstance
  have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    ((isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)).isCompact)
  let r₃ := dec.r₃ i₁ i₂
  have hr₃_W : r₃.surface.image ⊆ T6.W := by
    have h1 : r₃.surface.image ⊆ (dec.h₂ i₁ i₂).support :=
      r₃.body.trans (congrArg Tower.support (dec.eq₃ i₁ i₂) ▸ Tower.stage _)
    have h2 : (dec.h₂ i₁ i₂).support ⊆ (dec.h₁ i₁).support :=
      congrArg Tower.support (dec.eq₂ i₁) ▸ Tower.child_subset _ i₂
    have h3 : (dec.h₁ i₁).support ⊆ T6.tower.support :=
      congrArg Tower.support dec.eq₁ ▸ Tower.child_subset _ i₁
    exact ((h1.trans h2).trans h3).trans (subset_union_left.trans T6.base_sub)
  -- Step 1: Compact `K_base_rest` covering `T6.baseCarrier \ T6.Φ '' r₃.surface.image`, disjoint from `range F_patch.core`:
  obtain ⟨K_base_rest, hKbr_cpt, _, hBase_sub_union, hKbr_disj_r3Reg⟩ :=
    routeB07A_baseRest_decomp T6 dec i₁ i₂ hCol_l
  have hCore_in_r3Reg : range F_patch.core ⊆
      T6.Φ '' (r₃.surface.parametrization '' r₃.surface.sites.regularInterior) := by
    rintro _ ⟨x, rfl⟩
    rw [(hz_props x).2]
    have hz := (hz_props x).1
    have hsrc := uniDual_03C2B_rem2_sub_chart r₃.surface.sites hz.2
    exact ⟨_, ⟨_, ⟨(r₃.surface.sites.planeInclusion_mem_interior_iff hsrc).mpr (mem_ball_zero_iff.mp hz.1),
      r₃.surface.sites.planeInclusion_not_mem_axisCircles hsrc⟩, rfl⟩, rfl⟩
  -- Step 2: Open 4D plane-chart `(W_pl, inv_pl, r_norm)` around `K_pl := complexToEuc2CLE_A8 '' range z_patch`:
  let K_pl : Set Euc2 := complexToEuc2CLE_A8 '' range z_patch
  have hKpl_cpt : IsCompact K_pl :=
    (isCompact_range hz_cont).image complexToEuc2CLE_A8.continuous
  have hKpl_src : ∀ u ∈ K_pl, complexToEuc2CLE_A8.symm u ∈ r₃.surface.sites.planeChartSource := by
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    rw [complexToEuc2CLE_A8.symm_apply_apply]
    exact uniDual_03C2B_rem2_sub_chart r₃.surface.sites (hz_props x).1.2
  have hKpl_disk : ∀ u ∈ K_pl, ‖u‖ ≤ 1 := by
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    rw [complexToEuc2CLE_A8_norm]
    exact (mem_ball_zero_iff.mp (hz_props x).1.1).le
  obtain ⟨W_pl, inv_pl, r_norm, hrn_pos, hWpl_o, hFWpl_o, hFpl_cd, hinv_cd, hleft, hright, _, hFpl_surf, hBox⟩ :=
    p1bStep2_framedSurface_planeChart r₃.surface T6.openW T6.smooth T6.injective T6.regular
      hr₃_W hKpl_cpt hKpl_src hKpl_disk
  let F_pl := p1bStep2_planeChartMap r₃.surface T6.Φ
  have hCore_in_FW : range F_patch.core ⊆ F_pl '' W_pl := by
    rintro _ ⟨x, rfl⟩
    refine ⟨euc2ProdToEuc4 (complexToEuc2CLE_A8 (z_patch x), 0),
      hBox _ ⟨_, ⟨x, rfl⟩, rfl⟩ 0 (by simpa using hrn_pos), ?_⟩
    rw [(hz_props x).2]
    dsimp [F_pl, p1bStep2_planeChartMap]
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, complexToEuc2CLE_A8.symm_apply_apply, map_zero]
    rfl
  -- Open neighborhood `U_ok := (F_pl '' W_pl) \ K_base_rest` contains `range F_patch.core`:
  let U_ok : Set M := (F_pl '' W_pl) \ K_base_rest
  have hUok_o : IsOpen U_ok := hFWpl_o.sdiff hKbr_cpt.isClosed
  have hCore_Uok : range F_patch.core ⊆ U_ok := fun y hy =>
    ⟨hCore_in_FW hy, disjoint_right.mp hKbr_disj_r3Reg (hCore_in_r3Reg hy)⟩
  let D2_4 : Set Euc4 := euc2ProdToEuc4 '' (ClosedD2 ×ˢ {(0 : Euc2)})
  have hD2_cpt : IsCompact D2_4 :=
    ((isCompact_closedBall (0 : Euc2) 1).prod isCompact_singleton).image euc2ProdToEuc4CLM.continuous
  have hD2_pre : D2_4 ⊆ F_patch.extMap ⁻¹' U_ok := by
    rintro _ ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩
    have hw0 : w = 0 := hw; subst hw0
    exact hCore_Uok ⟨⟨u, hu⟩, (F_patch.extMap_eq (⟨u, hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩)).symm⟩
  obtain ⟨η₁, hη₁_pos, hη₁_sub⟩ := hD2_cpt.exists_thickening_subset_open
    (hUok_o.preimage F_patch.contMDiff_extMap.continuous) hD2_pre
  -- Step 3: For each `u₀ ∈ ClosedD2`, apply `s1p2_local_slice_zero_implies_v_zero` to `f := euc4SndCLM ∘ inv_pl ∘ F_patch.extMap`!
  let H : Euc4 → Euc4 := inv_pl ∘ F_patch.extMap
  let f : Euc4 → Euc2 := fun z => (euc4ToEuc2Prod (H z)).2
  have hpt_δ : ∀ u₀ : ClosedD2, ∃ δ > 0, ∀ u ∈ ClosedD2, dist u u₀.1 < δ → ∀ v : Euc2, ‖v‖ < δ →
      f (euc2ProdToEuc4 (u, v)) = 0 → v = 0 := by
    intro u₀
    let z₀ : Euc4 := euc2ProdToEuc4 (u₀.1, 0)
    have hz₀_FW : F_patch.extMap z₀ ∈ F_pl '' W_pl :=
      hCore_in_FW ⟨u₀, (F_patch.extMap_eq (u₀, ⟨0, mem_closedBall_self zero_le_one⟩)).symm⟩
    have hH_cd : ContDiffAt ℝ ∞ H z₀ :=
      contMDiffAt_iff_contDiffAt.mp
        ((hinv_cd.contMDiffAt (hFWpl_o.mem_nhds hz₀_FW)).comp z₀ F_patch.contMDiff_extMap.contMDiffAt)
    have hf_cd : ContDiffAt ℝ ∞ f z₀ := euc4SndCLM.contDiff.contDiffAt.comp z₀ hH_cd
    -- Prove `fderiv ℝ H z₀` is bijective (using `inv_pl ∘ F_pl = id` on `W_pl` and `hF_bij`):
    have hH_bij : Function.Bijective (fderiv ℝ H z₀) := by
      let y₀ : M := F_patch.extMap z₀
      let e := chartAt Euc4 y₀
      have hW_mem : inv_pl y₀ ∈ W_pl := by
        rcases hz₀_FW with ⟨q, hq, hEq⟩
        dsimp only [y₀]; rw [← hEq, hleft q hq]; exact hq
      have hFpl_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_pl (inv_pl y₀) :=
        hFpl_cd.contMDiffAt (hWpl_o.mem_nhds hW_mem)
      have hinv_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ inv_pl y₀ :=
        hinv_cd.contMDiffAt (hFWpl_o.mem_nhds hz₀_FW)
      have he_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e y₀ :=
        contMDiffOn_chart.contMDiffAt (e.open_source.mem_nhds (mem_chart_source Euc4 y₀))
      have he_sym_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e.symm (e y₀) :=
        contMDiffOn_chart_symm.contMDiffAt (e.open_target.mem_nhds (e.map_source (mem_chart_source Euc4 y₀)))
      have hinv_at' : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ inv_pl (e.symm (e y₀)) := by
        rwa [e.left_inv (mem_chart_source Euc4 y₀)]
      have hinv_chart_cd : ContDiffAt ℝ ∞ (inv_pl ∘ e.symm) (e y₀) :=
        contMDiffAt_iff_contDiffAt.mp (hinv_at'.comp (e y₀) he_sym_at)
      have hright_y₀ : F_pl (inv_pl y₀) = y₀ := hright y₀ hz₀_FW
      have he_at' : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e (F_pl (inv_pl y₀)) := by
        rwa [hright_y₀]
      have hFpl_chart_cd : ContDiffAt ℝ ∞ (e ∘ F_pl) (inv_pl y₀) :=
        contMDiffAt_iff_contDiffAt.mp (he_at'.comp (inv_pl y₀) hFpl_at)
      have hcomp_id : (inv_pl ∘ e.symm) ∘ (e ∘ F_pl) =ᶠ[𝓝 (inv_pl y₀)] id := by
        filter_upwards [hWpl_o.mem_nhds hW_mem,
          hFpl_at.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds (by rw [hright_y₀]; exact mem_chart_source Euc4 y₀))]
          with q hqW hqSrc
        change inv_pl (e.symm (e (F_pl q))) = q
        rw [e.left_inv hqSrc, hleft q hqW]
      have hinv_fderiv' : HasFDerivAt (inv_pl ∘ e.symm) (fderiv ℝ (inv_pl ∘ e.symm) (e y₀)) (e (F_pl (inv_pl y₀))) := by
        rw [hright_y₀]; exact (hinv_chart_cd.differentiableAt (by simp)).hasFDerivAt
      have hfd_comp := hinv_fderiv'.comp (inv_pl y₀)
        (hFpl_chart_cd.differentiableAt (by simp)).hasFDerivAt
      have hfd_id : fderiv ℝ ((inv_pl ∘ e.symm) ∘ (e ∘ F_pl)) (inv_pl y₀) = ContinuousLinearMap.id ℝ Euc4 := by
        rw [hcomp_id.fderiv_eq]; exact fderiv_id
      have hinv_surj : Function.Surjective (fderiv ℝ (inv_pl ∘ e.symm) (e y₀)) := by
        intro v
        refine ⟨fderiv ℝ (e ∘ F_pl) (inv_pl y₀) v, ?_⟩
        have h1 := congrArg (fun T : Euc4 →L[ℝ] Euc4 => T v) (hfd_comp.fderiv.symm.trans hfd_id)
        simpa [ContinuousLinearMap.comp_apply] using h1
      have hinv_bij : Function.Bijective (fderiv ℝ (inv_pl ∘ e.symm) (e y₀)) :=
        ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr hinv_surj, hinv_surj⟩
      have hE_chart_cd : ContDiffAt ℝ ∞ (e ∘ F_patch.extMap) z₀ :=
        contMDiffAt_iff_contDiffAt.mp (he_at.comp z₀ F_patch.contMDiff_extMap.contMDiffAt)
      have hH_ev : H =ᶠ[𝓝 z₀] (inv_pl ∘ e.symm) ∘ (e ∘ F_patch.extMap) := by
        filter_upwards [F_patch.contMDiff_extMap.continuous.continuousAt.preimage_mem_nhds
          (e.open_source.mem_nhds (mem_chart_source Euc4 y₀))] with q hq
        change inv_pl (F_patch.extMap q) = inv_pl (e.symm (e (F_patch.extMap q)))
        rw [e.left_inv hq]
      rw [hH_ev.fderiv_eq, ((hinv_chart_cd.differentiableAt (by simp)).hasFDerivAt.comp z₀
        (hE_chart_cd.differentiableAt (by simp)).hasFDerivAt).fderiv]
      exact hinv_bij.comp (hF_bij (u₀, ⟨0, mem_closedBall_self zero_le_one⟩))
    have hf_surj : Function.Surjective (fderiv ℝ f z₀) := by
      have hfd := (euc4SndCLM.hasFDerivAt.comp z₀ (hH_cd.differentiableAt (by simp)).hasFDerivAt).fderiv
      change Function.Surjective (fderiv ℝ (euc4SndCLM ∘ H) z₀)
      rw [hfd]
      have hSnd_surj : Function.Surjective (euc4SndCLM : Euc4 → Euc2) := fun v =>
        ⟨euc2ProdToEuc4 (0, v), by simp [euc4SndCLM]⟩
      exact hSnd_surj.comp hH_bij.2
    refine s1p2_local_slice_zero_implies_v_zero u₀.2 hf_cd hf_surj zero_lt_one fun u hu _ => ?_
    let uC : ClosedD2 := ⟨u, hu⟩
    have hEq : F_patch.extMap (euc2ProdToEuc4 (u, 0)) =
        F_pl (euc2ProdToEuc4 (complexToEuc2CLE_A8 (z_patch uC), 0)) := by
      change F_patch.extMap (handleToEuc4 (uC, ⟨0, mem_closedBall_self zero_le_one⟩)) = _
      rw [F_patch.extMap_eq (uC, ⟨0, mem_closedBall_self zero_le_one⟩)]
      change F_patch.core uC = _
      rw [(hz_props uC).2]
      dsimp [F_pl, p1bStep2_planeChartMap]
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, complexToEuc2CLE_A8.symm_apply_apply, map_zero]
      rfl
    have hmemW : euc2ProdToEuc4 (complexToEuc2CLE_A8 (z_patch uC), 0) ∈ W_pl :=
      hBox _ ⟨_, ⟨uC, rfl⟩, rfl⟩ 0 (by simpa using hrn_pos)
    change (euc4ToEuc2Prod (inv_pl (F_patch.extMap (euc2ProdToEuc4 (u, 0))))).2 = 0
    rw [hEq, hleft _ hmemW, euc4ToEuc2Prod_euc2ProdToEuc4]
  choose δ_u hδu_pos hδu_prop using hpt_δ
  obtain ⟨F_cov, hFcov⟩ := (isCompact_closedBall (0 : Euc2) 1).elim_finite_subcover
    (fun u₀ : ClosedD2 => ball u₀.1 (δ_u u₀)) (fun _ => isOpen_ball)
    (fun u hu => mem_iUnion.mpr ⟨⟨u, hu⟩, mem_ball_self (hδu_pos ⟨u, hu⟩)⟩)
  let rads : Finset ℝ := insert (min 1 (η₁ / 2)) (F_cov.image fun u₀ => δ_u u₀ / 2)
  let ρ : ℝ := rads.min' (Finset.insert_nonempty _ _)
  have hρ_pos : 0 < ρ := by
    rw [Finset.lt_min'_iff]; intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact lt_min zero_lt_one (half_pos hη₁_pos)
    · rcases Finset.mem_image.mp hx' with ⟨u₀, _, rfl⟩; exact half_pos (hδu_pos u₀)
  have hρ_le1 : ρ ≤ 1 := (Finset.min'_le rads _ (Finset.mem_insert_self _ _)).trans (min_le_left _ _)
  have hρ_η1 : ρ < η₁ :=
    lt_of_le_of_lt ((Finset.min'_le rads _ (Finset.mem_insert_self _ _)).trans (min_le_right _ _)) (half_lt_self hη₁_pos)
  -- Step 4: Build `F_patch' := F_patch.extMap ∘ scaleV4D ρ`!
  let Eρ : Euc4 → M := F_patch.extMap ∘ scaleV4D ρ
  have hEρ_cd : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Eρ :=
    F_patch.contMDiff_extMap.comp (contDiff_scaleV4D ρ).contMDiff
  let shrinkH (p : StandardHandle) : StandardHandle :=
    (p.1, ⟨ρ • p.2.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg hρ_pos.le]; nlinarith [mem_closedBall_zero_iff.mp p.2.2])⟩)
  have hsh_inj : Injective shrinkH := fun p q hEq => by
    have hp := Prod.mk.inj hEq
    exact Prod.ext hp.1 (Subtype.ext (smul_right_injective Euc2 hρ_pos.ne' (congrArg Subtype.val hp.2)))
  have hsh_eq (p : StandardHandle) : scaleV4D ρ (handleToEuc4 p) = handleToEuc4 (shrinkH p) := by
    unfold scaleV4D handleToEuc4 shrinkH; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hEρ_eq_fr (p : StandardHandle) : Eρ (handleToEuc4 p) = F_patch.framing (shrinkH p) := by
    change F_patch.extMap (scaleV4D ρ (handleToEuc4 p)) = _
    rw [hsh_eq p, F_patch.extMap_eq]
  have hEρ_inj : Injective (fun p : StandardHandle => Eρ (handleToEuc4 p)) := fun p q hEq => by
    change Eρ (handleToEuc4 p) = Eρ (handleToEuc4 q) at hEq
    rw [hEρ_eq_fr p, hEρ_eq_fr q] at hEq
    exact hsh_inj (hF_inj hEq)
  have hEρ_bij (p : StandardHandle) :
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Eρ (handleToEuc4 p)) ∘ Eρ) (handleToEuc4 p)) := by
    have hE_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
        (chartAt Euc4 (F_patch.extMap (scaleV4D ρ (handleToEuc4 p))) ∘ F_patch.extMap)
        (scaleV4D ρ (handleToEuc4 p)) :=
      (contMDiffOn_chart.contMDiffAt ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
        F_patch.contMDiff_extMap.contMDiffAt
    have hch := ((contMDiffAt_iff_contDiffAt.mp hE_at).differentiableAt (by simp)).hasFDerivAt.comp
      (handleToEuc4 p) ((contDiff_scaleV4D ρ).differentiable (by simp) _).hasFDerivAt
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (F_patch.extMap (scaleV4D ρ (handleToEuc4 p))) ∘
      F_patch.extMap) ∘ scaleV4D ρ) (handleToEuc4 p))
    rw [hch.fderiv, hsh_eq p]
    exact (hF_bij (shrinkH p)).comp (scaleV4D_bijective_fderiv hρ_pos.ne' (handleToEuc4 p))
  have hEρ_sub : ∀ p : StandardHandle, Eρ (handleToEuc4 p) ∈ range F_patch.framing := fun p =>
    ⟨shrinkH p, (hEρ_eq_fr p).symm⟩
  let b_F' : FramedDiskBoundary M OG.obstacleWExt :=
    { map := fun p => Eρ (handleToEuc4 p.1)
      isEmbedding := (hEρ_cd.continuous.comp (isEmbedding_handleToEuc4.continuous.comp
        continuous_subtype_val)).isClosedEmbedding (fun p q hEq => Subtype.ext (hEρ_inj hEq)) |>.isEmbedding
      disjoint_obstacle := Set.disjoint_left.mpr fun _ ⟨p, hp⟩ hK =>
        Set.disjoint_left.mp F_patch.disjoint_K (hp ▸ hEρ_sub p.1) hK }
  let F_patch' : CInfFramedDisc b_F' :=
    cinfFramedDisc_of_global_smooth_l4 b_F' Eρ hEρ_cd (fun _ => rfl)
      (Set.disjoint_left.mpr fun _ ⟨z, ⟨p, _, hp⟩, hz⟩ hK => by
        rw [← hz, ← hp] at hK; exact Set.disjoint_left.mp F_patch.disjoint_K (hEρ_sub p) hK)
      (fun p => hEρ_bij p)
  have hcore_pt : ∀ u : Euc2, F_patch'.extMap (euc2ProdToEuc4 (u, 0)) = F_patch.extMap (euc2ProdToEuc4 (u, 0)) := by
    intro u; change F_patch.extMap (scaleV4D ρ (euc2ProdToEuc4 (u, 0))) = _
    congr 1; unfold scaleV4D; rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_zero]
  have hcore_eq : ∀ u : ClosedD2, F_patch'.core u = F_patch.core u := fun u => by
    change F_patch'.framing (u, ⟨0, mem_closedBall_self zero_le_one⟩) =
      F_patch.framing (u, ⟨0, mem_closedBall_self zero_le_one⟩)
    rw [← F_patch'.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩),
      ← F_patch.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)]
    exact hcore_pt u.1
  refine ⟨b_F', F_patch', ?_, hEρ_inj, hEρ_bij, hcore_eq, hcore_pt, ?_⟩
  · rintro _ ⟨p, rfl⟩; exact hEρ_sub p
  · apply Subset.antisymm
    · rintro _ ⟨⟨p, rfl⟩, hyBase⟩
      have hp_Uok : F_patch'.framing p ∈ U_ok := by
        change F_patch.extMap (scaleV4D ρ (handleToEuc4 p)) ∈ U_ok
        refine hη₁_sub (mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (p.1.1, 0), ⟨(p.1.1, 0), ⟨p.1.2, rfl⟩, rfl⟩, ?_⟩)
        rw [dist_eq_norm, show scaleV4D ρ (handleToEuc4 p) = euc2ProdToEuc4 (p.1.1, ρ • p.2.1) by
          unfold scaleV4D handleToEuc4; rw [euc4ToEuc2Prod_euc2ProdToEuc4]]
        have hn := norm_euc2ProdToEuc4_sub_le p.1.1 (ρ • p.2.1) p.1.1 0
        rw [sub_self, norm_zero, zero_add, sub_zero, norm_smul, Real.norm_of_nonneg hρ_pos.le] at hn
        exact lt_of_le_of_lt (hn.trans (by nlinarith [mem_closedBall_zero_iff.mp p.2.2])) hρ_η1
      have hy_r3 : F_patch'.framing p ∈ T6.Φ '' r₃.surface.image :=
        (hBase_sub_union hyBase).resolve_left hp_Uok.2
      have hinv_inW : inv_pl (F_patch'.framing p) ∈ W_pl := by
        rcases hp_Uok.1 with ⟨q, hqW, hEq⟩
        rw [← hEq, hleft q hqW]; exact hqW
      have hf0 : f (euc2ProdToEuc4 (p.1.1, ρ • p.2.1)) = 0 := by
        have hEq1 : F_patch.extMap (euc2ProdToEuc4 (p.1.1, ρ • p.2.1)) = F_patch'.framing p := by
          change F_patch.extMap (euc2ProdToEuc4 (p.1.1, ρ • p.2.1)) =
            F_patch.extMap (scaleV4D ρ (handleToEuc4 p))
          exact congrArg F_patch.extMap (by unfold scaleV4D handleToEuc4; rw [euc4ToEuc2Prod_euc2ProdToEuc4])
        change (euc4ToEuc2Prod (inv_pl (F_patch.extMap (euc2ProdToEuc4 (p.1.1, ρ • p.2.1))))).2 = 0
        rw [hEq1]
        exact (hFpl_surf _ hinv_inW (by rwa [hright _ hp_Uok.1])).1
      obtain ⟨u₀, hu₀F, hp_ball⟩ := mem_iUnion₂.mp (hFcov p.1.2)
      have hρ_du : ρ < δ_u u₀ :=
        lt_of_le_of_lt (Finset.min'_le rads _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hu₀F)))
          (half_lt_self (hδu_pos u₀))
      have hnorm_rv : ‖ρ • p.2.1‖ < δ_u u₀ := by
        rw [norm_smul, Real.norm_of_nonneg hρ_pos.le]
        exact lt_of_le_of_lt (by nlinarith [mem_closedBall_zero_iff.mp p.2.2]) hρ_du
      have hrv0 : ρ • p.2.1 = 0 := hδu_prop u₀ p.1.1 p.1.2 hp_ball (ρ • p.2.1) hnorm_rv hf0
      have hv0 : p.2.1 = 0 := (smul_eq_zero.mp hrv0).resolve_left hρ_pos.ne'
      refine ⟨p.1, ?_⟩
      change F_patch'.framing (p.1, ⟨0, mem_closedBall_self zero_le_one⟩) = F_patch'.framing p
      congr 1; exact Prod.ext rfl (Subtype.ext hv0.symm)
    · rintro _ ⟨u, rfl⟩
      refine ⟨F_patch'.range_core_subset ⟨u, rfl⟩, ?_⟩
      rw [hcore_eq u]
      have hy := hCore_in_r3Reg ⟨u, rfl⟩
      rcases hy with ⟨_, ⟨x, hx, rfl⟩, hEq⟩
      rw [← hEq]
      exact Or.inl ⟨_, Or.inl (by
        have h1 : r₃.surface.image ⊆ (dec.h₂ i₁ i₂).support :=
          r₃.body.trans (congrArg Tower.support (dec.eq₃ i₁ i₂) ▸ Tower.stage _)
        have h2 : (dec.h₂ i₁ i₂).support ⊆ (dec.h₁ i₁).support :=
          congrArg Tower.support (dec.eq₂ i₁) ▸ Tower.child_subset _ i₂
        have h3 : (dec.h₁ i₁).support ⊆ T6.tower.support :=
          congrArg Tower.support dec.eq₁ ▸ Tower.child_subset _ i₁
        exact h3 (h2 (h1 ⟨x, hx.1.1, rfl⟩))), rfl⟩

/-- Per-handle thinned patch + thinned height-3 exterior dual + base-clean `V_ext'` + guard ball `r_g`
and safe point `x_safe`, feeding both `cdxUltra3A_slide_preserving_annuli` and `UniDrv_M2_04C2`! -/
structure S1P2ThinnedHandleData
    {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
    {S0 : P1BStep3Stage0Data C1} {P0 : P1BStep3Prop181Step0Data C1 S0}
    (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0)
    (Z_Sclean : Set M)
    (h : P181S3PlusHdl P1.T6₁ P1.dec₁) where
  b_F' : FramedDiskBoundary M OG.obstacleWExt
  F_patch' : CInfFramedDisc b_F'
  hF'_sub : range F_patch'.framing ⊆ range (P1.F_patch h).framing
  hF'_inj : Function.Injective F_patch'.framing
  hF'_bij : ∀ p : StandardHandle, Function.Bijective
    (fderiv ℝ (chartAt Euc4 (F_patch'.extMap (handleToEuc4 p)) ∘ F_patch'.extMap) (handleToEuc4 p))
  hF'_core : ∀ u : ClosedD2, F_patch'.core u = (P1.F_patch h).core u
  hF'_coreMap : ∀ u : Euc2, F_patch'.extMap (euc2ProdToEuc4 (u, 0)) = (P1.F_patch h).extMap (euc2ProdToEuc4 (u, 0))
  hF'_inter_base : range F_patch'.framing ∩ (P1.T6₁ h.1).baseCarrier = range F_patch'.core
  b_ext : FramedDiskBoundary M OG.obstacleWExt
  T_ext3 : SmoothModelGrope4D b_ext 3
  D_ext : SmoothCap4D b_ext
  V_ext' : Set M
  hT3_sub_UA1 : T_ext3.carrier ⊆ P1.U_A1 h
  hD_sub_orig : range D_ext.disc.framing ⊆ range (P1.D_pos3 h).disc.framing
  hD_inj : Set.InjOn D_ext.disc.framing univ
  hT3_inter_D : T_ext3.bodyCarrier ∩ range D_ext.disc.framing = range b_ext.map
  hT3_open_disj_D : Disjoint T_ext3.openCapsCarrier (range D_ext.disc.framing)
  hD_disj_Sclean : Disjoint (range D_ext.disc.framing) Z_Sclean
  hD_core : ∀ u : ClosedD2, D_ext.disc.core u = (P1.D_pos3 h).disc.core u
  hD_cm : discCoreMap4D D_ext.disc = discCoreMap4D (P1.D_pos3 h).disc
  hVext'_open : IsOpen V_ext'
  hVext'_sub : V_ext' ⊆ P1.V_ext h
  hD_sub_Vext' : range D_ext.disc.framing ⊆ V_ext'
  hVext'_inter_base : V_ext' ∩ (P1.T6₁ h.1).baseCarrier ⊆ range F_patch'.core
  r_g : ℝ
  hrg_pos : 0 < r_g
  hBg_sub : closedBall (P1.z_patch h ⟨P1.u₀ h, ball_subset_closedBall (P1.hu₀_open h)⟩) r_g ⊆
    ball (0 : ℂ) 1 ∩ ((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.sites.remainingPlane (closedDisk 2)
  hD_r3_in_Bg : range D_ext.disc.framing ∩ (P1.T6₁ h.1).Φ '' ((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.image ⊆
    (P1.T6₁ h.1).Φ '' (((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.parametrization ''
      (((P1.dec₁ h.1).r₃ h.2.1 h.2.2.1).surface.sites.planeInclusion ''
        ball (P1.z_patch h ⟨P1.u₀ h, ball_subset_closedBall (P1.hu₀_open h)⟩) r_g))
  x_safe : Euc2
  hxsafe_open : x_safe ∈ OpenD2
  hxsafe_nBg : P1.z_patch h ⟨x_safe, ball_subset_closedBall hxsafe_open⟩ ∉
    closedBall (P1.z_patch h ⟨P1.u₀ h, ball_subset_closedBall (P1.hu₀_open h)⟩) r_g

set_option maxHeartbeats 2400000 in
/-- Builds `S1P2ThinnedHandleData` unconditionally on any handle `h`! -/
theorem s1p2_build_thinned_handle_data
    {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
    {S0 : P1BStep3Stage0Data C1} {P0 : P1BStep3Prop181Step0Data C1 S0}
    (hCol : P1BStep3CollarAndLShrunk C1)
    (P1 : P1BStep3P181S3_Step1Piece1RichData C1 S0 P0)
    {Z_Sclean : Set M} (hZS_cl : IsClosed Z_Sclean)
    (h : P181S3PlusHdl P1.T6₁ P1.dec₁)
    (hD_disj_ZS : Disjoint (range (P1.D_pos3 h).disc.core) Z_Sclean) :
    Nonempty (S1P2ThinnedHandleData P1 Z_Sclean h) := by
  let T6 := P1.T6₁ h.1
  let dec := P1.dec₁ h.1
  let i₁ := h.2.1
  let i₂ := h.2.2.1
  let r₃ := dec.r₃ i₁ i₂
  have hCol_l : Disjoint (range T6.collar.collarMap ∪ T6.Φ '' T6.L) (T6.Φ '' (dec.h₁ i₁).support) := by
    have hCL_sub : range T6.collar.collarMap ∪ T6.Φ '' T6.L ⊆
        range (C1.T6 h.1).collar.collarMap ∪ (C1.T6 h.1).Φ '' (C1.T6 h.1).L :=
      union_subset (P1.hCol_eq h.1 ▸ subset_union_left) ((P1.hL_img_sub h.1).trans subset_union_right)
    refine Disjoint.mono hCL_sub (P1.h1_sub h.1 i₁) (Disjoint.union_right (hCol h.1 (S0.dec h.1) _) ?_)
    refine (P0.U_clean_disj_r1_L_col h.1 (P1.hr1_eq h.1 ▸ i₁)).symm.mono ?_ subset_closure
    rintro x (hxC | hxL); exact Or.inr hxC; exact Or.inl (image_mono subset_union_right hxL)
  -- Step 1: Thin `F_patch h` so `range F_patch'.framing ∩ T6.baseCarrier = range F_patch'.core`:
  obtain ⟨b_F', F_patch', hF'_sub, hF'_inj, hF'_bij, hF'_core, hF'_cm, hF'_base⟩ :=
    s1p2_thin_Fpatch_inter_base T6 dec i₁ i₂ hCol_l (P1.F_patch h)
      (P1.hF_inj h) (P1.hF_bij h) (P1.z_patch h) (P1.hz_cont h) (P1.hz_props h)
  -- Step 2: Guard ball `closedBall z_guard r_g` around `z_patch h u₀` + `x_safe ∈ OpenD2` outside it!
  let u₀C : ClosedD2 := ⟨P1.u₀ h, ball_subset_closedBall (P1.hu₀_open h)⟩
  let z_g : ℂ := P1.z_patch h u₀C
  have hzg_rem : z_g ∈ ball (0 : ℂ) 1 ∩ r₃.surface.sites.remainingPlane (closedDisk 2) := (P1.hz_props h u₀C).1
  have hOpenD2_inf : (OpenD2 : Set Euc2).Infinite := by
    have hsub : (fun t : ℝ => WithLp.toLp 2 ![t, (0 : ℝ)]) '' Ioo (0 : ℝ) 1 ⊆ OpenD2 := by
      rintro _ ⟨t, ht, rfl⟩
      rw [mem_ball_zero_iff, EuclideanSpace.norm_eq]
      simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Real.sqrt_sq ht.1.le]
      exact ht.2
    exact ((Ioo_infinite zero_lt_one).image fun _ _ _ _ hEq => by
      simpa using congrArg (fun u : Euc2 => u 0) hEq).mono hsub
  obtain ⟨x_safe, hxsafe_open, hxsafe_ne⟩ := hOpenD2_inf.exists_notMem_finite (finite_singleton (P1.u₀ h))
  let x_safeC : ClosedD2 := ⟨x_safe, ball_subset_closedBall hxsafe_open⟩
  have hzs_ne_zg : P1.z_patch h x_safeC ≠ z_g := fun hEq =>
    hxsafe_ne (congrArg Subtype.val (P1.hz_inj h hEq))
  have hOrem2 : IsOpen (ball (0 : ℂ) 1 ∩ r₃.surface.sites.remainingPlane (closedDisk 2)) :=
    isOpen_ball.inter (uniDual_03C2B_isOpen_rem2 r₃.surface.sites)
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp hOrem2 z_g hzg_rem
  let r_g : ℝ := min (r₁ / 2) (dist (P1.z_patch h x_safeC) z_g / 2)
  have hrg_pos : 0 < r_g := lt_min (half_pos hr₁_pos) (half_pos (dist_pos.mpr hzs_ne_zg))
  have hBg_sub : closedBall z_g r_g ⊆ ball (0 : ℂ) 1 ∩ r₃.surface.sites.remainingPlane (closedDisk 2) :=
    (closedBall_subset_ball (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₁_pos))).trans hr₁_sub
  have hxsafe_nBg : P1.z_patch h x_safeC ∉ closedBall z_g r_g := fun hmem => by
    have hd : dist (P1.z_patch h x_safeC) z_g ≤ r_g := mem_closedBall.mp hmem
    have h2 : r_g ≤ dist (P1.z_patch h x_safeC) z_g / 2 := min_le_right _ _
    linarith [dist_pos.mpr hzs_ne_zg]
  -- Step 3: Thin `(F_pos3 h, D_pos3 h)` off `Z_Sclean` AND into `V_ext' ∩ K_r3_remᶜ`!
  obtain ⟨b₁, T₁, D₁, hT1_sub, hD1_sub, hD1_inj, hT1_inter, hT1_open, hD1_ZS, hD1_cm, hD1_core⟩ :=
    cdxUltra3A_thin_exterior_dual (P1.F_pos3 h) (P1.D_pos3 h) (P1.hDpos3_inj h)
      (P1.hFpos3_inter_D h) (P1.hFpos3_open_disj_D h) hZS_cl hD_disj_ZS
  let O_box : Set M := F_patch'.extMap '' {z : Euc4 | (euc4ToEuc2Prod z).1 ∈ OpenD2 ∧ (euc4ToEuc2Prod z).2 ∈ OpenD2}
  have hObox_o : IsOpen O_box := s1p2_isOpen_extMap_openBox F_patch' hF'_bij
  have hObox_sub_fr : O_box ⊆ range F_patch'.framing := by
    rintro _ ⟨z, ⟨hz1, hz2⟩, rfl⟩
    let p : StandardHandle :=
      (⟨(euc4ToEuc2Prod z).1, ball_subset_closedBall hz1⟩,
       ⟨(euc4ToEuc2Prod z).2, ball_subset_closedBall hz2⟩)
    exact ⟨p, by rw [← F_patch'.extMap_eq p]; unfold handleToEuc4 p; rw [euc2ProdToEuc4_euc4ToEuc2Prod]⟩
  let V_ext' : Set M := (P1.V_ext h \ T6.baseCarrier) ∪ (P1.V_ext h ∩ O_box)
  have hVext'_o : IsOpen V_ext' :=
    ((P1.hVext_open h).sdiff (p1bStep3_t6_baseCarrier_isCompact T6).isClosed).union
      ((P1.hVext_open h).inter hObox_o)
  have hVext'_sub : V_ext' ⊆ P1.V_ext h := union_subset sdiff_subset inter_subset_left
  have hVext'_base : V_ext' ∩ T6.baseCarrier ⊆ range F_patch'.core := by
    rintro y ⟨hV | hO, hyB⟩
    · exact (hV.2 hyB).elim
    · exact hF'_base ▸ ⟨hObox_sub_fr hO.2, hyB⟩
  -- Also exclude `r₃.surface \ planeInclusion '' ball z_g r_g`:
  have hBg_src : ball z_g r_g ⊆ r₃.surface.sites.planeChartSource := fun z hz =>
    uniDual_03C2B_rem2_sub_chart r₃.surface.sites (hBg_sub (ball_subset_closedBall hz)).2
  have hUb_o : IsOpen (r₃.surface.sites.planeInclusion '' ball z_g r_g) :=
    (r₃.surface.sites.diffeoOn_planeInclusion.mono hBg_src).image isOpen_ball
  have hr₃_W : r₃.surface.image ⊆ T6.W := (P1.env_r3 h).hr₃_W
  let K_r3rem : Set M := T6.Φ '' (r₃.surface.parametrization ''
    (r₃.surface.sites.surface \ r₃.surface.sites.planeInclusion '' ball z_g r_g))
  have hKr3_cl : IsClosed K_r3rem :=
    ((r₃.surface.sites.isCompact_surface.diff hUb_o).image_of_continuousOn
      (r₃.surface.continuousOn_parametrization.mono sdiff_subset)).image_of_continuousOn
      (T6.smooth.continuousOn.mono ((image_mono sdiff_subset).trans hr₃_W)) |>.isClosed
  let V_tgt : Set M := V_ext' \ K_r3rem
  have hVtgt_o : IsOpen V_tgt := hVext'_o.sdiff hKr3_cl
  have hD1_core_Vtgt : range D₁.disc.core ⊆ V_tgt := by
    rintro _ ⟨x, rfl⟩
    rw [hD1_core x]
    have hxV : (P1.D_pos3 h).disc.core x ∈ P1.V_ext h :=
      P1.hDpos3_sub_Vext h ((P1.D_pos3 h).disc.range_core_subset ⟨x, rfl⟩)
    refine ⟨?_, ?_⟩
    · by_cases hxB : (P1.D_pos3 h).disc.core x ∈ T6.baseCarrier
      · right
        have hx0 := P1.hDpos3_core_inter_base h x hxB
        rw [hx0, P1.hDpos3_hit0 h, ← hF'_cm (P1.u₀ h)] at hxV ⊢
        refine ⟨hxV, euc2ProdToEuc4 (P1.u₀ h, 0), ?_, rfl⟩
        change (euc4ToEuc2Prod (euc2ProdToEuc4 (P1.u₀ h, 0))).1 ∈ OpenD2 ∧
          (euc4ToEuc2Prod (euc2ProdToEuc4 (P1.u₀ h, 0))).2 ∈ OpenD2
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        exact ⟨P1.hu₀_open h, mem_ball_self zero_lt_one⟩
      · exact Or.inl ⟨hxV, hxB⟩
    · rintro ⟨_, ⟨a, ⟨ha_s, ha_nb⟩, rfl⟩, hEq⟩
      have hxB : (P1.D_pos3 h).disc.core x ∈ T6.baseCarrier := by
        rw [← hEq]
        have h1 : r₃.surface.image ⊆ (dec.h₂ i₁ i₂).support :=
          r₃.body.trans (congrArg Tower.support (dec.eq₃ i₁ i₂) ▸ Tower.stage _)
        have h2 : (dec.h₂ i₁ i₂).support ⊆ (dec.h₁ i₁).support :=
          congrArg Tower.support (dec.eq₂ i₁) ▸ Tower.child_subset _ i₂
        have h3 : (dec.h₁ i₁).support ⊆ T6.tower.support :=
          congrArg Tower.support dec.eq₁ ▸ Tower.child_subset _ i₁
        exact Or.inl ⟨_, Or.inl (h3 (h2 (h1 ⟨a, ha_s, rfl⟩))), rfl⟩
      have hx0 := P1.hDpos3_core_inter_base h x hxB
      have hpt : (P1.D_pos3 h).disc.core x = T6.Φ (r₃.surface.parametrization (r₃.surface.sites.planeInclusion z_g)) := by
        rw [hx0, P1.hDpos3_hit0 h]
        have hEq0 : (P1.F_patch h).extMap (euc2ProdToEuc4 (P1.u₀ h, 0)) = (P1.F_patch h).core u₀C :=
          (P1.F_patch h).extMap_eq (u₀C, ⟨0, mem_closedBall_self zero_le_one⟩)
        rw [hEq0]; exact (P1.hz_props h u₀C).2
      have hzg_s : r₃.surface.sites.planeInclusion z_g ∈ r₃.surface.sites.surface :=
        (r₃.surface.sites.planeInclusion_mem_surface_iff (hBg_src (mem_ball_self hrg_pos))).mpr
          (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp hzg_rem.1).le)
      have ha_eq := r₃.surface.embeddingOn_parametrization.injOn ha_s hzg_s
        (T6.injective (hr₃_W ⟨a, ha_s, rfl⟩) (hr₃_W ⟨_, hzg_s, rfl⟩) (hEq.trans hpt))
      exact ha_nb ⟨z_g, mem_ball_self hrg_pos, ha_eq.symm⟩
  obtain ⟨b₂, T₂, D₂, hD2_inj, hT2_inter, hT2_open, hT2_sub, hD2_sub, hD2_Vtgt, hD2_cm, hD2_core⟩ :=
    cdxS2P2_thin_linked_dual T₁ D₁ (injOn_univ.mp hD1_inj) hT1_inter hT1_open hVtgt_o hD1_core_Vtgt
  refine ⟨{
    b_F' := b_F', F_patch' := F_patch', hF'_sub := hF'_sub, hF'_inj := hF'_inj, hF'_bij := hF'_bij
    hF'_core := hF'_core, hF'_coreMap := hF'_cm, hF'_inter_base := hF'_base
    b_ext := b₂, T_ext3 := T₂, D_ext := D₂, V_ext' := V_ext'
    hT3_sub_UA1 := (hT2_sub.trans hT1_sub).trans (P1.hFpos3_sub h)
    hD_sub_orig := hD2_sub.trans hD1_sub
    hD_inj := hD2_inj.injOn
    hT3_inter_D := hT2_inter, hT3_open_disj_D := hT2_open
    hD_disj_Sclean := hD1_ZS.mono_left hD2_sub
    hD_core := fun u => (hD2_core u).trans (hD1_core u)
    hD_cm := hD2_cm.trans hD1_cm
    hVext'_open := hVext'_o, hVext'_sub := hVext'_sub
    hD_sub_Vext' := hD2_Vtgt.trans sdiff_subset
    hVext'_inter_base := hVext'_base
    r_g := r_g, hrg_pos := hrg_pos, hBg_sub := hBg_sub
    hD_r3_in_Bg := by
      rintro y ⟨hyD, ⟨_, ⟨a, ha_s, rfl⟩, rfl⟩⟩
      by_contra hnot
      exact (hD2_Vtgt hyD).2 ⟨_, ⟨a, ⟨ha_s, fun ha_b => hnot ⟨_, ⟨a, ha_b, rfl⟩, rfl⟩⟩, rfl⟩, rfl⟩
    x_safe := x_safe, hxsafe_open := hxsafe_open, hxsafe_nBg := hxsafe_nBg }⟩

end ThinPatchAndDual

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.s1p2_isOpen_extMap_openBox
#print axioms Poincare4DModern.Core.s1p2_thin_Fpatch_inter_base
#print axioms Poincare4DModern.Core.s1p2_build_thinned_handle_data
