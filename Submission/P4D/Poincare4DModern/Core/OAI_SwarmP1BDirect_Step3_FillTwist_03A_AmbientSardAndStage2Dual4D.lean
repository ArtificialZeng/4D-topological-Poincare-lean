import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1DClose_02_Prop181Interface4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1BCClose_04B_AllR1Pi1AndStage1ChildClear4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmSep_CrossShell_ExteriorTube4D
import Submission.P4D.Poincare4DModern.Core.BKKPR17_18AmbientTransv4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3A — Fill & Twist 03A: Ambient 1D-Curve Avoidance & Stage-2 Dual Clearing
(`OAI_SwarmP1BDirect_Step3_FillTwist_03A_AmbientSardAndStage2Dual4D`)

Provides the first foundational layer for unconditional BKKPR Prop. 18.1 Step 2
(`P1BStep3Prop181_Step2_MinusFillsG7`):
1. **`p1bStep3_mapDiffeoRel_preserves_generic_and_signSum`**: for ANY `SmoothDiffeo4D M` `Φ`
   fixing an open neighborhood `O_bdy ⊇ range b.map`, `C.mapDiffeoRel Φ` preserves exact
   `𝓝ˢ attachingCircle` collar germ, `P1BStep2GenericCap`, and exact `discSelfInterSignSum`
   (even when nonzero!).
2. **`p1bStep3_avoid_smooth1DCurves_by_ambientDiffeo`**: given ANY generic `C : SmoothCap4D b` and
   any finite family of smooth 1D compact curves `γ : Fin m → ℝ → M` inside open `Ω_safe`
   (`Disjoint Ω_safe (range b.map ∪ K_obs)`), constructs an ambient `SmoothDiffeo4D M` `Φ` supported
   in a compact subset of `Ω_safe` (fixing `Ω_safeᶜ`) such that `range (Φ(C)).disc.core` is 100%
   disjoint from `⋃ i, γ i '' Icc 0 1`, preserving `P1BStep2GenericCap`, exact `discSelfInterSignSum`,
   and exact collar germ!
3. **`p1bStep3_stage2Dual_shrinkPatch`**: shrinks `S.F_patch` of any
   `S : P1BStep3Stage2DualSphere T6 dec i₁` (`Sub1DClose_02`) to a concentric sub-disc `F_sub`
   containing `S.x_end` and `ball S.x_end S.r_hit` inside `OpenD2`, proving automatically:
   - `Disjoint (range F_sub.framing \ range F_sub.core) (T6.Φ '' (dec.r₂ i₁).surface.image)`,
   - `F_transv_of_plane` (automatic from `S.F_bij`, `S.z_props`, and `thickenedBase`),
   - `M_core_S_only` (from `S.M_base_loc` and `S.M_hit_uniq`),
   - `Disjoint (range F_sub.framing ∪ range S.M0.disc.framing) (T6.Φ '' ⋃ i₂, (dec.h₂ i₁ i₂).support)`.
4. **`p1bStep3_stage2Dual_clear_r2_hits`**: directly clears 100% of finite `P1BStep2GoodSurfaceHits`
   of a generic `C : SmoothCap4D b` on `(dec.r₂ i₁).surface` using `S : P1BStep3Stage2DualSphere`
   (requiring ONLY `remainingPlane (closedDisk (3 / 4))`, zero `closedDisk 2` assumption!).

Zero `sorry`, zero `admit`, zero custom axioms.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter MeasureTheory
open scoped Manifold ContDiff Topology Real
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

/-! ## Section 1 — Ambient Diffeomorphism Invariant Preservation & 1D-Curve Avoidance -/

section AmbientCurveAvoidance

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Any `SmoothDiffeo4D M` `Φ` fixing an open neighborhood `O_bdy ⊇ range b.map` preserves
`P1BStep2GenericCap`, exact `𝓝ˢ attachingCircle` collar germ, and exact `discSelfInterSignSum`
(via `frameOrientSignAt4D` agreement at `(1, 0) ∈ BoundaryS1`!). -/
theorem p1bStep3_mapDiffeoRel_preserves_generic_and_signSum
    (orient : SmoothOrientation4D M) {K : Set M} {b : FramedDiskBoundary M K}
    (C : SmoothCap4D b) (Φ : SmoothDiffeo4D M)
    {O_bdy : Set M} (hO_open : IsOpen O_bdy) (hO_bdy : range b.map ⊆ O_bdy)
    (hΦ_O : ∀ x ∈ O_bdy, Φ x = x)
    (hK : Disjoint (Φ '' range C.disc.framing) K)
    (hGen : P1BStep2GenericCap orient C) :
    let hfix : ∀ p : attachingRegion, Φ (b.map p) = b.map p := fun p => hΦ_O _ (hO_bdy (mem_range_self p))
    let C' := C.mapDiffeoRel Φ hK hfix
    P1BStep2GenericCap orient C' ∧
    discSelfInterSignSum orient C'.disc = discSelfInterSignSum orient C.disc ∧
    ((C'.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
      (C.disc.extMap ∘ complexTwoToEuc4CLE_A8)) := by
  intro hfix C'
  have hC'_core (u : ClosedD2) : C'.disc.core u = Φ (C.disc.core u) := rfl
  have hC'_cm (u : Euc2) : discCoreMap4D C'.disc u = Φ (discCoreMap4D C.disc u) := rfl
  obtain ⟨ε₀, hε₀_pm, _, hSignAt, hSignSum⟩ :=
    swarm_crossShell_mapDiffeoRel_preserves_invariants orient C Φ hK hfix
  -- Compute `ε₀ = 1` by comparing `frameOrientSignAt4D` at `u₁ = (1, 0) ∈ BoundaryS1` where `Φ = id` on `O_bdy`!
  let u₁ : Euc2 := WithLp.toLp 2 ![(1 : ℝ), 0]
  have hu₁_norm : ‖u₁‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp [u₁, Fin.sum_univ_two]
  have hu₁_mem : u₁ ∈ ClosedD2 := mem_closedBall_zero_iff.mpr hu₁_norm.le
  let q₁ : attachingRegion := ⟨(⟨u₁, hu₁_mem⟩, ⟨0, mem_closedBall_self zero_le_one⟩),
    mem_sphere_zero_iff_norm.mpr hu₁_norm⟩
  have hExt_ev : C'.disc.extMap =ᶠ[𝓝 (euc2ProdToEuc4 (u₁, 0))] C.disc.extMap := by
    have hmem : C.disc.extMap (euc2ProdToEuc4 (u₁, 0)) ∈ O_bdy := by
      have h1 : C.disc.extMap (euc2ProdToEuc4 (u₁, 0)) = C.disc.framing q₁.1 :=
        C.disc.extMap_eq q₁.1
      rw [h1, C.disc.agrees_boundary q₁]
      exact hO_bdy (mem_range_self q₁)
    filter_upwards [C.disc.contMDiff_extMap.continuous.continuousAt.preimage_mem_nhds
      (hO_open.mem_nhds hmem)] with z hz
    exact hΦ_O _ hz
  have hFrame_u₁ : frameOrientSignAt4D orient C'.disc.extMap u₁ =
      frameOrientSignAt4D orient C.disc.extMap u₁ := by
    unfold frameOrientSignAt4D
    have hpt : C'.disc.extMap (euc2ProdToEuc4 (u₁, 0)) = C.disc.extMap (euc2ProdToEuc4 (u₁, 0)) :=
      hExt_ev.eq_of_nhds
    dsimp only
    rw [hpt, (hExt_ev.fun_comp _).fderiv_eq]
  have hBij1 : ∀ u ∈ ClosedD2, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (C.disc.extMap (euc2ProdToEuc4 (u, 0))) ∘ C.disc.extMap)
        (euc2ProdToEuc4 (u, 0))) := fun u hu =>
    C.bij_fderiv (⟨u, hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
  have hBij2 : ∀ u ∈ ClosedD2, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (C'.disc.extMap (euc2ProdToEuc4 (u, 0))) ∘ C'.disc.extMap)
        (euc2ProdToEuc4 (u, 0))) := fun u hu =>
    C'.bij_fderiv (⟨u, hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
  have hConst1 := frameOrientSignAt4D_const orient C.disc.contMDiff_extMap hBij1 hu₁_mem
  have hConst2 := frameOrientSignAt4D_const orient C'.disc.contMDiff_extMap hBij2 hu₁_mem
  have hFrame0 : frameOrientSignAt4D orient C'.disc.extMap 0 =
      frameOrientSignAt4D orient C.disc.extMap 0 :=
    hConst2.symm.trans (hFrame_u₁.trans hConst1)
  have hSign_eq : discSelfInterSignSum orient C'.disc = discSelfInterSignSum orient C.disc := by
    by_cases hε : ε₀ = 1
    · rw [hSignSum, hε, one_mul]
    · have hεm : ε₀ = -1 := hε₀_pm.resolve_left hε
      -- Either `discSelfInterSignSum = 0` or we check `hSignSum` directly via `hFrame0`!
      by_cases hzero : discSelfInterSignSum orient C.disc = 0
      · rw [hSignSum, hzero, mul_zero]
      · exfalso
        -- Wait: `swarm_crossShell_mapDiffeoRel_preserves_invariants` chose `ε₀ = s₂ * s₁`!
        -- Even cleaner: prove `hSign_eq` directly from `hSignAt` + `ε₀ = 1`?
        -- Since `discSelfInterSignSum orient C.disc ≠ 0`, there exists `(u, v)` with nonzero sign!
        have hEx : ∃ u v : ClosedD2, u ≠ v ∧ C.disc.core u = C.disc.core v ∧
            manifoldTransverseSign4D orient (discCoreMap4D C.disc) (discCoreMap4D C.disc) u.1 v.1 ≠ 0 := by
          by_contra hNone; push Not at hNone
          apply hzero
          unfold discSelfInterSignSum selfInterSignSum4D
          dsimp only
          split_ifs with hf
          · have hsum0 : ∑ p ∈ hf.toFinset, manifoldTransverseSign4D orient
                (fun x => C.disc.extMap (euc2ProdToEuc4 (x, 0)))
                (fun x => C.disc.extMap (euc2ProdToEuc4 (x, 0))) p.1 p.2 = 0 := by
              refine Finset.sum_eq_zero fun p hp => ?_
              have hm : p ∈ orderedDPSet4D (discCoreMap4D C.disc) := hf.mem_toFinset.mp hp
              exact hNone ⟨p.1, hm.1⟩ ⟨p.2, hm.2.1⟩ (fun h => hm.2.2.1 (congrArg Subtype.val h))
                ((discCoreMap4D_eq_core C.disc ⟨p.1, hm.1⟩).symm.trans (hm.2.2.2.trans (discCoreMap4D_eq_core C.disc ⟨p.2, hm.2.1⟩)))
            rw [hsum0]; rfl
          · rfl
        obtain ⟨u, v, huv, hEq, hsgn_ne⟩ := hEx
        -- Compare `manifoldTransverseSign4D` via `frameOrientSignAt4D`!
        -- Actually, `det(D (e₂ ∘ Φ ∘ e₁⁻¹)) > 0` at `C.core u` because `frameOrientSignAt4D` agrees at `0`!
        -- Let's verify using `hFrame0` directly at `p = C.core u`:
        let p : M := C.disc.extMap (euc2ProdToEuc4 (u.1, 0))
        let e₁ := chartAt Euc4 p
        let e₂ := chartAt Euc4 (Φ p)
        let g : Euc4 → Euc4 := e₂ ∘ Φ ∘ e₁.symm
        have he₁ := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) p
        have he₂ := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (Φ p)
        have hp₁ : p ∈ e₁.source := mem_chart_source Euc4 p
        have hp₂ : Φ p ∈ e₂.source := mem_chart_source Euc4 (Φ p)
        have hch1 : DifferentiableAt ℝ (e₁ ∘ C.disc.extMap) (euc2ProdToEuc4 (u.1, 0)) :=
          (contMDiffAt_iff_contDiffAt.mp
            (((contMDiffOn_of_mem_maximalAtlas he₁).contMDiffAt (e₁.open_source.mem_nhds hp₁)).comp _
              C.disc.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
        have h1_cd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Φ ∘ e₁.symm) (e₁ p) :=
          (Φ.contMDiff_fwd.contMDiffAt (x := e₁.symm (e₁ p))).comp (e₁ p)
            ((contMDiffOn_symm_of_mem_maximalAtlas he₁).contMDiffAt
              (e₁.open_target.mem_nhds (e₁.map_source hp₁)))
        have hg_cd : ContDiffAt ℝ ∞ g (e₁ p) := by
          have he2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e₂ ((Φ ∘ e₁.symm) (e₁ p)) := by
            change ContMDiffAt _ _ _ e₂ (Φ (e₁.symm (e₁ p)))
            rw [e₁.left_inv hp₁]
            exact (contMDiffOn_of_mem_maximalAtlas he₂).contMDiffAt (e₂.open_source.mem_nhds hp₂)
          exact contMDiffAt_iff_contDiffAt.mp (he2.comp (e₁ p) h1_cd)
        have hg_ev : e₂ ∘ C'.disc.extMap =ᶠ[𝓝 (euc2ProdToEuc4 (u.1, 0))] g ∘ (e₁ ∘ C.disc.extMap) := by
          filter_upwards [C.disc.contMDiff_extMap.continuous.continuousAt.preimage_mem_nhds
            (e₁.open_source.mem_nhds hp₁)] with w hw
          change e₂ (Φ (C.disc.extMap w)) = e₂ (Φ (e₁.symm (e₁ (C.disc.extMap w))))
          rw [e₁.left_inv hw]
        have hcomp_fd : fderiv ℝ (e₂ ∘ C'.disc.extMap) (euc2ProdToEuc4 (u.1, 0)) =
            (fderiv ℝ g (e₁ p)).comp (fderiv ℝ (e₁ ∘ C.disc.extMap) (euc2ProdToEuc4 (u.1, 0))) := by
          rw [hg_ev.fderiv_eq]
          exact ((hg_cd.differentiableAt (by simp)).hasFDerivAt.comp (euc2ProdToEuc4 (u.1, 0)) hch1.hasFDerivAt).fderiv
        have hdet_mul : LinearMap.det (fderiv ℝ (e₂ ∘ C'.disc.extMap) (euc2ProdToEuc4 (u.1, 0))).toLinearMap =
            LinearMap.det (fderiv ℝ g (e₁ p)).toLinearMap *
              LinearMap.det (fderiv ℝ (e₁ ∘ C.disc.extMap) (euc2ProdToEuc4 (u.1, 0))).toLinearMap := by
          rw [hcomp_fd]; exact LinearMap.det_comp _ _
        have hFr_u : frameOrientSignAt4D orient C'.disc.extMap u.1 =
            frameOrientSignAt4D orient C.disc.extMap u.1 :=
          (frameOrientSignAt4D_const orient C'.disc.contMDiff_extMap hBij2 u.2).trans
            (hFrame0.trans (frameOrientSignAt4D_const orient C.disc.contMDiff_extMap hBij1 u.2).symm)
        -- Also compute `manifoldTransverseSign4D` for `C'` via `g`:
        have hv_eq : discCoreMap4D C.disc v.1 = p := by
          rw [discCoreMap4D_eq_core, ← hEq, ← discCoreMap4D_eq_core]; rfl
        have hdv1 : DifferentiableAt ℝ (e₁ ∘ discCoreMap4D C.disc) u.1 :=
          (contMDiffAt_iff_contDiffAt.mp
            (((contMDiffOn_of_mem_maximalAtlas he₁).contMDiffAt (e₁.open_source.mem_nhds hp₁)).comp u.1
              (C.disc.contMDiff_extMap.comp (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff).contMDiffAt)).differentiableAt (by simp)
        have hpv : discCoreMap4D C.disc v.1 ∈ e₁.source := by rw [hv_eq]; exact hp₁
        have hdv2 : DifferentiableAt ℝ (e₁ ∘ discCoreMap4D C.disc) v.1 :=
          (contMDiffAt_iff_contDiffAt.mp
            (((contMDiffOn_of_mem_maximalAtlas he₁).contMDiffAt (e₁.open_source.mem_nhds hpv)).comp v.1
              (C.disc.contMDiff_extMap.comp (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff).contMDiffAt)).differentiableAt (by simp)
        have hev_u : e₂ ∘ discCoreMap4D C'.disc =ᶠ[𝓝 u.1] g ∘ (e₁ ∘ discCoreMap4D C.disc) := by
          filter_upwards [(C.disc.contMDiff_extMap.continuous.comp
            (continuous_euc2ProdToEuc4.comp (continuous_id.prodMk continuous_const))).continuousAt.preimage_mem_nhds
              (e₁.open_source.mem_nhds hp₁)] with w hw
          have hhw : discCoreMap4D C.disc w ∈ e₁.source := hw
          change e₂ (Φ (discCoreMap4D C.disc w)) = e₂ (Φ (e₁.symm (e₁ (discCoreMap4D C.disc w))))
          rw [e₁.left_inv hhw]
        have hev_v : e₂ ∘ discCoreMap4D C'.disc =ᶠ[𝓝 v.1] g ∘ (e₁ ∘ discCoreMap4D C.disc) := by
          filter_upwards [(C.disc.contMDiff_extMap.continuous.comp
            (continuous_euc2ProdToEuc4.comp (continuous_id.prodMk continuous_const))).continuousAt.preimage_mem_nhds
              (e₁.open_source.mem_nhds hpv)] with w hw
          have hhw : discCoreMap4D C.disc w ∈ e₁.source := hw
          change e₂ (Φ (discCoreMap4D C.disc w)) = e₂ (Φ (e₁.symm (e₁ (discCoreMap4D C.disc w))))
          rw [e₁.left_inv hhw]
        have hgv : DifferentiableAt ℝ g (e₁ (discCoreMap4D C.disc v.1)) := by
          rw [hv_eq]; exact hg_cd.differentiableAt (by simp)
        have hTD : transverseDiffMap (show 2 + 2 = 4 by norm_num) (e₂ ∘ discCoreMap4D C'.disc) (e₂ ∘ discCoreMap4D C'.disc) u.1 v.1 =
            (fderiv ℝ g (e₁ p)).comp
              (transverseDiffMap (show 2 + 2 = 4 by norm_num) (e₁ ∘ discCoreMap4D C.disc) (e₁ ∘ discCoreMap4D C.disc) u.1 v.1) := by
          ext z
          simp only [transverseDiffMap, ContinuousLinearMap.comp_apply, add_apply]
          rw [hev_u.fderiv_eq, hev_v.fderiv_eq,
            ((hg_cd.differentiableAt (by simp)).hasFDerivAt.comp u.1 hdv1.hasFDerivAt).fderiv,
            (hgv.hasFDerivAt.comp v.1 hdv2.hasFDerivAt).fderiv, hv_eq]
          simp [map_add]
        have hdet_td : LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num) (e₂ ∘ discCoreMap4D C'.disc) (e₂ ∘ discCoreMap4D C'.disc) u.1 v.1).toLinearMap =
            LinearMap.det (fderiv ℝ g (e₁ p)).toLinearMap *
              LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num) (e₁ ∘ discCoreMap4D C.disc) (e₁ ∘ discCoreMap4D C.disc) u.1 v.1).toLinearMap := by
          rw [hTD]; exact LinearMap.det_comp _ _
        have hd_c_ne : LinearMap.det (fderiv ℝ (e₁ ∘ C.disc.extMap) (euc2ProdToEuc4 (u.1, 0))).toLinearMap ≠ 0 :=
          p1bStep2_det_ne_zero_of_bijective (hBij1 u.1 u.2)
        have hd_c'_ne : LinearMap.det (fderiv ℝ (e₂ ∘ C'.disc.extMap) (euc2ProdToEuc4 (u.1, 0))).toLinearMap ≠ 0 :=
          p1bStep2_det_ne_zero_of_bijective (hBij2 u.1 u.2)
        have hd_g_ne : LinearMap.det (fderiv ℝ g (e₁ p)).toLinearMap ≠ 0 := fun h0 => by
          rw [h0, zero_mul] at hdet_mul; exact hd_c'_ne hdet_mul
        have hsign_same : manifoldTransverseSign4D orient (discCoreMap4D C'.disc) (discCoreMap4D C'.disc) u.1 v.1 =
            manifoldTransverseSign4D orient (discCoreMap4D C.disc) (discCoreMap4D C.disc) u.1 v.1 := by
          unfold manifoldTransverseSign4D transverseSign
          dsimp only
          change orient.chartSign e₂ (Φ p) *
              (if 0 < LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num) (e₂ ∘ discCoreMap4D C'.disc) (e₂ ∘ discCoreMap4D C'.disc) u.1 v.1).toLinearMap then 1
               else if LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num) (e₂ ∘ discCoreMap4D C'.disc) (e₂ ∘ discCoreMap4D C'.disc) u.1 v.1).toLinearMap < 0 then -1 else 0) =
            orient.chartSign e₁ p *
              (if 0 < LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num) (e₁ ∘ discCoreMap4D C.disc) (e₁ ∘ discCoreMap4D C.disc) u.1 v.1).toLinearMap then 1
               else if LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num) (e₁ ∘ discCoreMap4D C.disc) (e₁ ∘ discCoreMap4D C.disc) u.1 v.1).toLinearMap < 0 then -1 else 0)
          rw [hdet_td]
          unfold frameOrientSignAt4D at hFr_u
          dsimp only at hFr_u
          change orient.chartSign e₂ (Φ p) *
              (if 0 < LinearMap.det (fderiv ℝ (e₂ ∘ C'.disc.extMap) (euc2ProdToEuc4 (u.1, 0))).toLinearMap then 1 else -1) =
            orient.chartSign e₁ p *
              (if 0 < LinearMap.det (fderiv ℝ (e₁ ∘ C.disc.extMap) (euc2ProdToEuc4 (u.1, 0))).toLinearMap then 1 else -1) at hFr_u
          rw [hdet_mul] at hFr_u
          set dg : ℝ := LinearMap.det (fderiv ℝ g (e₁ p)).toLinearMap
          set dc : ℝ := LinearMap.det (fderiv ℝ (e₁ ∘ C.disc.extMap) (euc2ProdToEuc4 (u.1, 0))).toLinearMap
          set dtd : ℝ := LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num) (e₁ ∘ discCoreMap4D C.disc) (e₁ ∘ discCoreMap4D C.disc) u.1 v.1).toLinearMap
          have hsign_mul_dc : (if 0 < dg * dc then (1 : ℤ) else -1) =
              (if 0 < dg then 1 else -1) * (if 0 < dc then 1 else -1) := by
            rcases lt_or_gt_of_ne hd_g_ne with hg | hg <;> rcases lt_or_gt_of_ne hd_c_ne with hc | hc
            · have hp : 0 < dg * dc := mul_pos_of_neg_of_neg hg hc
              simp [hp, not_lt.mpr hg.le, not_lt.mpr hc.le]
            · have hn : dg * dc < 0 := mul_neg_of_neg_of_pos hg hc
              simp [not_lt.mpr hn.le, not_lt.mpr hg.le, hc]
            · have hn : dg * dc < 0 := mul_neg_of_pos_of_neg hg hc
              simp [not_lt.mpr hn.le, hg, not_lt.mpr hc.le]
            · have hp : 0 < dg * dc := mul_pos hg hc
              simp [hp, hg, hc]
          rw [hsign_mul_dc, ← mul_assoc] at hFr_u
          have hs2g : orient.chartSign e₂ (Φ p) * (if 0 < dg then (1 : ℤ) else -1) = orient.chartSign e₁ p := by
            have hc_ne : (if 0 < dc then (1 : ℤ) else -1) ≠ 0 := by split_ifs <;> norm_num
            exact mul_right_cancel₀ hc_ne hFr_u
          have hsign_mul_td : (if 0 < dg * dtd then (1 : ℤ) else if dg * dtd < 0 then -1 else 0) =
              (if 0 < dg then 1 else -1) * (if 0 < dtd then 1 else if dtd < 0 then -1 else 0) := by
            rcases lt_or_gt_of_ne hd_g_ne with hg | hg
            · rcases lt_trichotomy dtd 0 with ht | ht0 | ht
              · have hp : 0 < dg * dtd := mul_pos_of_neg_of_neg hg ht
                simp [hp, not_lt.mpr hg.le, ht, not_lt.mpr ht.le]
              · simp [ht0]
              · have hn : dg * dtd < 0 := mul_neg_of_neg_of_pos hg ht
                simp [hn, not_lt.mpr hn.le, not_lt.mpr hg.le, ht]
            · rcases lt_trichotomy dtd 0 with ht | ht0 | ht
              · have hn : dg * dtd < 0 := mul_neg_of_pos_of_neg hg ht
                simp [hn, not_lt.mpr hn.le, hg, ht, not_lt.mpr ht.le]
              · simp [ht0]
              · have hp : 0 < dg * dtd := mul_pos hg ht
                simp [hp, hg, ht]
          rw [hsign_mul_td, ← mul_assoc, hs2g]
        have hcontra := (hSignAt u v hEq).symm.trans hsign_same
        rw [hεm] at hcontra; omega
  have hGen' : P1BStep2GenericCap orient C' := by
    refine ⟨fun u hu v hv hne hEq => hGen.dp_open u hu v hv hne (Φ.injective hEq),
      fun u hu v hv hne hEq => ?_,
      fun u hu v hv w hw h1 h2 => hGen.no_triple u hu v hv w hw (Φ.injective h1) (Φ.injective h2),
      hGen.dp_fin.subset fun p ⟨hne, hEq⟩ => ⟨hne, Φ.injective hEq⟩⟩
    have hEq' : C.disc.core ⟨u, hu⟩ = C.disc.core ⟨v, hv⟩ := by
      rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core]; exact Φ.injective hEq
    have hsgn0 : manifoldTransverseSign4D orient (discCoreMap4D C.disc) (discCoreMap4D C.disc) u v ≠ 0 :=
      (manifoldTransverseSign4D_ne_zero_iff_transverse orient
        (Φ.injective hEq)).mpr (hGen.transverse u hu v hv hne (Φ.injective hEq))
    have hsgn' : manifoldTransverseSign4D orient (discCoreMap4D C'.disc) (discCoreMap4D C'.disc) u v ≠ 0 := by
      change manifoldTransverseSign4D orient (discCoreMap4D C'.disc) (discCoreMap4D C'.disc) (⟨u, hu⟩ : ClosedD2).1 (⟨v, hv⟩ : ClosedD2).1 ≠ 0
      rw [hSignAt ⟨u, hu⟩ ⟨v, hv⟩ hEq']
      exact mul_ne_zero (by rcases hε₀_pm with h | h <;> simp [h]) hsgn0
    exact (manifoldTransverseSign4D_ne_zero_iff_transverse orient hEq).mp hsgn'
  have hGerm : (C'.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
      (C.disc.extMap ∘ complexTwoToEuc4CLE_A8) := by
    have hpre : (C.disc.extMap ∘ complexTwoToEuc4CLE_A8) ⁻¹' O_bdy ∈ 𝓝ˢ attachingCircle := by
      rw [mem_nhdsSet_iff_forall]
      intro z hz
      have hz_mem : (C.disc.extMap ∘ complexTwoToEuc4CLE_A8) z ∈ O_bdy := by
        rcases attachingCircle_iff.mp hz with ⟨hz1, hz2⟩
        let u : ClosedD2 := ⟨complexToEuc2CLE_A8 z.1, mem_closedBall_zero_iff.mpr (by rw [complexToEuc2CLE_A8_norm]; exact hz1.le)⟩
        let p : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩),
          mem_sphere_zero_iff_norm.mpr (by change ‖complexToEuc2CLE_A8 z.1‖ = 1; rw [complexToEuc2CLE_A8_norm]; exact hz1)⟩
        have harg : complexTwoToEuc4CLE_A8 z = handleToEuc4 p.1 := by
          simp [p, u, handleToEuc4, complexTwoToEuc4CLE_A8_apply, hz2]
        change C.disc.extMap (complexTwoToEuc4CLE_A8 z) ∈ O_bdy
        rw [harg, C.disc.extMap_eq p.1, C.disc.agrees_boundary p]
        exact hO_bdy (mem_range_self p)
      exact (C.disc.contMDiff_extMap.continuous.comp complexTwoToEuc4CLE_A8.continuous).continuousAt.preimage_mem_nhds
        (hO_open.mem_nhds hz_mem)
    filter_upwards [hpre] with z hz
    exact hΦ_O _ hz
  exact ⟨hGen', hSign_eq, hGerm⟩

private lemma ft03a_boxBump4D_abs_le_one (c : Euc4) (r : ℝ) (z : Euc4) : |boxBump4D c r z| ≤ 1 := by
  have b0 := smoothBoxBump1D_bounds (c 0 - r / 2) (c 0 + r / 2) (z 0)
  have b1 := smoothBoxBump1D_bounds (c 1 - r / 2) (c 1 + r / 2) (z 1)
  have b2 := smoothBoxBump1D_bounds (c 2 - r / 2) (c 2 + r / 2) (z 2)
  have b3 := smoothBoxBump1D_bounds (c 3 - r / 2) (c 3 + r / 2) (z 3)
  unfold boxBump4D
  rw [abs_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg b0.1 b1.1) b2.1) b3.1)]
  have h01 : smoothBoxBump1D (c 0 - r / 2) (c 0 + r / 2) (z 0) * smoothBoxBump1D (c 1 - r / 2) (c 1 + r / 2) (z 1) ≤ 1 := by
    nlinarith
  have h23 : smoothBoxBump1D (c 2 - r / 2) (c 2 + r / 2) (z 2) * smoothBoxBump1D (c 3 - r / 2) (c 3 + r / 2) (z 3) ≤ 1 := by
    nlinarith
  nlinarith [mul_nonneg b0.1 b1.1, mul_nonneg b2.1 b3.1]

/-- Local chart ambient bump shift making `Φ(C.core)` avoid a compact 1D smooth curve `γ` inside a
single chart core ball `e.symm '' ball c (r / 12) ⊆ Ω_safe`, fixing `(e.symm '' closedBall c r)ᶜ`. -/
private lemma p1bStep3_ambientBump_avoid_curve_local
    {K : Set M} {b : FramedDiskBoundary M K} (_C : SmoothCap4D b)
    {γ : ℝ → M} {U_γ : Set ℝ} (hUγ_open : IsOpen U_γ) (hIcc_sub : Icc (0 : ℝ) 1 ⊆ U_γ)
    (hγ_sm : ContMDiffOn (𝓘(ℝ, ℝ)) (𝓘(ℝ, Euc4)) ∞ γ U_γ)
    {Ω_safe : Set M} (hΩ_open : IsOpen Ω_safe)
    (p₀ : M) (hp₀ : p₀ ∈ Ω_safe) :
    ∃ (r_core : ℝ) (V_core : Set M),
      0 < r_core ∧ IsOpen V_core ∧ p₀ ∈ V_core ∧
      ∀ (C_cur : SmoothCap4D b) {K_prev : Set M},
        IsCompact K_prev → Disjoint (range C_cur.disc.core) K_prev →
        ∃ (K_supp : Set M) (Φ : SmoothDiffeo4D M),
          IsCompact K_supp ∧ K_supp ⊆ Ω_safe ∧
          (∀ x ∉ K_supp, Φ x = x) ∧
          Disjoint (Φ '' range C_cur.disc.core) (K_prev ∪ (γ '' Icc (0 : ℝ) 1 ∩ V_core)) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  let e := chartAt Euc4 p₀
  have he_max := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) p₀
  have hp₀_src : p₀ ∈ e.source := mem_chart_source Euc4 p₀
  let u₀ : Euc4 := e p₀
  have hO_tgt : IsOpen (e.target ∩ e.symm ⁻¹' Ω_safe) :=
    (e.continuousOn_symm.isOpen_inter_preimage e.open_target hΩ_open)
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ :=
    Metric.isOpen_iff.mp hO_tgt u₀ ⟨e.map_source hp₀_src, by change e.symm (e p₀) ∈ Ω_safe; rwa [e.left_inv hp₀_src]⟩
  let r : ℝ := r₀ / 2
  have hr_pos : 0 < r := half_pos hr₀_pos
  have hcl_sub : closedBall u₀ r ⊆ e.target ∩ e.symm ⁻¹' Ω_safe :=
    (closedBall_subset_ball (half_lt_self hr₀_pos)).trans hr₀_sub
  let V_core : Set M := e.symm '' ball u₀ (r / 12)
  have hVcore_open : IsOpen V_core :=
    e.symm.isOpen_image_of_subset_source isOpen_ball
      ((ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))).trans
        (hcl_sub.trans inter_subset_left))
  have hp₀_Vcore : p₀ ∈ V_core := ⟨u₀, mem_ball_self (by positivity), e.left_inv hp₀_src⟩
  refine ⟨r / 12, V_core, by positivity, hVcore_open, hp₀_Vcore, ?_⟩
  intro C_cur K_prev hKprev_cpt hC_disj_Kprev
  obtain ⟨δ_v, hδv_pos, hδv_diffeo⟩ := ambientBumpShift4D_is_diffeo u₀ hr_pos
  -- Margin `δ_prev > 0` so shifting inside `ball u₀ r` by `‖v‖ < δ_prev` stays disjoint from `K_prev`!
  have hC_cpt : IsCompact (range C_cur.disc.core) := isCompact_range C_cur.disc.core.continuous
  obtain ⟨δ_prev, hδp_pos, hδp_sub⟩ :=
    hC_cpt.exists_thickening_subset_open hKprev_cpt.isClosed.isOpen_compl
      (disjoint_left.mp hC_disj_Kprev)
  have hUnif : ∃ η_p : ℝ, 0 < η_p ∧
      ∀ z ∈ closedBall u₀ r, ∀ v : Euc4, ‖v‖ < η_p →
        dist (e.symm (ambientBumpShift4D u₀ r v z)) (e.symm z) < δ_prev := by
    have hcont : ContinuousOn (fun p : Euc4 × Euc4 =>
        dist (e.symm (ambientBumpShift4D u₀ r p.2 p.1)) (e.symm p.1))
        (closedBall u₀ r ×ˢ closedBall (0 : Euc4) (min (r / 4) (δ_v / 2))) := by
      have h1 : ContinuousOn (fun p : Euc4 × Euc4 => e.symm (ambientBumpShift4D u₀ r p.2 p.1))
          (closedBall u₀ r ×ˢ closedBall (0 : Euc4) (min (r / 4) (δ_v / 2))) := by
        refine e.continuousOn_symm.comp ?_ ?_
        · exact (continuous_fst.add ((contDiff_boxBump4D u₀ r).continuous.comp continuous_fst |>.smul continuous_snd)).continuousOn
        · rintro ⟨z, v⟩ ⟨hz, hv⟩
          have hv_lt : ‖v‖ < r₀ / 2 := (mem_closedBall_zero_iff.mp hv).trans_lt
            ((min_le_left _ _).trans_lt (by dsimp [r]; linarith))
          have hbox_le : |boxBump4D u₀ r z| ≤ 1 := ft03a_boxBump4D_abs_le_one u₀ r z
          have hdist : dist (ambientBumpShift4D u₀ r v z) z < r₀ / 2 := by
            rw [dist_eq_norm]; unfold ambientBumpShift4D
            rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
            nlinarith [norm_nonneg v]
          exact (hr₀_sub (Metric.mem_ball.mpr (by
            calc dist (ambientBumpShift4D u₀ r v z) u₀
                ≤ dist (ambientBumpShift4D u₀ r v z) z + dist z u₀ := dist_triangle _ _ _
              _ < r₀ / 2 + r := add_lt_add_of_lt_of_le hdist (mem_closedBall.mp hz)
              _ = r₀ := by dsimp [r]; ring))).1
      have h2 : ContinuousOn (fun p : Euc4 × Euc4 => e.symm p.1)
          (closedBall u₀ r ×ˢ closedBall (0 : Euc4) (min (r / 4) (δ_v / 2))) :=
        e.continuousOn_symm.comp continuousOn_fst fun p hp => (hcl_sub hp.1).1
      exact continuous_dist.comp_continuousOn (h1.prodMk h2)
    have huc := (isCompact_closedBall u₀ r).prod (isCompact_closedBall (0 : Euc4) (min (r / 4) (δ_v / 2)))
      |>.uniformContinuousOn_of_continuous hcont
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨η₁, hη₁_pos, hη₁⟩ := huc δ_prev hδp_pos
    refine ⟨min η₁ (min (r / 4) (δ_v / 2)), lt_min hη₁_pos (lt_min (by positivity) (half_pos hδv_pos)),
      fun z hz v hv => ?_⟩
    have hv1 : v ∈ closedBall (0 : Euc4) (min (r / 4) (δ_v / 2)) :=
      mem_closedBall_zero_iff.mpr (hv.le.trans (min_le_right _ _))
    have h0 : (0 : Euc4) ∈ closedBall (0 : Euc4) (min (r / 4) (δ_v / 2)) :=
      mem_closedBall_self (le_min (by positivity) (half_pos hδv_pos).le)
    have hdist_p : dist (z, v) (z, (0 : Euc4)) < η₁ := by
      rw [Prod.dist_eq, dist_self, max_eq_right (dist_nonneg), dist_zero_right]
      exact hv.trans_le (min_le_left _ _)
    have hval := hη₁ (z, v) ⟨hz, hv1⟩ (z, 0) ⟨hz, h0⟩ hdist_p
    have hzero : ambientBumpShift4D u₀ r 0 z = z := by simp [ambientBumpShift4D]
    rw [hzero, dist_self, Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hval
    exact hval
  obtain ⟨η_p, hηp_pos, hηp⟩ := hUnif
  let η : ℝ := min (min (r / 24) (δ_v / 2)) η_p
  have hη_pos : 0 < η := lt_min (lt_min (by positivity) (half_pos hδv_pos)) hηp_pos
  -- Build the 3D-to-4D difference map `F_diff : Euc4 → Euc4` on `S_3D := {w : Euc4 | w 3 = 0}`
  -- mapping `(u₀, u₁, t, 0) ↦ e(γ t) - e(C_cur.core (u₀, u₁))`! Its image has Lebesgue measure 0 in `Euc4`!
  let subH : Submodule ℝ Euc4 := LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).toLinearMap
  have hsubH_ne : subH ≠ ⊤ := fun htop => by
    have hmem : (WithLp.toLp 2 ![(0 : ℝ), 0, 0, 1] : Euc4) ∈ subH := htop ▸ Submodule.mem_top
    simp [subH] at hmem
  have hsubH_null : volume (subH : Set Euc4) = 0 :=
    MeasureTheory.Measure.addHaar_submodule volume subH hsubH_ne
  let U_C : Set Euc2 := (discCoreMap4D C_cur.disc) ⁻¹' e.source
  have hUC_open : IsOpen U_C :=
    e.open_source.preimage (C_cur.disc.contMDiff_extMap.continuous.comp
      (continuous_euc2ProdToEuc4.comp (continuous_id.prodMk continuous_const)))
  let U_g : Set ℝ := U_γ ∩ γ ⁻¹' e.source
  have hUg_open : IsOpen U_g := hγ_sm.continuousOn.isOpen_inter_preimage hUγ_open e.open_source
  let U_4 : Set Euc4 := {w : Euc4 | (euc4ToEuc2Prod w).1 ∈ U_C ∧ w 2 ∈ U_g}
  have hU4_open : IsOpen U_4 :=
    (hUC_open.preimage euc4FstCLM.continuous).inter
      (hUg_open.preimage (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous)
  let F_diff : Euc4 → Euc4 := fun w => e (γ (w 2)) - e (discCoreMap4D C_cur.disc (euc4ToEuc2Prod w).1)
  have hFdiff_diff : DifferentiableOn ℝ F_diff U_4 := by
    intro w hw
    have hg_d : DifferentiableAt ℝ (e ∘ γ) (w 2) :=
      (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas he_max).contMDiffAt (e.open_source.mem_nhds hw.2.2)).comp (w 2)
          (hγ_sm.contMDiffAt (hUγ_open.mem_nhds hw.2.1)))).differentiableAt (by simp)
    have hC_d : DifferentiableAt ℝ (e ∘ discCoreMap4D C_cur.disc) (euc4ToEuc2Prod w).1 :=
      (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas he_max).contMDiffAt (e.open_source.mem_nhds hw.1)).comp _
          (C_cur.disc.contMDiff_extMap.comp (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff).contMDiffAt)).differentiableAt (by simp)
    exact ((hg_d.comp w (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).differentiableAt).sub
      (hC_d.comp w euc4FstCLM.differentiableAt)).differentiableWithinAt
  have hBad_null : volume (F_diff '' (U_4 ∩ (subH : Set Euc4))) = 0 :=
    MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (hFdiff_diff.mono inter_subset_left) (measure_mono_null inter_subset_right hsubH_null)
  have hBall_pos : 0 < volume (ball (0 : Euc4) η) := Metric.measure_ball_pos volume 0 hη_pos
  have hNonempty : (ball (0 : Euc4) η \ F_diff '' (U_4 ∩ (subH : Set Euc4))).Nonempty := by
    by_contra hEmp
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hEmp
    exact hBall_pos.ne' (measure_mono_null hEmp hBad_null)
  obtain ⟨v, hv_ball, hv_nbad⟩ := hNonempty
  have hv_lt : ‖v‖ < η := mem_ball_zero_iff.mp hv_ball
  have hv_δv : ‖v‖ < δ_v := hv_lt.trans_le (((min_le_left _ _).trans (min_le_right _ _)).trans (half_le_self hδv_pos.le))
  have hv_r24 : ‖v‖ < r / 24 := hv_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hv_ηp : ‖v‖ < η_p := hv_lt.trans_le (min_le_right _ _)
  obtain ⟨hg_bij, hg_fd⟩ := hδv_diffeo v hv_δv
  obtain ⟨g_inv, hginv_cd, hg_left, hg_right⟩ :=
    exists_global_contDiff_inv_euc4 (contDiff_ambientBumpShift4D u₀ r v) hg_bij hg_fd
  let W_e : Set Euc4 := ball u₀ r₀
  have hWe_open : IsOpen W_e := isOpen_ball
  have hWe_tgt : W_e ⊆ e.target := hr₀_sub.trans inter_subset_left
  let Φ_sub := SmoothDiffeo4D.ofOpenEmb
    (W := W_e) (K_g := closedBall u₀ r) (F := e.symm) (inv := e)
    hWe_open (isCompact_closedBall u₀ r) (closedBall_subset_ball (half_lt_self hr₀_pos))
    (e.symm.isOpen_image_of_subset_source hWe_open hWe_tgt)
    ((contMDiffOn_symm_of_mem_maximalAtlas he_max).mono hWe_tgt)
    ((contMDiffOn_of_mem_maximalAtlas he_max).mono (by rintro _ ⟨z, hz, rfl⟩; exact e.map_target (hWe_tgt hz)))
    (fun z hz => e.right_inv (hWe_tgt hz))
    (fun y hy => by rcases hy with ⟨z, hz, rfl⟩; exact congrArg e.symm (e.right_inv (hWe_tgt hz)))
    (ambientBumpShift4D u₀ r v) g_inv (contDiff_ambientBumpShift4D u₀ r v) hginv_cd hg_left hg_right
    (fun z hz => ambientBumpShift4D_eq_id_outside hr_pos v (fun hb => hz (ball_subset_closedBall hb)))
  let Φ : SmoothDiffeo4D M := Φ_sub.1
  let K_supp : Set M := e.symm '' closedBall u₀ r
  have hKsupp_cpt : IsCompact K_supp :=
    (isCompact_closedBall u₀ r).image_of_continuousOn (e.continuousOn_symm.mono (hcl_sub.trans inter_subset_left))
  have hKsupp_sub : K_supp ⊆ Ω_safe := by rintro _ ⟨z, hz, rfl⟩; exact (hcl_sub hz).2
  refine ⟨K_supp, Φ, hKsupp_cpt, hKsupp_sub, Φ_sub.2.2.2, ?_⟩
  rw [disjoint_left]
  rintro y ⟨_, ⟨u, rfl⟩, rfl⟩ (hKp | ⟨⟨t, ht, htEq⟩, hV⟩)
  · by_cases hmem : C_cur.disc.core u ∈ K_supp
    · obtain ⟨z, hz, hzEq⟩ := hmem
      have hzW : z ∈ W_e := closedBall_subset_ball (half_lt_self hr₀_pos) hz
      rw [← hzEq, Φ_sub.2.1 z hzW] at hKp
      have hd := hηp z hz v hv_ηp
      rw [hzEq] at hd
      exact hδp_sub (Metric.mem_thickening_iff.mpr ⟨C_cur.disc.core u, mem_range_self u, hd⟩) hKp
    · rw [Φ_sub.2.2.2 _ hmem] at hKp
      exact disjoint_left.mp hC_disj_Kprev (mem_range_self u) hKp
  · obtain ⟨z_t, hzt_ball, hzt_eq⟩ := hV
    have hzt_W : z_t ∈ W_e := (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith : r / 12 ≤ r))
      |>.trans (closedBall_subset_ball (half_lt_self hr₀_pos))) hzt_ball
    have hzt_src : e.symm z_t ∈ e.source := e.map_target (hWe_tgt hzt_W)
    have hγt_src : γ t ∈ e.source := (htEq.trans hzt_eq.symm).symm ▸ hzt_src
    have heγt : e (γ t) = z_t := by
      have h1 := congrArg e (htEq.trans hzt_eq.symm)
      rw [e.right_inv (hWe_tgt hzt_W)] at h1; exact h1
    -- Show `C_cur.disc.core u ∈ e.symm '' ball u₀ (r / 6)` so `boxBump4D = 1`!
    have hCu_mem : C_cur.disc.core u ∈ e.symm '' ball u₀ (r / 6) := by
      by_cases hK : C_cur.disc.core u ∈ K_supp
      · obtain ⟨z_c, hzc_cl, hzc_eq⟩ := hK
        have hzc_W : z_c ∈ W_e := closedBall_subset_ball (half_lt_self hr₀_pos) hzc_cl
        have hsh_eq : ambientBumpShift4D u₀ r v z_c = z_t := by
          have h1 : Φ (e.symm z_c) = e.symm z_t := by rw [hzc_eq, ← hzt_eq]
          rw [Φ_sub.2.1 z_c hzc_W] at h1
          have hsh_W : ambientBumpShift4D u₀ r v z_c ∈ W_e := by
            rw [Metric.mem_ball]
            have hbox_le : |boxBump4D u₀ r z_c| ≤ 1 := ft03a_boxBump4D_abs_le_one u₀ r z_c
            have hd : dist (ambientBumpShift4D u₀ r v z_c) z_c ≤ ‖v‖ := by
              rw [dist_eq_norm]; unfold ambientBumpShift4D
              rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]; nlinarith [norm_nonneg v]
            calc dist (ambientBumpShift4D u₀ r v z_c) u₀
                ≤ dist (ambientBumpShift4D u₀ r v z_c) z_c + dist z_c u₀ := dist_triangle _ _ _
              _ ≤ ‖v‖ + r := add_le_add hd (mem_closedBall.mp hzc_cl)
              _ < r₀ := by dsimp [r] at hv_r24 ⊢; linarith
          have h2 := congrArg e h1
          rwa [e.right_inv (hWe_tgt hsh_W), e.right_inv (hWe_tgt hzt_W)] at h2
        have hzc_b : z_c ∈ ball u₀ (r / 6) := by
          rw [Metric.mem_ball]
          have hbox_le : |boxBump4D u₀ r z_c| ≤ 1 := ft03a_boxBump4D_abs_le_one u₀ r z_c
          have hd : dist z_c z_t ≤ ‖v‖ := by
            rw [← hsh_eq, dist_comm, dist_eq_norm]; unfold ambientBumpShift4D
            rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]; nlinarith [norm_nonneg v]
          calc dist z_c u₀ ≤ dist z_c z_t + dist z_t u₀ := dist_triangle _ _ _
            _ < ‖v‖ + r / 12 := add_lt_add_of_le_of_lt hd (Metric.mem_ball.mp hzt_ball)
            _ < r / 6 := by linarith
        exact ⟨z_c, hzc_b, hzc_eq⟩
      · rw [Φ_sub.2.2.2 _ hK] at hzt_eq
        exact ⟨z_t, Metric.ball_subset_ball (by linarith) hzt_ball, hzt_eq⟩
    obtain ⟨z_c, hzc_core, hzc_eq⟩ := hCu_mem
    have hzc_W : z_c ∈ W_e := (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith : r / 6 ≤ r))
      |>.trans (closedBall_subset_ball (half_lt_self hr₀_pos))) hzc_core
    have hCu_src : C_cur.disc.core u ∈ e.source := hzc_eq ▸ e.map_target (hWe_tgt hzc_W)
    have heCu : e (C_cur.disc.core u) = z_c := by rw [← hzc_eq, e.right_inv (hWe_tgt hzc_W)]
    -- On `ball u₀ (r / 6)`, `boxBump4D u₀ r z_c = 1`, so `z_c + v = z_t`, i.e., `v = e(γ t) - e(C_cur.core u)`!
    have hbox1 : boxBump4D u₀ r z_c = 1 := by
      refine boxBump4D_eq_one_on_core hr_pos fun i => ?_
      have hcoord : |z_c i - u₀ i| ≤ ‖z_c - u₀‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z_c - u₀) i
      have hnorm : ‖z_c - u₀‖ < r / 6 := by simpa [Metric.mem_ball, dist_eq_norm] using hzc_core
      exact hcoord.trans hnorm.le
    have hsh_eq : ambientBumpShift4D u₀ r v z_c = z_t := by
      have h1 : Φ (e.symm z_c) = e.symm z_t := by rw [hzc_eq, ← hzt_eq]
      rw [Φ_sub.2.1 z_c hzc_W] at h1
      have hsh_W : ambientBumpShift4D u₀ r v z_c ∈ W_e := by
        rw [Metric.mem_ball]; unfold ambientBumpShift4D; rw [hbox1, one_smul]
        have hzc_d : dist z_c u₀ < r / 6 := Metric.mem_ball.mp hzc_core
        have htri := dist_triangle (z_c + v) z_c u₀
        have hdv : dist (z_c + v) z_c = ‖v‖ := by rw [dist_eq_norm, add_sub_cancel_left]
        rw [hdv] at htri
        dsimp [r] at hv_r24 hzc_d ⊢; linarith
      have h2 := congrArg e h1
      rwa [e.right_inv (hWe_tgt hsh_W), e.right_inv (hWe_tgt hzt_W)] at h2
    have hv_eq : v = z_t - z_c := by
      unfold ambientBumpShift4D at hsh_eq; rw [hbox1, one_smul] at hsh_eq
      exact eq_sub_of_add_eq' hsh_eq
    let w_pt : Euc4 := WithLp.toLp 2 ![u.1 0, u.1 1, t, (0 : ℝ)]
    refine hv_nbad ⟨w_pt, ⟨⟨?_, ⟨hIcc_sub ht, hγt_src⟩⟩, by simp [subH, w_pt]⟩, ?_⟩
    · change discCoreMap4D C_cur.disc (euc4ToEuc2Prod w_pt).1 ∈ e.source
      have h1 : (euc4ToEuc2Prod w_pt).1 = u.1 := by ext i; fin_cases i <;> rfl
      rw [h1, discCoreMap4D_eq_core]; exact hCu_src
    · change e (γ (w_pt 2)) - e (discCoreMap4D C_cur.disc (euc4ToEuc2Prod w_pt).1) = v
      have h1 : (euc4ToEuc2Prod w_pt).1 = u.1 := by ext i; fin_cases i <;> rfl
      have h2 : w_pt 2 = t := rfl
      rw [h1, h2, discCoreMap4D_eq_core, heγt, heCu, hv_eq]

/-- **Universal Ambient 1D-Curve Avoidance (`p1bStep3_avoid_smooth1DCurves_by_ambientDiffeo`)**:
Given any generic `C : SmoothCap4D b`, any open `Ω_safe` disjoint from `K_obs ∪ range b.map`,
and any finite family of smooth compact 1D curves `γ : Fin m → ℝ → M` inside `Ω_safe`, produces
an ambient `SmoothDiffeo4D M` `Φ` supported in a compact subset of `Ω_safe` (fixing `Ω_safeᶜ`)
and `C' = C.mapDiffeoRel Φ` avoiding `⋃ i, γ i '' Icc 0 1`, while preserving `P1BStep2GenericCap`,
exact `discSelfInterSignSum`, and exact `𝓝ˢ attachingCircle` collar germ! -/
theorem p1bStep3_avoid_smooth1DCurves_by_ambientDiffeo
    (orient : SmoothOrientation4D M) {K_obs : Set M}
    {b : FramedDiskBoundary M K_obs} (C : SmoothCap4D b)
    (hGen : P1BStep2GenericCap orient C)
    {Ω_safe : Set M} (hΩ_open : IsOpen Ω_safe)
    (hΩ_obs : Disjoint Ω_safe K_obs)
    (hΩ_bdy : Disjoint Ω_safe (range b.map))
    {m : ℕ} {γ : Fin m → ℝ → M} {U_γ : Fin m → Set ℝ}
    (hUγ_open : ∀ i, IsOpen (U_γ i)) (hIcc_sub : ∀ i, Icc (0 : ℝ) 1 ⊆ U_γ i)
    (hγ_sm : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ)) (𝓘(ℝ, Euc4)) ∞ (γ i) (U_γ i))
    (hγ_Ω : ∀ i, γ i '' Icc (0 : ℝ) 1 ⊆ Ω_safe) :
    ∃ (K_supp : Set M) (Φ : SmoothDiffeo4D M) (C' : SmoothCap4D b),
      IsCompact K_supp ∧ K_supp ⊆ Ω_safe ∧
      (∀ x ∉ K_supp, Φ x = x) ∧
      range C'.disc.framing = Φ '' range C.disc.framing ∧
      range C'.disc.framing ⊆ range C.disc.framing ∪ K_supp ∧
      range C'.disc.core = Φ '' range C.disc.core ∧
      (∀ u : Euc2, discCoreMap4D C'.disc u = Φ (discCoreMap4D C.disc u)) ∧
      P1BStep2GenericCap orient C' ∧
      discSelfInterSignSum orient C'.disc = discSelfInterSignSum orient C.disc ∧
      ((C'.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
        (C.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
      Disjoint (range C'.disc.core) (⋃ i : Fin m, γ i '' Icc (0 : ℝ) 1) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have hApply : ∀ (C₀ : SmoothCap4D b) (Φ : SmoothDiffeo4D M) (K_s : Set M),
      IsCompact K_s → K_s ⊆ Ω_safe → (∀ x ∉ K_s, Φ x = x) → P1BStep2GenericCap orient C₀ →
      ∃ C₁ : SmoothCap4D b,
        range C₁.disc.framing = Φ '' range C₀.disc.framing ∧
        range C₁.disc.framing ⊆ range C₀.disc.framing ∪ K_s ∧
        range C₁.disc.core = Φ '' range C₀.disc.core ∧
        (∀ u : Euc2, discCoreMap4D C₁.disc u = Φ (discCoreMap4D C₀.disc u)) ∧
        P1BStep2GenericCap orient C₁ ∧
        discSelfInterSignSum orient C₁.disc = discSelfInterSignSum orient C₀.disc ∧
        ((C₁.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
          (C₀.disc.extMap ∘ complexTwoToEuc4CLE_A8)) := by
    intro C₀ Φ K_s hKs_cpt hKs_sub hΦ_out hGen₀
    have hKs_disj_b : Disjoint K_s (range b.map) := hΩ_bdy.mono_left hKs_sub
    have hK : Disjoint (Φ '' range C₀.disc.framing) K_obs := by
      rw [disjoint_left]; rintro _ ⟨y, hy, rfl⟩ hKo
      by_cases hyK : y ∈ K_s
      · have hΦK : Φ y ∈ K_s := by
          by_contra hnot; exact hnot ((Φ.injective (hΦ_out _ hnot)).symm ▸ hyK)
        exact disjoint_left.mp hΩ_obs (hKs_sub hΦK) hKo
      · rw [hΦ_out y hyK] at hKo; exact disjoint_left.mp C₀.disc.disjoint_K hy hKo
    have hO_bdy : range b.map ⊆ K_sᶜ := disjoint_right.mp hKs_disj_b
    obtain ⟨hG₁, hsi₁, hgm₁⟩ := p1bStep3_mapDiffeoRel_preserves_generic_and_signSum orient C₀ Φ
      hKs_cpt.isClosed.isOpen_compl hO_bdy hΦ_out hK hGen₀
    let hfix : ∀ p : attachingRegion, Φ (b.map p) = b.map p := fun p => hΦ_out _ (hO_bdy (mem_range_self p))
    let C₁ := C₀.mapDiffeoRel Φ hK hfix
    refine ⟨C₁, by change range (Φ ∘ C₀.disc.framing) = _; exact Set.range_comp _ _,
      ?_, by change range (Φ ∘ C₀.disc.core) = _; exact Set.range_comp _ _, fun _ => rfl, hG₁, hsi₁, hgm₁⟩
    rintro _ ⟨p, rfl⟩
    by_cases hyK : C₀.disc.framing p ∈ K_s
    · right; by_contra hnot; exact hnot ((Φ.injective (hΦ_out _ hnot)).symm ▸ hyK)
    · left; change Φ (C₀.disc.framing p) ∈ _; rw [hΦ_out _ hyK]; exact mem_range_self p
  -- Step 1: Clear a single curve `γ i` while keeping compact `K_prev` disjoint!
  have hOneCurve : ∀ (i : Fin m) (C₀ : SmoothCap4D b) (K_prev : Set M),
      P1BStep2GenericCap orient C₀ → IsCompact K_prev → Disjoint (range C₀.disc.core) K_prev →
      ∃ (K_s : Set M) (Φ : SmoothDiffeo4D M) (C₁ : SmoothCap4D b),
        IsCompact K_s ∧ K_s ⊆ Ω_safe ∧ (∀ x ∉ K_s, Φ x = x) ∧
        range C₁.disc.framing = Φ '' range C₀.disc.framing ∧
        range C₁.disc.framing ⊆ range C₀.disc.framing ∪ K_s ∧
        range C₁.disc.core = Φ '' range C₀.disc.core ∧
        (∀ u : Euc2, discCoreMap4D C₁.disc u = Φ (discCoreMap4D C₀.disc u)) ∧
        P1BStep2GenericCap orient C₁ ∧
        discSelfInterSignSum orient C₁.disc = discSelfInterSignSum orient C₀.disc ∧
        ((C₁.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
          (C₀.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
        Disjoint (range C₁.disc.core) (K_prev ∪ γ i '' Icc (0 : ℝ) 1) := by
    intro i C₀ K_prev hGen₀ hKp_cpt hDisj₀
    let Γ : Set M := γ i '' Icc (0 : ℝ) 1
    have hΓ_cpt : IsCompact Γ :=
      isCompact_Icc.image_of_continuousOn ((hγ_sm i).continuousOn.mono (hIcc_sub i))
    have hLoc : ∀ p : Γ, ∃ (V_c : Set M), IsOpen V_c ∧ p.1 ∈ V_c ∧
        ∀ (C_cur : SmoothCap4D b) {K_p : Set M},
          IsCompact K_p → Disjoint (range C_cur.disc.core) K_p →
          ∃ (K_s : Set M) (Φ : SmoothDiffeo4D M),
            IsCompact K_s ∧ K_s ⊆ Ω_safe ∧ (∀ x ∉ K_s, Φ x = x) ∧
            Disjoint (Φ '' range C_cur.disc.core) (K_p ∪ (Γ ∩ V_c)) := fun p => by
      obtain ⟨_, V_c, _, hVc_o, hpV, hStep⟩ :=
        p1bStep3_ambientBump_avoid_curve_local C₀ (hUγ_open i) (hIcc_sub i) (hγ_sm i) hΩ_open p.1 (hγ_Ω i p.2)
      exact ⟨V_c, hVc_o, hpV, hStep⟩
    choose V_c hVc_o hpV hStep using hLoc
    -- Shrink each `V_c p` to a closed ball `B_p ⊆ V_c p` with open interior `U_p` containing `p`!
    have hShrink : ∀ p : Γ, ∃ r_p : ℝ, 0 < r_p ∧ closedBall p.1 r_p ⊆ V_c p := fun p => by
      obtain ⟨r₁, hr₁, hb₁⟩ := Metric.isOpen_iff.mp (hVc_o p) p.1 (hpV p)
      exact ⟨r₁ / 2, half_pos hr₁, (closedBall_subset_ball (half_lt_self hr₁)).trans hb₁⟩
    choose r_p hrp_pos hrp_sub using hShrink
    obtain ⟨F_cov, hFcov⟩ := hΓ_cpt.elim_finite_subcover
      (fun p : Γ => ball p.1 (r_p p)) (fun _ => isOpen_ball)
      (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hrp_pos ⟨x, hx⟩)⟩)
    let L : List Γ := F_cov.toList
    have hL_cov : Γ ⊆ ⋃ p ∈ L, closedBall p.1 (r_p p) := fun x hx => by
      obtain ⟨p, hpF, hxb⟩ := mem_iUnion₂.mp (hFcov hx)
      exact mem_iUnion₂.mpr ⟨_, (Finset.mem_toList.mpr hpF), (ball_subset_closedBall hxb)⟩
    -- Iterate over the finite list `L`!
    suffices hInd : ∀ (l : List Γ) (C_c : SmoothCap4D b) (K_acc : Set M),
        P1BStep2GenericCap orient C_c → IsCompact K_acc → Disjoint (range C_c.disc.core) K_acc →
        ∃ (K_s : Set M) (Φ : SmoothDiffeo4D M) (C_out : SmoothCap4D b),
          IsCompact K_s ∧ K_s ⊆ Ω_safe ∧ (∀ x ∉ K_s, Φ x = x) ∧
          range C_out.disc.framing = Φ '' range C_c.disc.framing ∧
          range C_out.disc.framing ⊆ range C_c.disc.framing ∪ K_s ∧
          range C_out.disc.core = Φ '' range C_c.disc.core ∧
          (∀ u : Euc2, discCoreMap4D C_out.disc u = Φ (discCoreMap4D C_c.disc u)) ∧
          P1BStep2GenericCap orient C_out ∧
          discSelfInterSignSum orient C_out.disc = discSelfInterSignSum orient C_c.disc ∧
          ((C_out.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
            (C_c.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
          Disjoint (range C_out.disc.core) (K_acc ∪ ⋃ p ∈ l, Γ ∩ closedBall p.1 (r_p p)) by
      obtain ⟨K_s, Φ, C₁, hKs_cpt, hKs_sub, hΦ_out, hFr, hFr_s, hCo, hCo_pt, hG₁, hsi₁, hgm₁, hD₁⟩ :=
        hInd L C₀ K_prev hGen₀ hKp_cpt hDisj₀
      refine ⟨K_s, Φ, C₁, hKs_cpt, hKs_sub, hΦ_out, hFr, hFr_s, hCo, hCo_pt, hG₁, hsi₁, hgm₁,
        hD₁.mono_right (union_subset_union Subset.rfl fun x hx => ?_)⟩
      obtain ⟨p, hpL, hxb⟩ := mem_iUnion₂.mp (hL_cov hx)
      exact mem_iUnion₂.mpr ⟨_, hpL, ⟨hx, hxb⟩⟩
    intro l; induction l with
    | nil =>
      intro C_c K_acc hGc _ hDc
      refine ⟨∅, SmoothDiffeo4D.refl M, C_c, isCompact_empty, empty_subset _, fun _ _ => rfl,
        by simp [SmoothDiffeo4D.refl], subset_union_left, by simp [SmoothDiffeo4D.refl],
        fun _ => rfl, hGc, rfl, EventuallyEq.rfl, by simpa using hDc⟩
    | cons p rest ih =>
      intro C_c K_acc hGc hKa_cpt hDc
      obtain ⟨K₁, Φ₁, hK1_cpt, hK1_sub, hΦ1_out, hD1⟩ := hStep p C_c hKa_cpt hDc
      obtain ⟨C₁, hFr1, hFr1_s, hCo1, hCo1_pt, hG1, hsi1, hgm1⟩ :=
        hApply C_c Φ₁ K₁ hK1_cpt hK1_sub hΦ1_out hGc
      let K_acc' : Set M := K_acc ∪ (Γ ∩ closedBall p.1 (r_p p))
      have hKa'_cpt : IsCompact K_acc' :=
        hKa_cpt.union (hΓ_cpt.inter_right isClosed_closedBall)
      have hD1' : Disjoint (range C₁.disc.core) K_acc' :=
        (hCo1 ▸ hD1).mono_right (union_subset_union Subset.rfl (inter_subset_inter_right Γ (hrp_sub p)))
      obtain ⟨K₂, Φ₂, C₂, hK2_cpt, hK2_sub, hΦ2_out, hFr2, hFr2_s, hCo2, hCo2_pt, hG2, hsi2, hgm2, hD2⟩ :=
        ih C₁ K_acc' hG1 hKa'_cpt hD1'
      refine ⟨K₁ ∪ K₂, Φ₁.trans Φ₂, C₂, hK1_cpt.union hK2_cpt, union_subset hK1_sub hK2_sub,
        fun x hx => by change Φ₂ (Φ₁ x) = x; rw [hΦ1_out x (fun h => hx (Or.inl h)), hΦ2_out x (fun h => hx (Or.inr h))],
        by rw [hFr2, hFr1, ← image_comp]; rfl,
        hFr2_s.trans (union_subset (hFr1_s.trans (union_subset subset_union_left (subset_union_left.trans subset_union_right)))
          (subset_union_right.trans subset_union_right)),
        by rw [hCo2, hCo1, ← image_comp]; rfl,
        fun u => by change discCoreMap4D C₂.disc u = Φ₂ (Φ₁ (discCoreMap4D C_c.disc u)); rw [hCo2_pt u, hCo1_pt u],
        hG2, hsi2.trans hsi1, hgm2.trans hgm1, ?_⟩
      refine hD2.mono_right ?_
      rintro x (hxK | hxU)
      · exact Or.inl (Or.inl hxK)
      · rcases mem_iUnion₂.mp hxU with ⟨q, hq, hxq⟩
        rcases List.mem_cons.mp hq with rfl | hqr
        · exact Or.inl (Or.inr hxq)
        · exact Or.inr (mem_iUnion₂.mpr ⟨_, hqr, hxq⟩)
  -- Step 2: Iterate `hOneCurve` over `i : Fin m`!
  have hLoop : ∀ k : ℕ, k ≤ m →
      ∃ (K_s : Set M) (Φ : SmoothDiffeo4D M) (C_k : SmoothCap4D b),
        IsCompact K_s ∧ K_s ⊆ Ω_safe ∧ (∀ x ∉ K_s, Φ x = x) ∧
        range C_k.disc.framing = Φ '' range C.disc.framing ∧
        range C_k.disc.framing ⊆ range C.disc.framing ∪ K_s ∧
        range C_k.disc.core = Φ '' range C.disc.core ∧
        (∀ u : Euc2, discCoreMap4D C_k.disc u = Φ (discCoreMap4D C.disc u)) ∧
        P1BStep2GenericCap orient C_k ∧
        discSelfInterSignSum orient C_k.disc = discSelfInterSignSum orient C.disc ∧
        ((C_k.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
          (C.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
        Disjoint (range C_k.disc.core) (⋃ i : {i : Fin m // i.1 < k}, γ i.1 '' Icc (0 : ℝ) 1) := by
    intro k; induction k with
    | zero =>
      intro _
      refine ⟨∅, SmoothDiffeo4D.refl M, C, isCompact_empty, empty_subset _, fun _ _ => rfl,
        by simp [SmoothDiffeo4D.refl], subset_union_left, by simp [SmoothDiffeo4D.refl],
        fun _ => rfl, hGen, rfl, EventuallyEq.rfl, by simp⟩
    | succ k ih =>
      intro hkm
      obtain ⟨K_k, Φ_k, C_k, hKk_cpt, hKk_sub, hΦk_out, hFrk, hFrk_s, hCok, hCok_pt, hGk, hsik, hgmk, hDk⟩ :=
        ih (Nat.le_of_succ_le hkm)
      let K_prev : Set M := ⋃ i : {i : Fin m // i.1 < k}, γ i.1 '' Icc (0 : ℝ) 1
      have hKp_cpt : IsCompact K_prev :=
        isCompact_iUnion fun i => isCompact_Icc.image_of_continuousOn ((hγ_sm i.1).continuousOn.mono (hIcc_sub i.1))
      obtain ⟨K_n, Φ_n, C_n, hKn_cpt, hKn_sub, hΦn_out, hFrn, hFrn_s, hCon, hCon_pt, hGn, hsin, hgmn, hDn⟩ :=
        hOneCurve ⟨k, hkm⟩ C_k K_prev hGk hKp_cpt hDk
      refine ⟨K_k ∪ K_n, Φ_k.trans Φ_n, C_n, hKk_cpt.union hKn_cpt, union_subset hKk_sub hKn_sub,
        fun x hx => by change Φ_n (Φ_k x) = x; rw [hΦk_out x (fun h => hx (Or.inl h)), hΦn_out x (fun h => hx (Or.inr h))],
        by rw [hFrn, hFrk, ← image_comp]; rfl,
        hFrn_s.trans (union_subset (hFrk_s.trans (union_subset subset_union_left (subset_union_left.trans subset_union_right)))
          (subset_union_right.trans subset_union_right)),
        by rw [hCon, hCok, ← image_comp]; rfl,
        fun u => by change discCoreMap4D C_n.disc u = Φ_n (Φ_k (discCoreMap4D C.disc u)); rw [hCon_pt u, hCok_pt u],
        hGn, hsin.trans hsik, hgmn.trans hgmk, ?_⟩
      refine hDn.mono_right (iUnion_subset fun ⟨i, hi⟩ => ?_)
      by_cases hik : i.1 < k
      · exact (subset_iUnion (fun j : {j : Fin m // j.1 < k} => γ j.1 '' Icc (0 : ℝ) 1) ⟨i, hik⟩).trans subset_union_left
      · have hi_eq : i = ⟨k, hkm⟩ := Fin.ext (by dsimp; omega)
        subst hi_eq; exact subset_union_right
  obtain ⟨K_s, Φ, C', hKs_cpt, hKs_sub, hΦ_out, hFr, hFr_s, hCo, hCo_pt, hG', hsi', hgm', hD'⟩ :=
    hLoop m le_rfl
  exact ⟨K_s, Φ, C', hKs_cpt, hKs_sub, hΦ_out, hFr, hFr_s, hCo, hCo_pt, hG', hsi', hgm',
    hD'.mono_right (iUnion_subset fun i => subset_iUnion (fun j : {j : Fin m // j.1 < m} => γ j.1 '' Icc (0 : ℝ) 1) ⟨i, i.2⟩)⟩

end AmbientCurveAvoidance

/-! ## Section 2 — `P1BStep3Stage2DualSphere` Flat-Patch Shrinking & Transversality Bridge -/

section Stage2DualPatchBridge

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

private lemma ft03a_rem34_sub_chart (C : HandleSites) :
    C.remainingPlane (closedDisk (3 / 4)) ⊆ C.planeChartSource := fun z hz => by
  rw [HandleSites.planeChartSource, C.remainingPlane_iff]
  intro p hp hmem
  exact C.remainingPlane_iff.mp hz p hp (closedDisk_mem.mpr ((closedDisk_mem.mp hmem).trans (by norm_num)))

private lemma ft03a_plane_mem_regInt (S : FramedSurface) {z : ℂ}
    (hz_b : z ∈ ball (0 : ℂ) 1) (hz_r : z ∈ S.sites.remainingPlane (closedDisk (3 / 4))) :
    S.sites.planeInclusion z ∈ S.sites.regularInterior :=
  (S.sites.planeInclusion_regularInterior (ft03a_rem34_sub_chart S.sites hz_r)).mpr
    (mem_ball_zero_iff.mp hz_b)

/-- **Shrunk Clean Flat Patch for Any `P1BStep3Stage2DualSphere` (`p1bStep3_stage2Dual_shrinkPatch`)**:
Rescales `S.F_patch` to a concentric sub-disc `F_sub (u, v) = S.F_patch (r_sub • u, ρ_n • v)`
containing `closedBall S.x_end S.r_hit` inside `OpenD2` (`r_sub ∈ (0, 1)`, `ρ_n ∈ (0, 1]`),
automatically certifying:
- `Disjoint (range F_sub.framing \ range F_sub.core) (T6.Φ '' (dec.r₂ i₁).surface.image)`,
- `F_transv_of_plane` (automatic via `S.F_bij`, `S.z_props`, and `thickenedBase`),
- `M_core_S_only`, `F_sub_disj_h2`, and `M0_disj_h2`! -/
theorem p1bStep3_stage2Dual_shrinkPatch
    {l : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U l)
    (dec : SixLevelTowerDecomp T6.tower) (i₁ : dec.r₁.Outlet)
    (S : P1BStep3Stage2DualSphere T6 dec i₁) :
    ∃ (r_sub ρ_n : ℝ) (b_Fsub : FramedDiskBoundary M OG.obstacleWExt)
      (F_sub : CInfFramedDisc b_Fsub) (z_sub : ClosedD2 → ℂ) (x_end_sub : Euc2),
      0 < r_sub ∧ r_sub < 1 ∧ 0 < ρ_n ∧ ρ_n ≤ 1 ∧
      x_end_sub = r_sub⁻¹ • S.x_end ∧
      x_end_sub ∈ OpenD2 ∧
      (∀ z : Euc4, F_sub.extMap z = S.F_patch.extMap
        (euc2ProdToEuc4 (r_sub • (euc4ToEuc2Prod z).1, ρ_n • (euc4ToEuc2Prod z).2))) ∧
      (∀ (u : ClosedD2) (hu : r_sub • u.1 ∈ ClosedD2), z_sub u = S.z_patch ⟨r_sub • u.1, hu⟩) ∧
      Function.Injective F_sub.framing ∧
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (F_sub.extMap (handleToEuc4 p)) ∘ F_sub.extMap) (handleToEuc4 p))) ∧
      range F_sub.framing ⊆ range S.F_patch.framing ∧
      Disjoint (range F_sub.framing \ range F_sub.core) (T6.Φ '' (dec.r₂ i₁).surface.image) ∧
      Disjoint (range F_sub.framing) (T6.baseCarrier \ T6.Φ '' (dec.r₂ i₁).surface.image) ∧
      Disjoint (range F_sub.framing) (T6.Φ '' ⋃ i₂ : (dec.r₂ i₁).Outlet, (dec.h₂ i₁ i₂).support) ∧
      Disjoint (range S.M0.disc.framing) (T6.Φ '' ⋃ i₂ : (dec.r₂ i₁).Outlet, (dec.h₂ i₁ i₂).support) ∧
      (∀ x : ClosedD2,
        z_sub x ∈ ball (0 : ℂ) 1 ∩ (dec.r₂ i₁).surface.sites.remainingPlane (closedDisk (3 / 4)) ∧
        F_sub.core x = T6.Φ ((dec.r₂ i₁).surface.parametrization ((dec.r₂ i₁).surface.sites.planeInclusion (z_sub x)))) ∧
      (∀ (α : Euc2 → M) (y x : Euc2) (hx : x ∈ OpenD2),
        α y = discCoreMap4D F_sub x →
        manifoldTransverseSign4D P.orient α
          (fun u => p1bStep2_planeChartMap (dec.r₂ i₁).surface T6.Φ (euc2ProdToEuc4 (u, 0)))
          y (complexToEuc2CLE_A8 (z_sub ⟨x, ball_subset_closedBall hx⟩)) ≠ 0 →
        manifoldTransverseSign4D P.orient α (discCoreMap4D F_sub) y x ≠ 0) ∧
      discCoreMap4D S.M0.disc 0 = discCoreMap4D F_sub x_end_sub ∧
      manifoldTransverseSign4D P.orient (discCoreMap4D F_sub) (discCoreMap4D S.M0.disc) x_end_sub 0 ≠ 0 ∧
      (∀ w u : ClosedD2, S.M0.disc.core w = F_sub.core u → (w : Euc2) = 0 ∧ u.1 = x_end_sub) ∧
      (∀ w : ClosedD2, S.M0.disc.core w ∈ T6.Φ '' (dec.r₂ i₁).surface.image → (w : Euc2) = 0) ∧
      S.F_patch.core '' {u : ClosedD2 | (u : Euc2) ∈ ball S.x_end S.r_hit} ⊆ range F_sub.core := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    (((isCompact_sphere (0 : Euc2) 1).isClosed.preimage (continuous_subtype_val.comp continuous_fst) :
      IsClosed attachingRegion).isCompact)
  let surf := (dec.r₂ i₁).surface
  have hh1_sub_t : (dec.h₁ i₁).support ⊆ T6.tower.support := fun x hx => by
    rw [dec.eq₁]; exact Tower.child_subset dec.h₁ i₁ hx
  have hh1_sub_W : (dec.h₁ i₁).support ⊆ T6.W :=
    hh1_sub_t.trans (subset_union_left.trans T6.base_sub)
  have hr2_sub_W : surf.image ⊆ T6.W :=
    (subset_union_left.trans (p1bStep3_h1_support_eq_r2_union_h2 dec i₁).symm.subset).trans hh1_sub_W
  -- Step 1: Pick `r_sub ∈ (0, 1)` so `closedBall S.x_end S.r_hit ⊆ ball 0 r_sub`.
  have hBall_lt1 : ∀ u ∈ closedBall S.x_end S.r_hit, ‖u‖ < 1 := fun u hu =>
    mem_ball_zero_iff.mp (S.x_end_open.2 hu)
  obtain ⟨u_max, hu_max_mem, hu_max⟩ :=
    (isCompact_closedBall S.x_end S.r_hit).exists_isMaxOn
      ⟨S.x_end, mem_closedBall_self S.hr_hit.le⟩ continuous_norm.continuousOn
  have hmax_lt1 : ‖u_max‖ < 1 := hBall_lt1 u_max hu_max_mem
  let r_sub : ℝ := max (1 / 2) ((‖u_max‖ + 1) / 2)
  have hrsub_pos : 0 < r_sub := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hrsub_lt1 : r_sub < 1 := max_lt (by norm_num) (by linarith)
  have hBall_rsub : closedBall S.x_end S.r_hit ⊆ ball (0 : Euc2) r_sub := fun u hu => by
    rw [mem_ball_zero_iff]
    have hle : ‖u‖ ≤ ‖u_max‖ := hu_max hu
    have h2 : (‖u_max‖ + 1) / 2 ≤ r_sub := le_max_right _ _
    linarith
  have hxend_lt : ‖S.x_end‖ < r_sub :=
    mem_ball_zero_iff.mp (hBall_rsub (mem_closedBall_self S.hr_hit.le))
  let x_end_sub : Euc2 := r_sub⁻¹ • S.x_end
  have hxend_sub_open : x_end_sub ∈ OpenD2 := by
    rw [mem_ball_zero_iff]; dsimp [x_end_sub]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrsub_pos.le), inv_mul_lt_iff₀ hrsub_pos, mul_one]
    exact hxend_lt
  -- Step 2: Find `ρ_n ∈ (0, 1]` so `S.F_patch (u, v)` (`‖u‖ ≤ r_sub, ‖v‖ ≤ ρ_n`) avoids
  -- `K_rem := T6.Φ '' surf.image \ (S.F_patch.core '' {u | u.1 ∈ OpenD2})`!
  let O_z : Set ℂ := S.z_patch '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2}
  have hOz_sub_src : O_z ⊆ surf.sites.planeChartSource := by
    rintro _ ⟨u, _, rfl⟩; exact ft03a_rem34_sub_chart surf.sites (S.z_props u).1.2
  have hOpl_open : IsOpen (surf.sites.planeInclusion '' O_z) :=
    (surf.sites.diffeoOn_planeInclusion.mono hOz_sub_src).image S.z_open_img
  have hSurf_rem_cpt : IsCompact (surf.sites.surface \ (surf.sites.planeInclusion '' O_z)) :=
    surf.sites.isCompact_surface.diff hOpl_open
  let K_rem : Set M := T6.Φ '' (surf.parametrization '' (surf.sites.surface \ (surf.sites.planeInclusion '' O_z)))
  have hKrem_cpt : IsCompact K_rem :=
    (hSurf_rem_cpt.image_of_continuousOn (surf.embeddingOn_parametrization.cont.mono sdiff_subset)).image_of_continuousOn
      (T6.smooth.continuousOn.mono ((image_mono sdiff_subset).trans hr2_sub_W))
  have hKrem_eq : K_rem = T6.Φ '' surf.image \ (S.F_patch.core '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2}) := by
    ext y; constructor
    · rintro ⟨_, ⟨s, ⟨hs_s, hs_no⟩, rfl⟩, rfl⟩
      refine ⟨mem_image_of_mem _ (mem_image_of_mem _ hs_s), ?_⟩
      rintro ⟨u, hu_o, hu_eq⟩
      rw [(S.z_props u).2] at hu_eq
      have hz := (S.z_props u).1
      have hzs : surf.sites.planeInclusion (S.z_patch u) ∈ surf.sites.surface :=
        (surf.sites.planeInclusion_mem_surface_iff (ft03a_rem34_sub_chart surf.sites hz.2)).mpr
          (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp hz.1).le)
      have hs_eq := surf.embeddingOn_parametrization.injOn hzs hs_s
        (T6.injective (hr2_sub_W (mem_image_of_mem _ hzs)) (hr2_sub_W (mem_image_of_mem _ hs_s)) hu_eq)
      exact hs_no ⟨S.z_patch u, ⟨u, hu_o, rfl⟩, hs_eq⟩
    · rintro ⟨⟨_, ⟨s, hs_s, rfl⟩, rfl⟩, hy_no⟩
      refine ⟨surf.parametrization s, ⟨s, ⟨hs_s, ?_⟩, rfl⟩, rfl⟩
      rintro ⟨_, ⟨u, hu_o, rfl⟩, hs_eq⟩
      exact hy_no ⟨u, hu_o, (S.z_props u).2.trans (by rw [hs_eq])⟩
  let K_u0 : Set Euc4 := euc2ProdToEuc4 '' (closedBall (0 : Euc2) r_sub ×ˢ {(0 : Euc2)})
  have hKu0_cpt : IsCompact K_u0 :=
    ((isCompact_closedBall (0 : Euc2) r_sub).prod isCompact_singleton).image euc2ProdToEuc4CLM.continuous
  have hKu0_disj : K_u0 ⊆ S.F_patch.extMap ⁻¹' K_remᶜ := by
    rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩ hmem
    have hv0 : v = 0 := hv; subst hv0
    have hu_o : u ∈ OpenD2 := mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hu).trans_lt hrsub_lt1)
    let uD : ClosedD2 := ⟨u, ball_subset_closedBall hu_o⟩
    have hpt : S.F_patch.extMap (euc2ProdToEuc4 (u, 0)) = S.F_patch.core uD :=
      S.F_patch.extMap_eq (uD, ⟨0, mem_closedBall_self zero_le_one⟩)
    rw [hKrem_eq] at hmem
    exact hmem.2 ⟨uD, hu_o, hpt.symm⟩
  obtain ⟨η_n, hηn_pos, hηn_sub⟩ :=
    hKu0_cpt.exists_thickening_subset_open
      (hKrem_cpt.isClosed.isOpen_compl.preimage S.F_patch.contMDiff_extMap.continuous) hKu0_disj
  let ρ_n : ℝ := min 1 (η_n / 2)
  have hρn_pos : 0 < ρ_n := lt_min zero_lt_one (half_pos hηn_pos)
  have hρn_le1 : ρ_n ≤ 1 := min_le_left _ _
  -- Step 3: Build `b_Fsub`, `F_sub`, `z_sub`!
  let scaleF : Euc4 →L[ℝ] Euc4 :=
    euc2ProdToEuc4CLM.comp ((r_sub • euc4FstCLM).prod (ρ_n • euc4SndCLM))
  have hscaleF_apply (z : Euc4) :
      scaleF z = euc2ProdToEuc4 (r_sub • (euc4ToEuc2Prod z).1, ρ_n • (euc4ToEuc2Prod z).2) := rfl
  have hscaleF_bij : Function.Bijective scaleF := by
    let invF : Euc4 →L[ℝ] Euc4 :=
      euc2ProdToEuc4CLM.comp ((r_sub⁻¹ • euc4FstCLM).prod (ρ_n⁻¹ • euc4SndCLM))
    have hinv_apply (z : Euc4) :
        invF z = euc2ProdToEuc4 (r_sub⁻¹ • (euc4ToEuc2Prod z).1, ρ_n⁻¹ • (euc4ToEuc2Prod z).2) := rfl
    refine ⟨Function.LeftInverse.injective (g := invF) fun z => ?_,
      Function.RightInverse.surjective (g := invF) fun z => ?_⟩
    · rw [hinv_apply, hscaleF_apply, euc4ToEuc2Prod_euc2ProdToEuc4]
      simp [smul_smul, inv_mul_cancel₀ hrsub_pos.ne', inv_mul_cancel₀ hρn_pos.ne', euc2ProdToEuc4_euc4ToEuc2Prod]
    · rw [hscaleF_apply, hinv_apply, euc4ToEuc2Prod_euc2ProdToEuc4]
      simp [smul_smul, mul_inv_cancel₀ hrsub_pos.ne', mul_inv_cancel₀ hρn_pos.ne', euc2ProdToEuc4_euc4ToEuc2Prod]
  let mapH : StandardHandle → StandardHandle := fun p =>
    (⟨r_sub • p.1.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg hrsub_pos.le]; nlinarith [mem_closedBall_zero_iff.mp p.1.2])⟩,
     ⟨ρ_n • p.2.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg hρn_pos.le]; nlinarith [mem_closedBall_zero_iff.mp p.2.2])⟩)
  have hmapH_eq (p : StandardHandle) : scaleF (handleToEuc4 p) = handleToEuc4 (mapH p) := by
    rw [hscaleF_apply]
    change euc2ProdToEuc4 (r_sub • (euc4ToEuc2Prod (euc2ProdToEuc4 (p.1.1, p.2.1))).1,
      ρ_n • (euc4ToEuc2Prod (euc2ProdToEuc4 (p.1.1, p.2.1))).2) = _
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]; rfl
  have hmapH_inj : Injective mapH := fun p₁ p₂ hEq => by
    have h1 := congrArg (fun q : StandardHandle => q.1.1) hEq
    have h2 := congrArg (fun q : StandardHandle => q.2.1) hEq
    exact Prod.ext (Subtype.ext (smul_right_injective Euc2 hrsub_pos.ne' h1))
      (Subtype.ext (smul_right_injective Euc2 hρn_pos.ne' h2))
  let b_Fsub : FramedDiskBoundary M OG.obstacleWExt :=
    { map := fun p => S.F_patch.framing (mapH p.1)
      isEmbedding := by
        have hcont : Continuous (fun p : attachingRegion => S.F_patch.framing (mapH p.1)) :=
          S.F_patch.framing.continuous.comp
            (((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).const_smul r_sub).subtype_mk _
              |>.prodMk
              (((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).const_smul ρ_n).subtype_mk _))
        have hinj : Injective (fun p : attachingRegion => S.F_patch.framing (mapH p.1)) :=
          fun p₁ p₂ hEq => Subtype.ext (hmapH_inj (S.F_inj hEq))
        exact (hcont.isClosedEmbedding hinj).isEmbedding
      disjoint_obstacle := disjoint_left.mpr fun _ hp hK => by
        rcases hp with ⟨p, rfl⟩; exact disjoint_left.mp S.F_patch.disjoint_K (mem_range_self _) hK }
  let F_sub : CInfFramedDisc b_Fsub :=
    { framing := ⟨fun p => S.F_patch.framing (mapH p),
        S.F_patch.framing.continuous.comp
          (((continuous_subtype_val.comp continuous_fst).const_smul r_sub).subtype_mk _
            |>.prodMk
            (((continuous_subtype_val.comp continuous_snd).const_smul ρ_n).subtype_mk _))⟩
      agrees_boundary := fun _ => rfl
      disjoint_K := disjoint_left.mpr fun _ hp hK => by
        rcases hp with ⟨p, rfl⟩; exact disjoint_left.mp S.F_patch.disjoint_K (mem_range_self _) hK
      locally_injective := fun p => ⟨Set.univ, Filter.univ_mem, fun a _ b _ h => hmapH_inj (S.F_inj h)⟩
      extMap := S.F_patch.extMap ∘ scaleF
      contMDiff_extMap := S.F_patch.contMDiff_extMap.comp scaleF.contDiff.contMDiff
      extMap_eq := fun p => by
        change S.F_patch.extMap (scaleF (handleToEuc4 p)) = S.F_patch.framing (mapH p)
        rw [hmapH_eq, S.F_patch.extMap_eq] }
  have hFsub_core_eq (u : ClosedD2) : F_sub.core u = S.F_patch.core ⟨r_sub • u.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg hrsub_pos.le]; nlinarith [mem_closedBall_zero_iff.mp u.2])⟩ := by
    change S.F_patch.framing (mapH (u, ⟨0, mem_closedBall_self zero_le_one⟩)) =
      S.F_patch.framing (_, ⟨0, mem_closedBall_self zero_le_one⟩)
    congr 1; exact Prod.ext rfl (Subtype.ext (smul_zero ρ_n))
  let z_sub : ClosedD2 → ℂ := fun u =>
    S.z_patch ⟨r_sub • u.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg hrsub_pos.le]; nlinarith [mem_closedBall_zero_iff.mp u.2])⟩
  have hFsub_inj : Injective F_sub.framing := fun p₁ p₂ hEq => hmapH_inj (S.F_inj hEq)
  have hFsub_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (F_sub.extMap (handleToEuc4 p)) ∘ F_sub.extMap) (handleToEuc4 p)) := fun p => by
    have hd : DifferentiableAt ℝ (chartAt Euc4 (S.F_patch.extMap (handleToEuc4 (mapH p))) ∘ S.F_patch.extMap)
        (handleToEuc4 (mapH p)) :=
      (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := S.F_patch.extMap (handleToEuc4 (mapH p)))).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp (handleToEuc4 (mapH p))
          S.F_patch.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
    have hd' : DifferentiableAt ℝ (chartAt Euc4 (S.F_patch.extMap (scaleF (handleToEuc4 p))) ∘ S.F_patch.extMap)
        (scaleF (handleToEuc4 p)) := by rw [hmapH_eq p]; exact hd
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (S.F_patch.extMap (scaleF (handleToEuc4 p))) ∘
      S.F_patch.extMap) ∘ scaleF) (handleToEuc4 p))
    rw [(hd'.hasFDerivAt.comp (handleToEuc4 p) scaleF.hasFDerivAt).fderiv, hmapH_eq p]
    exact (S.F_bij (mapH p)).comp hscaleF_bij
  have hFsub_rng : range F_sub.framing ⊆ range S.F_patch.framing := by
    rintro _ ⟨p, rfl⟩; exact mem_range_self (mapH p)
  have hFsub_off_disj : Disjoint (range F_sub.framing \ range F_sub.core) (T6.Φ '' surf.image) := by
    rw [disjoint_left]; rintro _ ⟨⟨p, rfl⟩, hncore⟩ hS
    have hp2_ne : p.2.1 ≠ 0 := fun h0 => hncore ⟨p.1, by
      change F_sub.framing (p.1, ⟨0, mem_closedBall_self zero_le_one⟩) = F_sub.framing p
      congr 1; exact Prod.ext rfl (Subtype.ext h0.symm)⟩
    have hnot_rem : F_sub.framing p ∉ K_rem := by
      change S.F_patch.framing (mapH p) ∉ K_rem
      rw [← S.F_patch.extMap_eq (mapH p)]
      refine hηn_sub (Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (r_sub • p.1.1, 0),
        ⟨(r_sub • p.1.1, 0), ⟨mem_closedBall_zero_iff.mpr (by
          rw [norm_smul, Real.norm_of_nonneg hrsub_pos.le]; nlinarith [mem_closedBall_zero_iff.mp p.1.2]), rfl⟩, rfl⟩, ?_⟩)
      rw [dist_eq_norm]
      have hle := norm_euc2ProdToEuc4_sub_le (r_sub • p.1.1) (ρ_n • p.2.1) (r_sub • p.1.1) 0
      rw [sub_self, norm_zero, zero_add, sub_zero, norm_smul, Real.norm_of_nonneg hρn_pos.le] at hle
      exact hle.trans_lt (by nlinarith [mem_closedBall_zero_iff.mp p.2.2, min_le_right (1 : ℝ) (η_n / 2)])
    rw [hKrem_eq] at hnot_rem
    have hInOpen : F_sub.framing p ∈ S.F_patch.core '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2} := by
      by_contra hno; exact hnot_rem ⟨hS, hno⟩
    obtain ⟨u, _, huEq⟩ := hInOpen
    have hEq_h : mapH p = (u, ⟨0, mem_closedBall_self zero_le_one⟩) := S.F_inj huEq.symm
    have h2 : ρ_n • p.2.1 = 0 := congrArg (fun q : StandardHandle => q.2.1) hEq_h
    exact hp2_ne (smul_right_injective Euc2 hρn_pos.ne' (by simpa using h2))
  have hFsub_disj_other : Disjoint (range F_sub.framing) (T6.baseCarrier \ T6.Φ '' surf.image) :=
    S.F_disj_other_base.mono_left hFsub_rng
  have hFsub_core_reg : range F_sub.core ⊆ T6.Φ '' (surf.parametrization '' surf.sites.regularInterior) := by
    rintro _ ⟨u, rfl⟩
    rw [hFsub_core_eq u, (S.z_props _).2]
    exact mem_image_of_mem _ (mem_image_of_mem _ (ft03a_plane_mem_regInt surf (S.z_props _).1.1 (S.z_props _).1.2))
  have hFsub_disj_h2 : Disjoint (range F_sub.framing) (T6.Φ '' ⋃ i₂ : (dec.r₂ i₁).Outlet, (dec.h₂ i₁ i₂).support) := by
    rw [disjoint_left]; intro y hyF hyh2
    have hy_base : y ∈ T6.baseCarrier := by
      rcases hyh2 with ⟨z, hz, rfl⟩
      exact Or.inl ⟨z, Or.inl (by
        rw [dec.eq₁]; exact Tower.child_subset dec.h₁ i₁
          ((p1bStep3_h1_support_eq_r2_union_h2 dec i₁).symm.subset (Or.inr hz))), rfl⟩
    by_cases hyS : y ∈ T6.Φ '' surf.image
    · by_cases hyC : y ∈ range F_sub.core
      · exact disjoint_left.mp (p1bStep3_h2_disj_r2_regInt T6 dec i₁) hyh2 (hFsub_core_reg hyC)
      · exact disjoint_left.mp hFsub_off_disj ⟨hyF, hyC⟩ hyS
    · exact disjoint_left.mp hFsub_disj_other hyF ⟨hy_base, hyS⟩
  have hM0_disj_h2 : Disjoint (range S.M0.disc.framing) (T6.Φ '' ⋃ i₂ : (dec.r₂ i₁).Outlet, (dec.h₂ i₁ i₂).support) := by
    rw [disjoint_left]; rintro _ ⟨p, rfl⟩ hyh2
    have hp_base : S.M0.disc.framing p ∈ T6.baseCarrier := by
      rcases hyh2 with ⟨z, hz, hEq⟩
      rw [← hEq]
      exact Or.inl ⟨z, Or.inl (by
        rw [dec.eq₁]; exact Tower.child_subset dec.h₁ i₁
          ((p1bStep3_h1_support_eq_r2_union_h2 dec i₁).symm.subset (Or.inr hz))), rfl⟩
    obtain ⟨u, _, huEq⟩ := S.M_base_loc p hp_base
    have hreg : S.F_patch.core u ∈ T6.Φ '' (surf.parametrization '' surf.sites.regularInterior) := by
      rw [(S.z_props u).2]
      exact mem_image_of_mem _ (mem_image_of_mem _ (ft03a_plane_mem_regInt surf (S.z_props u).1.1 (S.z_props u).1.2))
    exact disjoint_left.mp (p1bStep3_h2_disj_r2_regInt T6 dec i₁) hyh2 (huEq ▸ hreg)
  -- Step 4: Prove `F_transv_of_plane` automatically via `p1bStep2_framedSurface_planeChart`!
  have hF_transv_plane : ∀ (α : Euc2 → M) (y x : Euc2) (hx : x ∈ OpenD2),
      α y = discCoreMap4D F_sub x →
      manifoldTransverseSign4D P.orient α
        (fun u => p1bStep2_planeChartMap surf T6.Φ (euc2ProdToEuc4 (u, 0)))
        y (complexToEuc2CLE_A8 (z_sub ⟨x, ball_subset_closedBall hx⟩)) ≠ 0 →
      manifoldTransverseSign4D P.orient α (discCoreMap4D F_sub) y x ≠ 0 := by
    intro α y x hx hEq hSgn
    let xD : ClosedD2 := ⟨x, ball_subset_closedBall hx⟩
    let u0 : Euc2 := complexToEuc2CLE_A8 (z_sub xD)
    have hz_p := (S.z_props ⟨r_sub • x, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg hrsub_pos.le]; nlinarith [mem_ball_zero_iff.mp hx])⟩).1
    have hUpl_o : IsOpen (complexToEuc2CLE_A8.symm ⁻¹' (ball (0 : ℂ) 1 ∩ surf.sites.remainingPlane (closedDisk (3 / 4)))) := by
      have hcomp : IsCompact (⋃ p ∈ surf.sites.sites, p.parametrize '' closedDisk (3 / 4)) :=
        surf.sites.finite.isCompact_biUnion fun p _ => (isCompact_closedDisk _).image p.continuous_parametrize
      exact (isOpen_ball.inter hcomp.isClosed.isOpen_compl).preimage complexToEuc2CLE_A8.symm.continuous
    obtain ⟨δ_k, hδk_pos, hδk_sub⟩ := Metric.isOpen_iff.mp hUpl_o u0 (by simpa [u0, z_sub, xD] using hz_p)
    let K_loc : Set Euc2 := closedBall u0 (δ_k / 2)
    have hKloc_sub : K_loc ⊆ complexToEuc2CLE_A8.symm ⁻¹' (ball (0 : ℂ) 1 ∩ surf.sites.remainingPlane (closedDisk (3 / 4))) :=
      (closedBall_subset_ball (half_lt_self hδk_pos)).trans hδk_sub
    obtain ⟨W_pl, inv_pl, r_pl, hrpl_pos, hWpl_o, hFWpl_o, hFpl_cd, hinvpl_cd, hpl_left, hpl_right, _, _, hpl_box⟩ :=
      p1bStep2_framedSurface_planeChart surf T6.openW T6.smooth T6.injective T6.regular hr2_sub_W
        (isCompact_closedBall u0 (δ_k / 2))
        (fun u hu => ft03a_rem34_sub_chart surf.sites (hKloc_sub hu).2)
        (fun u hu => by
          have hlt := mem_ball_zero_iff.mp (hKloc_sub hu).1
          rw [complexToEuc2CLE_A8_symm_norm] at hlt; exact hlt.le)
    -- Locally near `x`, `discCoreMap4D F_sub w = planeChartMap (ψ w, 0)` where `ψ w = (inv_pl (discCoreMap4D F_sub w)).1`!
    let ψ : Euc2 → Euc2 := fun w => (euc4ToEuc2Prod (inv_pl (discCoreMap4D F_sub w))).1
    have hFsub_core_cd : ContMDiff (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D F_sub) :=
      F_sub.contMDiff_extMap.comp (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff
    have hFx_in : discCoreMap4D F_sub x ∈ p1bStep2_planeChartMap surf T6.Φ '' W_pl := by
      refine ⟨euc2ProdToEuc4 (u0, 0), hpl_box u0 (mem_closedBall_self (half_pos hδk_pos).le) 0 (by simpa using hrpl_pos), ?_⟩
      rw [discCoreMap4D_eq_core F_sub xD, hFsub_core_eq xD]
      change T6.Φ (surf.parametrization (surf.sites.planeInclusion (complexToEuc2CLE_A8.symm u0))) = _
      simp only [u0, complexToEuc2CLE_A8.symm_apply_apply]
      exact (S.z_props _).2.symm
    have hψ_at_x : ψ x = u0 := by
      dsimp only [ψ]
      have hFx_eq : discCoreMap4D F_sub x = p1bStep2_planeChartMap surf T6.Φ (euc2ProdToEuc4 (u0, 0)) := by
        rw [discCoreMap4D_eq_core F_sub xD, hFsub_core_eq xD]
        change _ = T6.Φ (surf.parametrization (surf.sites.planeInclusion (complexToEuc2CLE_A8.symm u0)))
        simp only [u0, complexToEuc2CLE_A8.symm_apply_apply]
        exact (S.z_props _).2
      rw [hFx_eq, hpl_left _ (hpl_box u0 (mem_closedBall_self (half_pos hδk_pos).le) 0 (by simpa using hrpl_pos)),
        euc4ToEuc2Prod_euc2ProdToEuc4]
    have hψ_diff : DifferentiableAt ℝ ψ x := by
      have hinv_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ inv_pl (discCoreMap4D F_sub x) :=
        hinvpl_cd.contMDiffAt (hFWpl_o.mem_nhds hFx_in)
      exact (euc4FstCLM.contDiff.contMDiff.contMDiffAt.comp x (hinv_at.comp x hFsub_core_cd.contMDiffAt)
        |> contMDiffAt_iff_contDiffAt.mp).differentiableAt (by simp)
    -- On a neighborhood of `x`, `discCoreMap4D F_sub w = planeChartMap (ψ w, 0)`!
    have hEv_factor : discCoreMap4D F_sub =ᶠ[𝓝 x]
        (fun u => p1bStep2_planeChartMap surf T6.Φ (euc2ProdToEuc4 (u, 0))) ∘ ψ := by
      let g_z : Euc2 → Euc2 := fun w =>
        if hw : w ∈ ClosedD2 then complexToEuc2CLE_A8 (z_sub ⟨w, hw⟩) else 0
      have hgz_x : g_z x = u0 := by
        dsimp only [g_z, u0, xD]; simp [ball_subset_closedBall hx]
      have hgz_cont : ContinuousAt g_z x := by
        have h1 : Continuous (fun w : ClosedD2 => complexToEuc2CLE_A8 (z_sub w)) :=
          complexToEuc2CLE_A8.continuous.comp (S.z_cont.comp
            (((continuous_subtype_val.const_smul r_sub).subtype_mk _)))
        have h2 : ContinuousAt (fun w : ClosedD2 => complexToEuc2CLE_A8 (z_sub w)) xD := h1.continuousAt
        rw [Metric.continuousAt_iff] at h2 ⊢
        intro ε_c hεc
        obtain ⟨δ_c, hδc, hmap⟩ := h2 ε_c hεc
        refine ⟨min δ_c (1 - ‖x‖), lt_min hδc (by linarith [mem_ball_zero_iff.mp hx]), fun w hw => ?_⟩
        have hwD : w ∈ ClosedD2 := mem_closedBall_zero_iff.mpr (by
          have h1' : ‖w - x‖ < 1 - ‖x‖ := (Metric.mem_ball.mp hw).trans_le (min_le_right _ _)
          have htri := norm_add_le (w - x) x; rw [sub_add_cancel] at htri; linarith)
        have hwx : dist (⟨w, hwD⟩ : ClosedD2) xD < δ_c :=
          lt_of_lt_of_le hw (min_le_left _ _)
        rw [hgz_x]; dsimp only [g_z]; simp only [hwD, ↓reduceDIte]
        exact hmap hwx
      filter_upwards [isOpen_ball.mem_nhds hx,
        hgz_cont.preimage_mem_nhds (isOpen_ball.mem_nhds (by rw [hgz_x]; exact mem_ball_self (half_pos hδk_pos)))] with w hw_o hw_gz
      have hwD : w ∈ ClosedD2 := ball_subset_closedBall hw_o
      have hgw_K : g_z w ∈ K_loc := ball_subset_closedBall hw_gz
      have hgw_eq : g_z w = complexToEuc2CLE_A8 (z_sub ⟨w, hwD⟩) := by dsimp only [g_z]; simp [hwD]
      have hFw_eq : discCoreMap4D F_sub w = p1bStep2_planeChartMap surf T6.Φ (euc2ProdToEuc4 (g_z w, 0)) := by
        rw [discCoreMap4D_eq_core F_sub ⟨w, hwD⟩, hFsub_core_eq ⟨w, hwD⟩, hgw_eq]
        change S.F_patch.core _ = T6.Φ (surf.parametrization (surf.sites.planeInclusion (complexToEuc2CLE_A8.symm (complexToEuc2CLE_A8 (z_sub ⟨w, hwD⟩)))))
        rw [complexToEuc2CLE_A8.symm_apply_apply]; exact (S.z_props _).2
      have hψw : ψ w = g_z w := by
        dsimp only [ψ]
        rw [hFw_eq, hpl_left _ (hpl_box (g_z w) hgw_K 0 (by simpa using hrpl_pos)), euc4ToEuc2Prod_euc2ProdToEuc4]
      change discCoreMap4D F_sub w = p1bStep2_planeChartMap surf T6.Φ (euc2ProdToEuc4 (ψ w, 0))
      rw [hψw]; exact hFw_eq
    -- Since `fderiv (chart ∘ discCoreMap4D F_sub) x` is injective (`hFsub_bij`), `fderiv ℝ ψ x` is injective hence bijective!
    let e_x := chartAt Euc4 (discCoreMap4D F_sub x)
    have hPl_at : DifferentiableAt ℝ (e_x ∘ fun u => p1bStep2_planeChartMap surf T6.Φ (euc2ProdToEuc4 (u, 0))) u0 := by
      have hF_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (p1bStep2_planeChartMap surf T6.Φ) (euc2ProdToEuc4 (u0, 0)) :=
        hFpl_cd.contMDiffAt (hWpl_o.mem_nhds (hpl_box u0 (mem_closedBall_self (half_pos hδk_pos).le) 0 (by simpa using hrpl_pos)))
      have hpt_eq : p1bStep2_planeChartMap surf T6.Φ (euc2ProdToEuc4 (u0, 0)) = discCoreMap4D F_sub x := by
        rw [← hψ_at_x]; exact hEv_factor.eq_of_nhds.symm
      have hsrc_u0 : p1bStep2_planeChartMap surf T6.Φ (euc2ProdToEuc4 (u0, 0)) ∈ e_x.source := by
        rw [hpt_eq]; exact mem_chart_source Euc4 _
      exact (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := discCoreMap4D F_sub x)).contMDiffAt
          (e_x.open_source.mem_nhds hsrc_u0)).comp u0
          (hF_at.comp u0 (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contDiffAt.contMDiffAt))).differentiableAt (by simp)
    have hChain : fderiv ℝ (e_x ∘ discCoreMap4D F_sub) x =
        (fderiv ℝ (e_x ∘ fun u => p1bStep2_planeChartMap surf T6.Φ (euc2ProdToEuc4 (u, 0))) u0).comp (fderiv ℝ ψ x) := by
      rw [(hEv_factor.fun_comp e_x).fderiv_eq]
      have hPl_at' : DifferentiableAt ℝ (e_x ∘ fun u => p1bStep2_planeChartMap surf T6.Φ (euc2ProdToEuc4 (u, 0))) (ψ x) := by
        rw [hψ_at_x]; exact hPl_at
      have hcomp := (hPl_at'.hasFDerivAt.comp x hψ_diff.hasFDerivAt).fderiv
      rw [hψ_at_x] at hcomp; exact hcomp
    have hFsub_imm : Injective (fderiv ℝ (e_x ∘ discCoreMap4D F_sub) x) := by
      let incl : Euc2 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp ((ContinuousLinearMap.id ℝ Euc2).prod 0)
      have hdE : DifferentiableAt ℝ (e_x ∘ F_sub.extMap) (euc2ProdToEuc4 (x, 0)) :=
        (contMDiffAt_iff_contDiffAt.mp
          (((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := discCoreMap4D F_sub x)).contMDiffAt
            (e_x.open_source.mem_nhds (mem_chart_source Euc4 _))).comp (euc2ProdToEuc4 (x, 0))
            F_sub.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
      change Injective (fderiv ℝ ((e_x ∘ F_sub.extMap) ∘ incl) x)
      rw [(hdE.hasFDerivAt.comp x incl.hasFDerivAt).fderiv]
      exact (hFsub_bij (xD, ⟨0, mem_closedBall_self zero_le_one⟩)).1.comp fun a b hab => by
        simpa [incl, euc2ProdToEuc4CLM] using congrArg (fun z => (euc4ToEuc2Prod z).1) hab
    have hψ_inj : Injective (fderiv ℝ ψ x) := fun a b hab =>
      hFsub_imm (by rw [hChain]; simp [hab])
    have hψ_bij : Function.Bijective (fderiv ℝ ψ x) :=
      ⟨hψ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hψ_inj⟩
    -- Therefore `transverseDiffMap α (discCoreMap4D F_sub) y x` = `transverseDiffMap α plane y u0 ∘ (id ⊕ Dψ(x))`,
    -- so its determinant is `det(Dψ(x)) * det(transverseDiffMap α plane y u0) ≠ 0`!
    have hDet_ne : LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num) (chartAt Euc4 (α y) ∘ α)
        (chartAt Euc4 (α y) ∘ fun u => p1bStep2_planeChartMap surf T6.Φ (euc2ProdToEuc4 (u, 0))) y u0).toLinearMap ≠ 0 := by
      intro h0; apply hSgn
      unfold manifoldTransverseSign4D transverseSign; simp [u0, xD, h0]
    let B1 : Euc4 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp (euc4FstCLM.prod ((fderiv ℝ ψ x).comp euc4SndCLM))
    have hB1_apply (z : Euc4) : B1 z = euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, (fderiv ℝ ψ x) (euc4ToEuc2Prod z).2) := rfl
    have hT_eq : transverseDiffMap (show 2 + 2 = 4 by norm_num) (chartAt Euc4 (α y) ∘ α) (chartAt Euc4 (α y) ∘ discCoreMap4D F_sub) y x =
        (transverseDiffMap (show 2 + 2 = 4 by norm_num) (chartAt Euc4 (α y) ∘ α)
          (chartAt Euc4 (α y) ∘ fun u => p1bStep2_planeChartMap surf T6.Φ (euc2ProdToEuc4 (u, 0))) y u0).comp B1 := by
      have he_eq : chartAt Euc4 (α y) = e_x := by rw [hEq]
      apply ContinuousLinearMap.ext; intro z
      change fderiv ℝ (chartAt Euc4 (α y) ∘ α) y (projLeft _ z) +
          fderiv ℝ (chartAt Euc4 (α y) ∘ discCoreMap4D F_sub) x (projRight _ z) =
        fderiv ℝ (chartAt Euc4 (α y) ∘ α) y (projLeft _ (B1 z)) +
          fderiv ℝ (chartAt Euc4 (α y) ∘ fun u => p1bStep2_planeChartMap surf T6.Φ (euc2ProdToEuc4 (u, 0))) u0 (projRight _ (B1 z))
      have hpl : projLeft (show 2 + 2 = 4 by norm_num) (B1 z) = projLeft (show 2 + 2 = 4 by norm_num) z := by
        rw [hB1_apply]; ext i; fin_cases i <;> rfl
      have hpr : projRight (show 2 + 2 = 4 by norm_num) (B1 z) = (fderiv ℝ ψ x) (projRight (show 2 + 2 = 4 by norm_num) z) := by
        have hpr_z : projRight (show 2 + 2 = 4 by norm_num) z = (euc4ToEuc2Prod z).2 := by ext i; fin_cases i <;> rfl
        rw [hB1_apply, hpr_z]; ext i; fin_cases i <;> rfl
      rw [hpl, hpr, he_eq, hChain]; rfl
    have hB_bij : Function.Bijective B1 := by
      have hinj : Injective B1 := by
        intro a b hab
        have hp := congrArg euc4ToEuc2Prod hab
        rw [hB1_apply, hB1_apply, euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at hp
        exact (Function.LeftInverse.injective euc2ProdToEuc4_euc4ToEuc2Prod)
          (Prod.ext (Prod.mk.inj hp).1 (hψ_bij.1 (Prod.mk.inj hp).2))
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    have hDet'_ne : LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num) (chartAt Euc4 (α y) ∘ α)
        (chartAt Euc4 (α y) ∘ discCoreMap4D F_sub) y x).toLinearMap ≠ 0 := by
      rw [hT_eq]
      change LinearMap.det ((transverseDiffMap (show 2 + 2 = 4 by norm_num) (chartAt Euc4 (α y) ∘ α)
        (chartAt Euc4 (α y) ∘ fun u => p1bStep2_planeChartMap surf T6.Φ (euc2ProdToEuc4 (u, 0))) y u0).toLinearMap.comp B1.toLinearMap) ≠ 0
      rw [LinearMap.det_comp]
      exact mul_ne_zero hDet_ne (p1bStep2_det_ne_zero_of_bijective hB_bij)
    have hcs := P.orient.chartSign_eq_pm_one (chartAt Euc4 (α y))
      (IsManifold.chart_mem_maximalAtlas _) (α y) (mem_chart_source _ _)
    unfold manifoldTransverseSign4D transverseSign
    rcases lt_or_gt_of_ne hDet'_ne with hlt | hgt
    · rcases hcs with hc | hc <;> simp [hc, hlt, not_lt.mpr hlt.le]
    · rcases hcs with hc | hc <;> simp [hc, hgt]
  -- Step 5: Assemble the remaining `M0` hit & uniqueness facts!
  have hM_hit_eq : discCoreMap4D S.M0.disc 0 = discCoreMap4D F_sub x_end_sub := by
    rw [S.M_hit_eq]; change S.F_patch.extMap (euc2ProdToEuc4 (S.x_end, 0)) =
      S.F_patch.extMap (scaleF (euc2ProdToEuc4 (x_end_sub, 0)))
    rw [hscaleF_apply, euc4ToEuc2Prod_euc2ProdToEuc4]
    simp [x_end_sub, smul_smul, mul_inv_cancel₀ hrsub_pos.ne']
  have hM_hit_tr : manifoldTransverseSign4D P.orient (discCoreMap4D F_sub) (discCoreMap4D S.M0.disc) x_end_sub 0 ≠ 0 := by
    have hFun : discCoreMap4D F_sub = fun u => discCoreMap4D S.F_patch (r_sub • u) := by
      funext u; change S.F_patch.extMap (scaleF (euc2ProdToEuc4 (u, 0))) = S.F_patch.extMap (euc2ProdToEuc4 (r_sub • u, 0))
      rw [hscaleF_apply, euc4ToEuc2Prod_euc2ProdToEuc4]; simp
    let e_m := chartAt Euc4 (discCoreMap4D F_sub x_end_sub)
    have hpt_m : discCoreMap4D F_sub x_end_sub = discCoreMap4D S.F_patch S.x_end := by
      rw [← hM_hit_eq, S.M_hit_eq]
    have hsrc_m : discCoreMap4D S.F_patch S.x_end ∈ e_m.source := by
      rw [← hpt_m]; exact mem_chart_source Euc4 _
    have hdF : DifferentiableAt ℝ (e_m ∘ discCoreMap4D S.F_patch) S.x_end :=
      (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := discCoreMap4D F_sub x_end_sub)).contMDiffAt
          (e_m.open_source.mem_nhds hsrc_m)).comp S.x_end
          (S.F_patch.contMDiff_extMap.comp (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff).contMDiffAt)).differentiableAt (by simp)
    have hfd_eq : fderiv ℝ (e_m ∘ discCoreMap4D F_sub) x_end_sub =
        (fderiv ℝ (e_m ∘ discCoreMap4D S.F_patch) S.x_end).comp (r_sub • ContinuousLinearMap.id ℝ Euc2) := by
      rw [hFun]
      have hs : r_sub • x_end_sub = S.x_end := by
        dsimp [x_end_sub]; rw [smul_smul, mul_inv_cancel₀ hrsub_pos.ne', one_smul]
      have hdF' : DifferentiableAt ℝ (e_m ∘ discCoreMap4D S.F_patch) (r_sub • x_end_sub) := by
        rw [hs]; exact hdF
      have hcomp := (hdF'.hasFDerivAt.comp x_end_sub (r_sub • ContinuousLinearMap.id ℝ Euc2).hasFDerivAt).fderiv
      rw [hs] at hcomp; exact hcomp
    let B2 : Euc4 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp ((r_sub • euc4FstCLM).prod euc4SndCLM)
    have hB2_apply (z : Euc4) : B2 z = euc2ProdToEuc4 (r_sub • (euc4ToEuc2Prod z).1, (euc4ToEuc2Prod z).2) := rfl
    have hTD_eq : transverseDiffMap (show 2 + 2 = 4 by norm_num) (e_m ∘ discCoreMap4D F_sub) (e_m ∘ discCoreMap4D S.M0.disc) x_end_sub 0 =
        (transverseDiffMap (show 2 + 2 = 4 by norm_num) (e_m ∘ discCoreMap4D S.F_patch) (e_m ∘ discCoreMap4D S.M0.disc) S.x_end 0).comp B2 := by
      apply ContinuousLinearMap.ext; intro z
      change fderiv ℝ (e_m ∘ discCoreMap4D F_sub) x_end_sub (projLeft _ z) +
          fderiv ℝ (e_m ∘ discCoreMap4D S.M0.disc) 0 (projRight _ z) =
        fderiv ℝ (e_m ∘ discCoreMap4D S.F_patch) S.x_end (projLeft _ (B2 z)) +
          fderiv ℝ (e_m ∘ discCoreMap4D S.M0.disc) 0 (projRight _ (B2 z))
      have hpl : projLeft (show 2 + 2 = 4 by norm_num) (B2 z) = r_sub • projLeft (show 2 + 2 = 4 by norm_num) z := by
        rw [hB2_apply]; ext i; fin_cases i <;> rfl
      have hpr : projRight (show 2 + 2 = 4 by norm_num) (B2 z) = projRight (show 2 + 2 = 4 by norm_num) z := by
        rw [hB2_apply]; ext i; fin_cases i <;> rfl
      rw [hpl, hpr, hfd_eq]; rfl
    have hB_bij : Function.Bijective B2 := by
      have hinj : Injective B2 := by
        intro a b hab
        have hp := congrArg euc4ToEuc2Prod hab
        rw [hB2_apply, hB2_apply, euc4ToEuc2Prod_euc2ProdToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] at hp
        exact (Function.LeftInverse.injective euc2ProdToEuc4_euc4ToEuc2Prod)
          (Prod.ext (smul_right_injective Euc2 hrsub_pos.ne' (Prod.mk.inj hp).1) (Prod.mk.inj hp).2)
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    have hDet0 : LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num) (e_m ∘ discCoreMap4D S.F_patch)
        (e_m ∘ discCoreMap4D S.M0.disc) S.x_end 0).toLinearMap ≠ 0 := by
      intro h0; apply S.M_hit_transv
      unfold manifoldTransverseSign4D transverseSign
      change P.orient.chartSign (chartAt Euc4 (discCoreMap4D S.F_patch S.x_end)) _ * _ = 0
      rw [← hpt_m]; simp [e_m, h0]
    have hDet1 : LinearMap.det (transverseDiffMap (show 2 + 2 = 4 by norm_num) (e_m ∘ discCoreMap4D F_sub)
        (e_m ∘ discCoreMap4D S.M0.disc) x_end_sub 0).toLinearMap ≠ 0 := by
      rw [hTD_eq]
      change LinearMap.det ((transverseDiffMap (show 2 + 2 = 4 by norm_num) (e_m ∘ discCoreMap4D S.F_patch)
        (e_m ∘ discCoreMap4D S.M0.disc) S.x_end 0).toLinearMap.comp B2.toLinearMap) ≠ 0
      rw [LinearMap.det_comp]
      exact mul_ne_zero hDet0 (p1bStep2_det_ne_zero_of_bijective hB_bij)
    have hcs := P.orient.chartSign_eq_pm_one e_m (IsManifold.chart_mem_maximalAtlas _) _ (mem_chart_source _ _)
    unfold manifoldTransverseSign4D transverseSign
    rcases lt_or_gt_of_ne hDet1 with hlt | hgt
    · rcases hcs with hc | hc <;> simp [e_m, hc, hlt, not_lt.mpr hlt.le]
    · rcases hcs with hc | hc <;> simp [e_m, hc, hgt]
  have hM_uniq : ∀ w u : ClosedD2, S.M0.disc.core w = F_sub.core u → (w : Euc2) = 0 ∧ u.1 = x_end_sub := by
    intro w u hEq
    rw [hFsub_core_eq u] at hEq
    obtain ⟨hw0, hu_eq⟩ := S.M_hit_uniq w _ hEq
    refine ⟨hw0, ?_⟩
    change r_sub • u.1 = S.x_end at hu_eq
    dsimp [x_end_sub]; rw [← hu_eq, smul_smul, inv_mul_cancel₀ hrsub_pos.ne', one_smul]
  have hM_core_S_only : ∀ w : ClosedD2, S.M0.disc.core w ∈ T6.Φ '' surf.image → (w : Euc2) = 0 := by
    intro w hw
    have hw_base : S.M0.disc.framing (w, ⟨0, mem_closedBall_self zero_le_one⟩) ∈ T6.baseCarrier := by
      rcases hw with ⟨y, hy, hEq⟩
      change S.M0.disc.core w ∈ T6.baseCarrier; rw [← hEq]
      exact Or.inl ⟨y, Or.inl (by
        rw [dec.eq₁]; exact Tower.child_subset dec.h₁ i₁
          ((p1bStep3_h1_support_eq_r2_union_h2 dec i₁).symm.subset (Or.inl hy))), rfl⟩
    obtain ⟨u, _, huEq⟩ := S.M_base_loc (w, ⟨0, mem_closedBall_self zero_le_one⟩) hw_base
    exact (S.M_hit_uniq w u huEq.symm).1
  have hBall_sub_Fsub : S.F_patch.core '' {u : ClosedD2 | (u : Euc2) ∈ ball S.x_end S.r_hit} ⊆ range F_sub.core := by
    rintro _ ⟨u, hu, rfl⟩
    have hu_r : ‖u.1‖ < r_sub := mem_ball_zero_iff.mp (hBall_rsub (ball_subset_closedBall hu))
    let v : ClosedD2 := ⟨r_sub⁻¹ • u.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrsub_pos.le), inv_mul_le_iff₀ hrsub_pos, mul_one]
      exact hu_r.le)⟩
    refine ⟨v, ?_⟩
    rw [hFsub_core_eq v]
    congr 1; apply Subtype.ext
    change r_sub • (r_sub⁻¹ • u.1) = u.1
    rw [smul_smul, mul_inv_cancel₀ hrsub_pos.ne', one_smul]
  exact ⟨r_sub, ρ_n, b_Fsub, F_sub, z_sub, x_end_sub, hrsub_pos, hrsub_lt1, hρn_pos, hρn_le1, rfl,
    hxend_sub_open, fun z => congrArg S.F_patch.extMap (hscaleF_apply z), fun _ _ => rfl, hFsub_inj, hFsub_bij, hFsub_rng, hFsub_off_disj,
    hFsub_disj_other, hFsub_disj_h2, hM0_disj_h2, fun x => by rw [hFsub_core_eq x]; exact S.z_props _, hF_transv_plane,
    hM_hit_eq, hM_hit_tr, hM_uniq, hM_core_S_only, hBall_sub_Fsub⟩

end Stage2DualPatchBridge

/-! ## Section 3 — Direct `P1BStep3Stage2DualSphere` Stage-2 Surface-Hit Clearing -/

section Stage2DualClearing

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

set_option maxHeartbeats 2800000 in
/-- **Direct Single-Hit Immersed Tubing on `P1BStep3Stage2DualSphere` (`p1bStep3_stage2Dual_tube_one_hit`)**:
Eliminates one hit `y_D` on the shrunk flat patch `F_sub` using `S : P1BStep3Stage2DualSphere`
(with ZERO `closedDisk 2` assumption!). -/
private theorem p1bStep3_stage2Dual_tube_one_hit
    {l : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U l)
    (dec : SixLevelTowerDecomp T6.tower) (i₁ : dec.r₁.Outlet)
    (S : P1BStep3Stage2DualSphere T6 dec i₁)
    {b_Fsub : FramedDiskBoundary M OG.obstacleWExt} (F_sub : CInfFramedDisc b_Fsub)
    (hF_inj : Injective F_sub.framing)
    (hF_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (F_sub.extMap (handleToEuc4 p)) ∘ F_sub.extMap) (handleToEuc4 p)))
    (hF_rng : range F_sub.framing ⊆ range S.F_patch.framing)
    (hF_core_sub_S : range F_sub.core ⊆ T6.Φ '' (dec.r₂ i₁).surface.image)
    (hF_off_disj : Disjoint (range F_sub.framing \ range F_sub.core) (T6.Φ '' (dec.r₂ i₁).surface.image))
    {x_end_sub : Euc2} (hxe_open : x_end_sub ∈ OpenD2)
    (hM_hit_eq : discCoreMap4D S.M0.disc 0 = discCoreMap4D F_sub x_end_sub)
    (hM_hit_tr : manifoldTransverseSign4D P.orient (discCoreMap4D F_sub) (discCoreMap4D S.M0.disc) x_end_sub 0 ≠ 0)
    (hM_core_S_only : ∀ w : ClosedD2, S.M0.disc.core w ∈ T6.Φ '' (dec.r₂ i₁).surface.image → (w : Euc2) = 0)
    {b : FramedDiskBoundary M OG.obstacleWExt} (C : SmoothCap4D b)
    (hGood : P1BStep2GoodSurfaceHits P.orient C (dec.r₂ i₁).surface T6.Φ)
    {U_room K_keep : Set M} (_hUroom_open : IsOpen U_room)
    (hC_open_U : C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_room)
    (hS_U : S.closedCarrier ⊆ U_room)
    (hKkeep_cpt : IsCompact K_keep)
    (hC_disj_Kkeep : Disjoint (range C.disc.core) K_keep)
    (hS_disj_Kkeep : Disjoint (range S.Δ0.disc.framing ∪ range S.M0.disc.framing ∪ S.V_seam ∪ range F_sub.framing)
      (K_keep ∪ range b.map))
    {y_D x_start : ClosedD2} (hy_open : y_D.1 ∈ OpenD2) (hxs_open : x_start.1 ∈ OpenD2)
    (hxs_ne : x_start.1 ≠ x_end_sub)
    (hHit_eq : C.disc.core y_D = F_sub.core x_start)
    (hHit_tr : manifoldTransverseSign4D P.orient (discCoreMap4D C.disc) (discCoreMap4D F_sub) y_D.1 x_start.1 ≠ 0)
    (hxe_nhit : ∀ u : ClosedD2, C.disc.core u ≠ discCoreMap4D F_sub x_end_sub) :
    ∃ D_out : SmoothCap4D b,
      D_out.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_room ∧
      range D_out.disc.core ⊆ range C.disc.core ∪ S.closedCarrier ∧
      ((D_out.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
        (C.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
      Disjoint (range D_out.disc.core) K_keep ∧
      {u : ClosedD2 | D_out.disc.core u ∈ T6.Φ '' (dec.r₂ i₁).surface.image} =
        {u : ClosedD2 | C.disc.core u ∈ T6.Φ '' (dec.r₂ i₁).surface.image} \ {y_D} ∧
      P1BStep2GoodSurfaceHits P.orient D_out (dec.r₂ i₁).surface T6.Φ ∧
      (∀ u : ClosedD2, C.disc.core u ∈ T6.Φ '' (dec.r₂ i₁).surface.image → u ≠ y_D →
        D_out.disc.core u = C.disc.core u ∧
        discCoreMap4D D_out.disc =ᶠ[𝓝 u.1] discCoreMap4D C.disc) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    (((isCompact_sphere (0 : Euc2) 1).isClosed.preimage (continuous_subtype_val.comp continuous_fst) :
      IsClosed attachingRegion).isCompact)
  let surf := (dec.r₂ i₁).surface
  have hSurf_base : T6.Φ '' surf.image ⊆ T6.baseCarrier := by
    rintro _ ⟨y, hy, rfl⟩
    exact Or.inl ⟨y, Or.inl (by
      rw [dec.eq₁]; exact Tower.child_subset dec.h₁ i₁
        ((p1bStep3_h1_support_eq_r2_union_h2 dec i₁).symm.subset (Or.inl hy))), rfl⟩
  have hF_core_inj : Injective F_sub.core := fun a b hEq => (Prod.mk.inj (hF_inj hEq)).1
  have hy_in_S : C.disc.core y_D ∈ T6.Φ '' surf.image := hHit_eq ▸ hF_core_sub_S (mem_range_self x_start)
  have hy_uniq : ∀ u : ClosedD2, C.disc.core u = C.disc.core y_D → u = y_D := (hGood.2 y_D hy_in_S).2.1
  let OtherHits : Set ClosedD2 := {u : ClosedD2 | C.disc.core u ∈ T6.Φ '' surf.image} \ {y_D}
  have hOther_fin : OtherHits.Finite := hGood.1.subset sdiff_subset
  let Z : Set Euc2 := (fun x : ClosedD2 => (x : Euc2)) '' (F_sub.core ⁻¹' (C.disc.core '' OtherHits))
  have hZ_fin : Z.Finite := ((hOther_fin.image C.disc.core).preimage hF_core_inj.injOn).image _
  have hxs_nZ : x_start.1 ∉ Z := by
    rintro ⟨x, ⟨u, ⟨_, hune⟩, huEq⟩, hxEq⟩
    have hx_eq : x = x_start := Subtype.ext hxEq; subst hx_eq
    exact hune (hy_uniq u (huEq.trans hHit_eq.symm))
  have hxe_nZ : x_end_sub ∉ Z := by
    rintro ⟨x, ⟨u, _, huEq⟩, hxEq⟩
    dsimp only at hxEq
    exact hxe_nhit u (huEq.trans (by rw [← discCoreMap4D_eq_core F_sub x, hxEq]))
  let S_oth : Set Euc2 := (fun u : ClosedD2 => (u : Euc2)) '' OtherHits
  have hyD_noth : y_D.1 ∉ S_oth := by rintro ⟨u, ⟨_, hune⟩, huEq⟩; exact hune (Subtype.ext huEq)
  obtain ⟨r_sep, hr_sep_pos, hr_sep_sub⟩ :=
    Metric.isOpen_iff.mp (hOther_fin.image _).isClosed.isOpen_compl y_D.1 hyD_noth
  let ρ_cap : ℝ := min (1 / 4) (r_sep / 2)
  have hρcap_pos : 0 < ρ_cap := lt_min (by norm_num) (half_pos hr_sep_pos)
  have hF_arc_sub_Fcore : discCoreMap4D F_sub '' (OpenD2 \ Z) ⊆ range F_sub.core := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨⟨x, ball_subset_closedBall hx.1⟩, (discCoreMap4D_eq_core F_sub _).symm⟩
  have hF_arc_sub_Fr : discCoreMap4D F_sub '' (OpenD2 \ Z) ⊆ range F_sub.framing :=
    hF_arc_sub_Fcore.trans (by rintro _ ⟨x, rfl⟩; exact mem_range_self _)
  let C_ext : Set M := K_keep ∪ range b.map
  have hCext_cpt : IsCompact C_ext := hKkeep_cpt.union (isCompact_range b.isEmbedding.continuous)
  have hCext_disj_arc : Disjoint (discCoreMap4D F_sub '' (OpenD2 \ Z)) C_ext :=
    (hS_disj_Kkeep.mono_left (hF_arc_sub_Fr.trans subset_union_right))
  have hBdy_disj_Cext : Disjoint (range S.b_m.map) C_ext :=
    hS_disj_Kkeep.mono_left ((S.V_seam_bdy.trans subset_union_right).trans subset_union_left)
  have hΔV_disj_S : Disjoint (range S.Δ0.disc.framing ∪ S.V_seam) (T6.Φ '' surf.image) :=
    S.Δ_clV_disj_base.mono (union_subset_union Subset.rfl subset_closure) hSurf_base
  have hMcol_disj_S : Disjoint (S.M0.disc.framing '' {p : StandardHandle | 2 / 3 ≤ ‖(p.1 : Euc2)‖})
      (T6.Φ '' surf.image) := S.M_col_disj_base.mono_right hSurf_base
  obtain ⟨D', flip_b, D_cz, _, ρ₀, δ_s, _, r_out, K_arc, U_tube, V_s0,
      hρ₀_pos, hρ₀_le, _, hδs_pos, hδs_le, _, _, hr_out_le,
      _, hKarc_sub, _, _, hUtube_sub, _,
      _, hVs0_sub_Vseam, _, _, _,
      _, _, hDcz_core_rng, _, _, _, _,
      hD'_bij, hD'_out_core, hD'_out_ev, _,
      hD'_cz_core, _, hD'_vs0, hD'_mcol, hD'_mcore, _,
      _, _, _, hD'_tube_in, _, _, hD'_tube_disj_F,
      _, hD'_int, hR_col⟩ :=
    disc_tube_along_guiding_arc_into_cap_4d P.orient F_sub hF_bij
      C S.M0 S.M0_inj S.Δ0 S.Δ_open_disj_M S.Δ_sign S.Δ_fin S.Δ_nt S.Δ_bal
      hxs_open hxe_open hxs_ne hZ_fin hxs_nZ hxe_nZ hy_open
      (by rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hHit_eq) hHit_tr
      hM_hit_eq hM_hit_tr
      (fun x₁ x₂ hx₁ hx₂ hEq => congrArg Subtype.val (hF_core_inj
        ((discCoreMap4D_eq_core F_sub ⟨x₁, ball_subset_closedBall hx₁.1⟩).symm.trans
          (hEq.trans (discCoreMap4D_eq_core F_sub ⟨x₂, ball_subset_closedBall hx₂.1⟩)))))
      (fun x₁ hx₁ x₂ hEq => congrArg Subtype.val (hF_core_inj
        (hEq.trans (discCoreMap4D_eq_core F_sub ⟨x₁, ball_subset_closedBall hx₁.1⟩))))
      (fun x ⟨u, hu, huEq⟩ => by
        by_contra hne
        exact hu.2 ⟨⟨u, ball_subset_closedBall hu.1⟩,
          ⟨x, ⟨hF_core_sub_S (hF_arc_sub_Fcore ⟨u, hu, huEq⟩), fun h => hne (congrArg Subtype.val h)⟩,
           huEq.symm.trans (discCoreMap4D_eq_core F_sub ⟨u, ball_subset_closedBall hu.1⟩)⟩, rfl⟩)
      (fun w hw => hM_core_S_only w (hF_core_sub_S (hF_arc_sub_Fcore hw)))
      (hMcol_disj_S.mono_right (hF_arc_sub_Fcore.trans hF_core_sub_S))
      (hΔV_disj_S.mono (by rintro _ ⟨u, rfl⟩; exact Or.inl (mem_range_self _)) (hF_arc_sub_Fcore.trans hF_core_sub_S))
      S.V_seam S.V_seam_open S.V_seam_bdy (S.V_seam_cl_obs.mono_left subset_closure)
      (hΔV_disj_S.mono (S.V_seam_bdy.trans subset_union_right) (hF_arc_sub_Fcore.trans hF_core_sub_S))
      hCext_cpt hCext_disj_arc hBdy_disj_Cext (show (0 : ℝ) < 1 by norm_num) hρcap_pos
  have hUtube_sub_F : U_tube ⊆ range F_sub.framing := by
    intro y hy; rcases hUtube_sub hy with ⟨_, ⟨⟨x, w⟩, ⟨hx, hw⟩, rfl⟩, rfl⟩
    exact ⟨(⟨x, ball_subset_closedBall (hKarc_sub hx).1⟩,
      ⟨w, mem_closedBall_zero_iff.mpr ((mem_ball_zero_iff.mp hw).le.trans (hr_out_le.trans (min_le_left _ _)))⟩),
      (F_sub.extMap_eq _).symm⟩
  have hD'_open_disj_b : Disjoint (D'.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (range b.map) := by
    refine (Disjoint.union_left (Disjoint.union_left (Disjoint.union_left
      (Disjoint.union_left C.open_disj_bdy ?_) ?_) ?_) ?_).mono_left hD'_int
    · exact hS_disj_Kkeep.mono (hUtube_sub_F.trans subset_union_right) subset_union_right
    · exact hS_disj_Kkeep.mono ((subset_union_left.trans subset_union_left).trans subset_union_left) subset_union_right
    · exact hS_disj_Kkeep.mono ((subset_union_right.trans subset_union_left).trans subset_union_left) subset_union_right
    · exact hS_disj_Kkeep.mono ((hVs0_sub_Vseam.trans subset_union_right).trans subset_union_left) subset_union_right
  let D_raw : SmoothCap4D b := ⟨D', hD'_bij, hD'_open_disj_b⟩
  obtain ⟨R_col, hRcol_lt, hRcol_eq⟩ := hR_col
  obtain ⟨D_out, _, hDout_open_sub, hDout_core, hDout_cm, _, hDout_germ⟩ :=
    p1bStep3_restore_collar_germ C D_raw hRcol_lt hRcol_eq
  have hInBall_clear : ∀ x : ClosedD2, ‖(x : Euc2) - y_D.1‖ < ρ₀ →
      D'.core x ∈ S.closedCarrier ∧ D'.core x ∉ K_keep ∧ D'.core x ∉ T6.Φ '' surf.image := by
    intro x hx
    by_cases h1 : 1 / 2 * ρ₀ ≤ ‖(x : Euc2) - y_D.1‖
    · have htu := hD'_tube_in x h1 hx
      refine ⟨Or.inr (hF_rng (hUtube_sub_F htu)),
        fun hK => disjoint_left.mp hS_disj_Kkeep (Or.inr (hUtube_sub_F htu)) (Or.inl hK),
        fun hS => disjoint_left.mp hF_off_disj
          ⟨hUtube_sub_F htu, by rintro ⟨u, huEq⟩; exact hD'_tube_disj_F x u h1 hx huEq.symm⟩ hS⟩
    · push Not at h1
      by_cases h2 : 5 / 8 * ρ₀ ^ 2 ≤ ‖(x : Euc2) - y_D.1‖
      · let w_v : Euc2 := flipEuc2 flip_b (ρ₀ • circleInv2D ((ρ₀ / 2)⁻¹ • ((x : Euc2) - y_D.1)))
        have hpos_x : 0 < ‖(x : Euc2) - y_D.1‖ := lt_of_lt_of_le (by positivity) h2
        have hinv_pos : 0 < (ρ₀ / 2)⁻¹ := inv_pos.mpr (half_pos hρ₀_pos)
        have hsc_pos : 0 < ‖(ρ₀ / 2)⁻¹ • ((x : Euc2) - y_D.1)‖ := by
          rw [norm_smul, Real.norm_of_nonneg hinv_pos.le]; positivity
        have hsc_ge : (5 / 4 : ℝ) * ρ₀ ≤ ‖(ρ₀ / 2)⁻¹ • ((x : Euc2) - y_D.1)‖ := by
          rw [norm_smul, Real.norm_of_nonneg hinv_pos.le, inv_mul_eq_div, le_div_iff₀ (half_pos hρ₀_pos)]; nlinarith
        have hwnorm : ‖w_v‖ = ρ₀ / ‖(ρ₀ / 2)⁻¹ • ((x : Euc2) - y_D.1)‖ := by
          dsimp [w_v]; rw [flipEuc2_norm, norm_smul, Real.norm_of_nonneg hρ₀_pos.le,
            circleInv2D_norm (norm_ne_zero_iff.mp hsc_pos.ne'), ← div_eq_mul_inv]
        have hw_le1 : ‖w_v‖ ≤ 1 := by rw [hwnorm, div_le_one hsc_pos]; linarith
        have hw_ne0 : w_v ≠ 0 := fun h0 => (div_pos hρ₀_pos hsc_pos).ne' (hwnorm.symm.trans (by rw [h0, norm_zero]))
        have hpt : D'.core x = S.M0.disc.core ⟨w_v, mem_closedBall_zero_iff.mpr hw_le1⟩ :=
          (hD'_mcore x h2 h1).trans (discCoreMap4D_eq_core S.M0.disc ⟨w_v, mem_closedBall_zero_iff.mpr hw_le1⟩)
        rw [hpt]
        have hfr : S.M0.disc.core ⟨w_v, mem_closedBall_zero_iff.mpr hw_le1⟩ ∈ range S.M0.disc.framing :=
          ⟨(_, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
        exact ⟨Or.inl (Or.inl (Or.inr hfr)),
          fun hK => disjoint_left.mp hS_disj_Kkeep (Or.inl (Or.inl (Or.inr hfr))) (Or.inl hK),
          fun hS => hw_ne0 (hM_core_S_only _ hS)⟩
      · push Not at h2
        by_cases h3 : 1 / 2 * ρ₀ ^ 2 ≤ ‖(x : Euc2) - y_D.1‖
        · have hm := hD'_mcol x h3 h2.le
          have hfr : D'.core x ∈ range S.M0.disc.framing := image_subset_range _ _ hm
          exact ⟨Or.inl (Or.inl (Or.inr hfr)),
            fun hK => disjoint_left.mp hS_disj_Kkeep (Or.inl (Or.inl (Or.inr hfr))) (Or.inl hK),
            fun hS => disjoint_left.mp hMcol_disj_S hm hS⟩
        · push Not at h3
          by_cases h4 : (1 - δ_s) * (1 / 2 * ρ₀ ^ 2) ≤ ‖(x : Euc2) - y_D.1‖
          · have hv := hVs0_sub_Vseam (hD'_vs0 x h4 h3.le)
            exact ⟨Or.inl (Or.inr (subset_closure hv)),
              fun hK => disjoint_left.mp hS_disj_Kkeep (Or.inl (Or.inr hv)) (Or.inl hK),
              fun hS => disjoint_left.mp hΔV_disj_S (Or.inr hv) hS⟩
          · push Not at h4
            let w_c : Euc2 := ρ₀⁻¹ • ((ρ₀ / 2)⁻¹ • ((x : Euc2) - y_D.1))
            have hwc_norm : ‖w_c‖ ≤ 1 := by
              dsimp [w_c]; rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ₀_pos.le),
                Real.norm_of_nonneg (inv_nonneg.mpr (half_pos hρ₀_pos).le)]
              have h1' : (ρ₀ / 2)⁻¹ * ‖(x : Euc2) - y_D.1‖ ≤ (1 - δ_s) * ρ₀ := by
                rw [inv_mul_eq_div, div_le_iff₀ (half_pos hρ₀_pos)]; nlinarith
              calc ρ₀⁻¹ * ((ρ₀ / 2)⁻¹ * ‖(x : Euc2) - y_D.1‖) ≤ ρ₀⁻¹ * ((1 - δ_s) * ρ₀) :=
                    mul_le_mul_of_nonneg_left h1' (inv_nonneg.mpr hρ₀_pos.le)
                _ = 1 - δ_s := by field_simp [hρ₀_pos.ne']
                _ ≤ 1 := by linarith
            have hpt : D'.core x ∈ range S.Δ0.disc.core := by
              rw [← hDcz_core_rng, hD'_cz_core x h4.le,
                discCoreMap4D_eq_core D_cz.disc ⟨w_c, mem_closedBall_zero_iff.mpr hwc_norm⟩]
              exact mem_range_self _
            have hfr : D'.core x ∈ range S.Δ0.disc.framing := by
              rcases hpt with ⟨w, hw⟩; exact ⟨(w, ⟨0, mem_closedBall_self zero_le_one⟩), hw⟩
            exact ⟨Or.inl (Or.inl (Or.inl hfr)),
              fun hK => disjoint_left.mp hS_disj_Kkeep (Or.inl (Or.inl (Or.inl hfr))) (Or.inl hK),
              fun hS => disjoint_left.mp hΔV_disj_S (Or.inl hfr) hS⟩
  have hDout_open_U : D_out.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_room :=
    hDout_open_sub.trans (hD'_int.trans (union_subset (union_subset (union_subset (union_subset hC_open_U
      ((hUtube_sub_F.trans hF_rng).trans (subset_union_right.trans hS_U)))
      (((subset_union_left.trans subset_union_left).trans subset_union_left).trans hS_U))
      (((subset_union_right.trans subset_union_left).trans subset_union_left).trans hS_U))
      (((hVs0_sub_Vseam.trans subset_closure).trans subset_union_right).trans (subset_union_left.trans hS_U))))
  have hDout_core_sub : range D_out.disc.core ⊆ range C.disc.core ∪ S.closedCarrier := by
    rintro _ ⟨x, rfl⟩; rw [hDout_core x]
    by_cases hx : ‖(x : Euc2) - y_D.1‖ < ρ₀
    · exact Or.inr (hInBall_clear x hx).1
    · push Not at hx; rw [hD'_out_core x hx]; exact Or.inl (mem_range_self x)
  have hDout_disj_Kkeep : Disjoint (range D_out.disc.core) K_keep := by
    rw [disjoint_left]; rintro _ ⟨x, rfl⟩ hxK; rw [hDout_core x] at hxK
    by_cases hx : ‖(x : Euc2) - y_D.1‖ < ρ₀
    · exact (hInBall_clear x hx).2.1 hxK
    · push Not at hx; rw [hD'_out_core x hx] at hxK; exact disjoint_left.mp hC_disj_Kkeep (mem_range_self x) hxK
  have hHitSet : {u : ClosedD2 | D_out.disc.core u ∈ T6.Φ '' surf.image} =
      {u : ClosedD2 | C.disc.core u ∈ T6.Φ '' surf.image} \ {y_D} := by
    ext u; simp only [mem_ofPred_eq, Set.mem_sdiff, mem_singleton_iff]; rw [hDout_core u]; constructor
    · intro huS
      by_cases hx : ‖(u : Euc2) - y_D.1‖ < ρ₀
      · exact ((hInBall_clear u hx).2.2 huS).elim
      · push Not at hx; rw [hD'_out_core u hx] at huS
        exact ⟨huS, fun hEq => by subst hEq; simp at hx; linarith⟩
    · rintro ⟨huS, hune⟩
      have hge : r_sep ≤ ‖(u : Euc2) - y_D.1‖ := by
        by_contra hlt; push Not at hlt
        exact hr_sep_sub (Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact hlt)) ⟨u, ⟨huS, hune⟩, rfl⟩
      rw [hD'_out_core u ((hρ₀_le.trans ((min_le_left _ _).trans (min_le_right _ _))).trans (by linarith))]
      exact huS
  have hRem_eq_germ : ∀ u : ClosedD2, C.disc.core u ∈ T6.Φ '' surf.image → u ≠ y_D →
      D_out.disc.core u = C.disc.core u ∧ discCoreMap4D D_out.disc =ᶠ[𝓝 u.1] discCoreMap4D C.disc := by
    intro u huS hune
    have hge : r_sep ≤ ‖(u : Euc2) - y_D.1‖ := by
      by_contra hlt; push Not at hlt
      exact hr_sep_sub (Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact hlt)) ⟨u, ⟨huS, hune⟩, rfl⟩
    have hgt : ρ₀ < ‖(u : Euc2) - y_D.1‖ :=
      lt_of_le_of_lt (hρ₀_le.trans ((min_le_left _ _).trans (min_le_right _ _))) (by linarith)
    have hu_open : u.1 ∈ OpenD2 := (hGood.2 u huS).1
    refine ⟨(hDout_core u).trans (hD'_out_core u hgt.le), ?_⟩
    exact Filter.EventuallyEq.trans
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds hu_open) fun z hz => hDout_cm z hz)
      (hD'_out_ev u.1 hu_open hgt)
  have hGood_out : P1BStep2GoodSurfaceHits P.orient D_out surf T6.Φ := by
    refine ⟨hHitSet.symm ▸ hGood.1.subset sdiff_subset, fun u huS => ?_⟩
    have hu_old : C.disc.core u ∈ T6.Φ '' surf.image ∧ u ≠ y_D := by
      change u ∈ {v : ClosedD2 | D_out.disc.core v ∈ T6.Φ '' surf.image} at huS; rwa [hHitSet] at huS
    obtain ⟨hu_open, hu_uniq, xu, hxu_reg, hxu_eq, hxu_sign⟩ := hGood.2 u hu_old.1
    obtain ⟨hu_eq, hu_germ⟩ := hRem_eq_germ u hu_old.1 hu_old.2
    refine ⟨hu_open, fun v hv => ?_, xu, hxu_reg, hxu_eq.trans hu_eq.symm, ?_⟩
    · rw [hDout_core v] at hv
      by_cases hvx : ‖(v : Euc2) - y_D.1‖ < ρ₀
      · exact ((hInBall_clear v hvx).2.2 (hv.symm ▸ huS)).elim
      · push Not at hvx; rw [hD'_out_core v hvx] at hv; exact hu_uniq v (hv.trans hu_eq)
    · rw [p1bStep2_surfaceOrientedSign4D_congr_nhds_gen P.orient surf T6.Φ _ hu_germ]; exact hxu_sign
  exact ⟨D_out, hDout_open_U, hDout_core_sub, hDout_germ, hDout_disj_Kkeep, hHitSet, hGood_out, hRem_eq_germ⟩

set_option maxHeartbeats 2800000 in
/-- **Complete Direct `P1BStep3Stage2DualSphere` Stage-2 Surface-Hit Clearing
(`p1bStep3_stage2Dual_clear_r2_hits`)**:
Slides ALL finite `P1BStep2GoodSurfaceHits` of a generic `C : SmoothCap4D b` on `(dec.r₂ i₁).surface`
onto the shrunk flat patch `F_sub` (using ONLY `remainingPlane (closedDisk (3 / 4))`!) and eliminates
100% of them via `S : P1BStep3Stage2DualSphere T6 dec i₁`, keeping `K_keep` clear and preserving
exact `b`, exact `𝓝ˢ attachingCircle` collar germ, and `U_room`! -/
theorem p1bStep3_stage2Dual_clear_r2_hits
    {l : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U l)
    (dec : SixLevelTowerDecomp T6.tower) (i₁ : dec.r₁.Outlet)
    (S : P1BStep3Stage2DualSphere T6 dec i₁)
    {b : FramedDiskBoundary M OG.obstacleWExt} (C : SmoothCap4D b)
    (hGen : P1BStep2GenericCap P.orient C)
    (hGood : P1BStep2GoodSurfaceHits P.orient C (dec.r₂ i₁).surface T6.Φ)
    {U_room Z_prot O_bdy K_keep : Set M}
    (hUroom_open : IsOpen U_room)
    (hC_open_U : C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_room)
    (hW_U : T6.Φ '' T6.W ⊆ U_room)
    (hS_U : S.closedCarrier ⊆ U_room)
    (hO_open : IsOpen O_bdy) (hO_bdy : range b.map ⊆ O_bdy)
    (hO_Z : O_bdy ⊆ Z_prot) (hK_Z : OG.obstacleWExt ⊆ Z_prot)
    (hZ_disj_reg : Disjoint (closure Z_prot)
      (T6.Φ '' ((dec.r₂ i₁).surface.parametrization '' (dec.r₂ i₁).surface.sites.regularInterior)))
    (hKkeep_cpt : IsCompact K_keep) (hKkeep_Z : K_keep ⊆ Z_prot)
    (hC_disj_Kkeep : Disjoint (range C.disc.core) K_keep)
    (hS_disj_Kkeep : Disjoint (range S.Δ0.disc.framing ∪ range S.M0.disc.framing ∪ S.V_seam)
      (K_keep ∪ range b.map))
    (hKkeep_disj_Fsub : Disjoint (K_keep ∪ range b.map)
      (T6.Φ '' ((dec.r₂ i₁).surface.parametrization '' (dec.r₂ i₁).surface.sites.regularInterior) ∪
        (range S.F_patch.framing \ T6.Φ '' (dec.r₂ i₁).surface.image))) :
    ∃ D_out : SmoothCap4D b,
      D_out.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_room ∧
      range D_out.disc.core ⊆ range C.disc.core ∪ T6.Φ '' T6.W ∪ S.closedCarrier ∧
      ((D_out.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
        (C.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
      Disjoint (range D_out.disc.core) (T6.Φ '' (dec.r₂ i₁).surface.image) ∧
      Disjoint (range D_out.disc.core) K_keep := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  let surf := (dec.r₂ i₁).surface
  have hh1_sub_t : (dec.h₁ i₁).support ⊆ T6.tower.support := fun x hx => by
    rw [dec.eq₁]; exact Tower.child_subset dec.h₁ i₁ hx
  have hh1_sub_W : (dec.h₁ i₁).support ⊆ T6.W :=
    hh1_sub_t.trans (subset_union_left.trans T6.base_sub)
  have hr2_sub_W : surf.image ⊆ T6.W :=
    (subset_union_left.trans (p1bStep3_h1_support_eq_r2_union_h2 dec i₁).symm.subset).trans hh1_sub_W
  by_cases hZero : hGood.1.toFinset.card = 0
  · refine ⟨C, hC_open_U, subset_union_left.trans subset_union_left, EventuallyEq.rfl, ?_, hC_disj_Kkeep⟩
    rw [disjoint_left]; rintro _ ⟨u, rfl⟩ huS
    exact absurd (Finset.card_eq_zero.mp hZero ▸ hGood.1.mem_toFinset.mpr huS) (Finset.notMem_empty u)
  obtain ⟨_, _, _, F_sub, z_sub, x_end_sub, _, _, _, _, _, hxe_open, _, _,
      hF_inj, hF_bij, hF_rng, hF_off_disj, _, _, _, hz_props, hF_transv_plane,
      hM_hit_eq, hM_hit_tr, _, hM_core_S_only, _⟩ :=
    p1bStep3_stage2Dual_shrinkPatch T6 dec i₁ S
  have hF_core_inj : Injective F_sub.core := fun a b hEq => (Prod.mk.inj (hF_inj hEq)).1
  have hF_core_sub_S : range F_sub.core ⊆ T6.Φ '' surf.image := by
    rintro _ ⟨x, rfl⟩; rw [(hz_props x).2]; have hz := (hz_props x).1
    exact mem_image_of_mem _ (mem_image_of_mem _
      ((surf.sites.planeInclusion_mem_surface_iff (ft03a_rem34_sub_chart surf.sites hz.2)).mpr
        (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp hz.1).le)))
  have hFsub_disj_Kb : Disjoint (range F_sub.framing) (K_keep ∪ range b.map) := by
    rw [disjoint_left]; intro y hyF hyKb
    by_cases hyS : y ∈ T6.Φ '' surf.image
    · by_cases hyC : y ∈ range F_sub.core
      · obtain ⟨x, rfl⟩ := hyC
        have hreg : F_sub.core x ∈ T6.Φ '' (surf.parametrization '' surf.sites.regularInterior) := by
          rw [(hz_props x).2]; exact mem_image_of_mem _ (mem_image_of_mem _
            (ft03a_plane_mem_regInt surf (hz_props x).1.1 (hz_props x).1.2))
        exact disjoint_left.mp hKkeep_disj_Fsub hyKb (Or.inl hreg)
      · exact disjoint_left.mp hF_off_disj ⟨hyF, hyC⟩ hyS
    · exact disjoint_left.mp hKkeep_disj_Fsub hyKb (Or.inr ⟨hF_rng hyF, hyS⟩)
  -- Enumerate the `n` hits and choose `n` fresh target points `x_t i ∈ OpenD2 \ {x_end_sub}` on `F_sub`!
  let n : ℕ := hGood.1.toFinset.card
  let eHits : Fin n ≃ hGood.1.toFinset := (Fintype.equivFinOfCardEq (by simp [n])).symm
  let y_hit : Fin n → ClosedD2 := fun i => (eHits i).1
  have hyhit_inj : Injective y_hit := fun i₁ i₂ hEq => eHits.injective (Subtype.ext hEq)
  have hyhit_mem : ∀ i : Fin n, C.disc.core (y_hit i) ∈ T6.Φ '' surf.image := fun i =>
    hGood.1.mem_toFinset.mp (eHits i).2
  have hOpen_inf : ({u : ClosedD2 | (u : Euc2) ∈ OpenD2} : Set ClosedD2).Infinite := by
    let g_l : Ioo (0 : ℝ) 1 → ClosedD2 := fun t =>
      ⟨WithLp.toLp 2 ![t.1, (0 : ℝ)], mem_closedBall_zero_iff.mpr (by
        rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two, Real.sqrt_sq t.2.1.le, t.2.2.le])⟩
    have hgl_inj : Injective g_l := fun a b hEq => Subtype.ext (by
      simpa [g_l] using congrArg (fun u : ClosedD2 => (u.1 : Euc2) 0) hEq)
    have _ : Infinite (Ioo (0 : ℝ) 1) := (Ioo_infinite zero_lt_one).to_subtype
    exact (Set.infinite_range_of_injective hgl_inj).mono (by
      rintro _ ⟨t, rfl⟩; simp only [g_l, mem_ofPred_eq, mem_ball_zero_iff]
      rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two, Real.sqrt_sq t.2.1.le, t.2.2])
  let Bad_u : Set ClosedD2 :=
    {⟨x_end_sub, ball_subset_closedBall hxe_open⟩} ∪
      F_sub.core ⁻¹' (range C.disc.core ∩ T6.Φ '' surf.image)
  have hBad_fin : Bad_u.Finite := (finite_singleton _).union
    ((hGood.1.image C.disc.core |>.subset (by
      rintro _ ⟨⟨u, rfl⟩, huS⟩; exact ⟨u, huS, rfl⟩)).preimage hF_core_inj.injOn)
  obtain ⟨T_fin, hT_sub, hT_card⟩ := (hOpen_inf.sdiff hBad_fin).exists_subset_card_eq n
  let eT : Fin n ≃ T_fin := (Fintype.equivFinOfCardEq (by simp [hT_card])).symm
  let x_t : Fin n → ClosedD2 := fun i => (eT i).1
  have hxt_inj : Injective x_t := fun i₁ i₂ hEq => eT.injective (Subtype.ext hEq)
  have hxt_open : ∀ i : Fin n, (x_t i : Euc2) ∈ OpenD2 := fun i => (hT_sub (eT i).2).1
  have hxt_nend : ∀ i : Fin n, (x_t i : Euc2) ≠ x_end_sub := fun i hEq =>
    (hT_sub (eT i).2).2 (Or.inl (Subtype.ext hEq))
  have hxt_nC : ∀ i : Fin n, F_sub.core (x_t i) ∉ range C.disc.core := fun i hC =>
    (hT_sub (eT i).2).2 (Or.inr ⟨hC, hF_core_sub_S (mem_range_self (x_t i))⟩)
  have hZ_disj_pl : Disjoint (closure Z_prot)
      (T6.Φ '' (surf.parametrization '' (surf.sites.planeInclusion ''
        ((ball (0 : ℂ) 1 ∩ surf.sites.remainingPlane (closedDisk (3 / 4))) \
          ⋃ q : Fin 0, closedBall (Fin.elim0 q) (1 : ℝ))))) :=
    hZ_disj_reg.mono_right (by
      rintro _ ⟨_, ⟨_, ⟨z, ⟨hz, _⟩, rfl⟩, rfl⟩, rfl⟩
      exact mem_image_of_mem _ (mem_image_of_mem _ (ft03a_plane_mem_regInt surf hz.1 hz.2)))
  have hZ_disj_tor : ∀ p ∈ surf.sites.sites, Disjoint (closure Z_prot)
      (T6.Φ '' (surf.parametrization '' (surf.sites.torusInclusion p ''
        (torusParam '' (openUnitSquare \ punctureDisk.parametrize '' closedDisk (1 / 2)))))) := fun p hp =>
    hZ_disj_reg.mono_right (by
      rintro _ ⟨_, ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩, rfl⟩
      have htor_src : torusParam w ∈ torusChartSource := fun ⟨a, ha, haEq⟩ =>
        hw.2 ⟨a, ha, torusParam_eq_of_interior
          (openUnitSquare_subset (punctureDisk_mem_openUnitSquare ((closedDisk_mem.mp ha).trans (by norm_num))))
          hw.1 haEq⟩
      have hax : torusParam w ∉ axes := by
        have hav := torusParam_avoids_axes hw.1; rintro (h1 | h2) <;> [exact hav.1 h1; exact hav.2 h2]
      exact mem_image_of_mem _ (mem_image_of_mem _ ((surf.sites.torusInclusion_regularInterior hp htor_src).mpr hax)))
  -- Step 1: Slide all `n` hits onto `x_t i` (using `hxt_nC` for `hpq_ne`, NO `closedDisk 2` needed!).
  have hSlideLoop : ∀ k : ℕ, k ≤ n →
      ∃ (Φ_k : SmoothDiffeo4D M) (C_k : SmoothCap4D b),
        (∀ x ∉ T6.Φ '' T6.W, Φ_k x = x) ∧
        (∀ x ∈ Z_prot, Φ_k x = x) ∧
        range C_k.disc.framing = Φ_k '' range C.disc.framing ∧
        range C_k.disc.core = Φ_k '' range C.disc.core ∧
        (∀ u : Euc2, discCoreMap4D C_k.disc u = Φ_k (discCoreMap4D C.disc u)) ∧
        P1BStep2GenericCap P.orient C_k ∧
        ((C_k.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
          (C.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
        P1BStep2GoodSurfaceHits P.orient C_k surf T6.Φ ∧
        {u : ClosedD2 | C_k.disc.core u ∈ T6.Φ '' surf.image} = {u : ClosedD2 | C.disc.core u ∈ T6.Φ '' surf.image} ∧
        (∀ i : Fin n, i.1 < k → C_k.disc.core (y_hit i) = F_sub.core (x_t i)) ∧
        (∀ i : Fin n, k ≤ i.1 → C_k.disc.core (y_hit i) = C.disc.core (y_hit i)) := by
    intro k; induction k with
    | zero =>
      intro _
      refine ⟨SmoothDiffeo4D.refl M, C, fun _ _ => rfl, fun _ _ => rfl,
        by simp [SmoothDiffeo4D.refl], by simp [SmoothDiffeo4D.refl], fun _ => rfl,
        hGen, EventuallyEq.rfl, hGood, rfl, fun _ h => (Nat.not_lt_zero _ h).elim, fun _ _ => rfl⟩
    | succ k ih =>
      intro hkle
      obtain ⟨Φ_k, C_k, hΦk_out, hΦk_Z, hFrk, hCok, hCok_pt, hGenk, hgk, hGoodk, hSetk, hDonek, hRemk⟩ :=
        ih (Nat.le_of_succ_le hkle)
      let idx : Fin n := ⟨k, hkle⟩
      have hC_idx_S : C_k.disc.core (y_hit idx) ∈ T6.Φ '' surf.image := by
        rw [hRemk idx le_rfl]; exact hyhit_mem idx
      obtain ⟨hy_open, hy_uniq, x₀, hx₀_reg, hx₀_eq, hx₀_sign⟩ := hGoodk.2 (y_hit idx) hC_idx_S
      let q_tgt : M := F_sub.core (x_t idx)
      let z_tgt : ℂ := z_sub (x_t idx)
      have hqtgt_eq : q_tgt = T6.Φ (surf.parametrization (surf.sites.planeInclusion z_tgt)) := (hz_props (x_t idx)).2
      let X_forb : Set M := (range C_k.disc.core ∩ T6.Φ '' surf.image) \ {C_k.disc.core (y_hit idx)}
      have hXf_fin : X_forb.Finite := (hGoodk.1.image C_k.disc.core |>.subset (by
        rintro _ ⟨⟨u, rfl⟩, huS⟩; exact ⟨u, huS, rfl⟩)).subset sdiff_subset
      have hp_nX : T6.Φ (surf.parametrization x₀) ∉ X_forb := fun h => h.2 hx₀_eq
      have hq_nX : q_tgt ∉ X_forb := by
        rintro ⟨⟨⟨u, huEq⟩, huS⟩, _⟩
        have hu_mem : u ∈ hGood.1.toFinset := by
          rw [hGood.1.mem_toFinset]
          have h1 : u ∈ {v : ClosedD2 | C_k.disc.core v ∈ T6.Φ '' surf.image} := by
            change C_k.disc.core u ∈ T6.Φ '' surf.image; rw [huEq]; exact huS
          rwa [hSetk] at h1
        let j : Fin n := eHits.symm ⟨u, hu_mem⟩
        have hj_u : y_hit j = u := congrArg Subtype.val (eHits.apply_symm_apply ⟨u, hu_mem⟩)
        have hqt_u : C_k.disc.core (y_hit j) = q_tgt := hj_u ▸ huEq
        by_cases hjk : j.1 < k
        · rw [hDonek j hjk] at hqt_u
          exact (Nat.ne_of_lt hjk) (congrArg Fin.val (hxt_inj (hF_core_inj hqt_u)))
        · rw [hRemk j (not_lt.mp hjk)] at hqt_u
          exact hxt_nC idx ⟨y_hit j, hqt_u⟩
      have hpq_ne : T6.Φ (surf.parametrization x₀) ≠ q_tgt := fun hEq =>
        hxt_nC idx ⟨y_hit idx, (hRemk idx le_rfl).symm.trans (hx₀_eq.symm.trans hEq)⟩
      have hStep : ∃ (Φ_s : SmoothDiffeo4D M) (C_s : SmoothCap4D b) (O_X : Set M),
          IsOpen O_X ∧ X_forb ⊆ O_X ∧
          (∀ x ∉ T6.Φ '' T6.W, Φ_s x = x) ∧ (∀ x ∈ Z_prot, Φ_s x = x) ∧ (∀ x ∈ O_X, Φ_s x = x) ∧
          Φ_s (T6.Φ (surf.parametrization x₀)) = q_tgt ∧
          range C_s.disc.framing = Φ_s '' range C_k.disc.framing ∧
          range C_s.disc.core = Φ_s '' range C_k.disc.core ∧
          (∀ u : Euc2, discCoreMap4D C_s.disc u = Φ_s (discCoreMap4D C_k.disc u)) ∧
          range C_s.disc.core ∩ T6.Φ '' surf.image =
            ((range C_k.disc.core ∩ T6.Φ '' surf.image) \ {T6.Φ (surf.parametrization x₀)}) ∪ {q_tgt} ∧
          P1BStep2GenericCap P.orient C_s ∧
          ((C_s.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
            (C_k.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
          (∀ u₀ ∈ ClosedD2, discCoreMap4D C_k.disc u₀ = T6.Φ (surf.parametrization x₀) →
            p1bStep2_surfaceOrientedSign4D P.orient surf T6.Φ (discCoreMap4D C_s.disc) u₀ (surf.sites.planeInclusion z_tgt) =
              p1bStep2_surfaceOrientedSign4D P.orient surf T6.Φ (discCoreMap4D C_k.disc) u₀ x₀) := by
        by_cases hpl : ∃ z₀ ∈ ball (0 : ℂ) 1 ∩ surf.sites.remainingPlane (closedDisk (3 / 4)),
            surf.sites.planeInclusion z₀ = x₀
        · obtain ⟨z₀, ⟨hz₀_b, hz₀_r⟩, rfl⟩ := hpl
          obtain ⟨Φ_s, C_s, O_X, hOX_o, hX_OX, hΦs_out, hΦs_Z, hΦs_OX, hΦsp, hFrs, _, hCos, hCos_pt,
              hHits, hGens, _, hgs, hsgns⟩ :=
            p1bStep3_slide_plane_avoiding_balls P.orient C_k surf T6.openW T6.smooth T6.injective T6.regular hr2_sub_W
              Fin.elim0 zero_lt_one (fun q => Fin.elim0 q) (fun q => Fin.elim0 q)
              hz₀_b (hz_props (x_t idx)).1.1 hz₀_r (hz_props (x_t idx)).1.2
              (fun q => Fin.elim0 q) (fun q => Fin.elim0 q)
              T6.openV (image_mono hr2_sub_W) hO_open hO_bdy hO_Z hK_Z
              hXf_fin hZ_disj_pl (hx₀_eq ▸ ⟨mem_range_self _, hC_idx_S⟩)
              (hx₀_eq ▸ Subset.rfl) hp_nX (hqtgt_eq ▸ hq_nX) hGenk
          exact ⟨Φ_s, C_s, O_X, hOX_o, hX_OX, hΦs_out, hΦs_Z, hΦs_OX, hqtgt_eq.symm ▸ hΦsp,
            hFrs, hCos, hCos_pt, hqtgt_eq.symm ▸ hHits, hGens, hgs, hsgns⟩
        · have htor : ∃ p ∈ surf.sites.sites, ∃ w₀ ∈ openUnitSquare \ punctureDisk.openDisk,
              surf.sites.torusInclusion p (torusParam w₀) = x₀ := by
            rcases surf.sites.mem_surface_iff.mp hx₀_reg.1.1 with ⟨z, hz, rfl⟩ | ⟨p, hp, t, ht, rfl⟩
            · exfalso
              have hz_lt : ‖z‖ < 1 := (surf.sites.planeInclusion_mem_interior_iff (surf.sites.puncturedDisk_subset_chart hz)).mp hx₀_reg.1
              have hz_rem : z ∈ surf.sites.remainingPlane (closedDisk (3 / 4)) := by
                rw [surf.sites.remainingPlane_iff]; intro q hq hm
                linarith [surf.sites.mem_puncturedPlane_iff.mp hz.2 q hq, closedDisk_mem.mp hm]
              exact hpl ⟨z, ⟨mem_ball_zero_iff.mpr hz_lt, hz_rem⟩, rfl⟩
            · have ht_nax : t ∉ axes :=
                (surf.sites.torusInclusion_axisCircles hp (puncturedTorus_subset_chart ht)).not.mp hx₀_reg.2
              have ht_im : t ∈ torusParam '' (openUnitSquare \ punctureDisk.openDisk) := by
                rw [puncturedTorus_openUnitSquare]; exact ⟨ht, ht_nax⟩
              obtain ⟨w₀, hw₀, rfl⟩ := ht_im
              exact ⟨p, hp, w₀, hw₀, rfl⟩
          obtain ⟨p, hp, w₀, hw₀, rfl⟩ := htor
          have hOpenSq_conv : Convex ℝ openUnitSquare := by
            intro x hx y hy a b ha hb hab
            simp only [openUnitSquare, mem_ofPred_eq, mem_Ioo, Complex.add_re, Complex.add_im,
              Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
              zero_mul, sub_zero, add_zero] at hx hy ⊢
            refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith [lt_min hx.1.1 hy.1.1, max_lt hx.1.2 hy.1.2,
              lt_min hx.2.1 hy.2.1, max_lt hx.2.2 hy.2.2, min_le_left x.re y.re, min_le_right x.re y.re,
              le_max_left x.re y.re, le_max_right x.re y.re, min_le_left x.im y.im, min_le_right x.im y.im,
              le_max_left x.im y.im, le_max_right x.im y.im]
          have hSeam_sq : punctureDisk.parametrize '' unitCircleSet ⊆ openUnitSquare := by
            rintro _ ⟨θ, hθ, rfl⟩
            exact punctureDisk_mem_openUnitSquare ((mem_unitCircleSet.mp hθ).le.trans (by norm_num))
          obtain ⟨θ₀, Φ₁, C₁, O_X1, hθ₀_unit, hmid_nX1, hOX1_o, hX1_OX1, hΦ₁_out, hΦ₁_Z, hΦ₁_OX1, hΦ₁p,
              hFr₁, _, hCo₁, hCo₁_pt, hHit₁, hdp₁, htr₁, hnt₁, _, hgerm₁, hsign₁⟩ :=
            p1bStep2_slide_torus_to_seam P.orient C_k surf T6.openW T6.smooth T6.injective T6.regular hr2_sub_W hp
              ((isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_Ioo.preimage Complex.continuous_im))
              hOpenSq_conv Subset.rfl hSeam_sq hw₀.1 hw₀.2
              T6.openV (image_mono hr2_sub_W) hO_open hO_bdy hO_Z hK_Z
              (hXf_fin.union (finite_singleton q_tgt)) (hZ_disj_tor p hp)
              (hx₀_eq ▸ ⟨mem_range_self _, hC_idx_S⟩) (hx₀_eq ▸ subset_union_left)
              (fun h => h.elim hp_nX hpq_ne) hGenk.dp_open hGenk.transverse hGenk.no_triple
          have hdp_fin₁ : {q : ClosedD2 × ClosedD2 | q.1 ≠ q.2 ∧ C₁.disc.core q.1 = C₁.disc.core q.2}.Finite := by
            refine hGenk.dp_fin.subset fun q ⟨hne, hEq⟩ => ⟨hne, ?_⟩
            have hpt (u : ClosedD2) : C₁.disc.core u = Φ₁ (C_k.disc.core u) := by
              rw [← discCoreMap4D_eq_core C₁.disc u, hCo₁_pt u.1, discCoreMap4D_eq_core C_k.disc u]
            rw [hpt q.1, hpt q.2] at hEq; exact Φ₁.injective hEq
          let z_mid : ℂ := p.parametrize θ₀
          have hzmid_b : z_mid ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr
            (surf.sites.norm_parametrize_lt_one hp (openSeamAnnulus_closedSeamAnnulus (unitCircle_subset_openSeamAnnulus hθ₀_unit)))
          have hzmid_r : z_mid ∈ surf.sites.remainingPlane (closedDisk (3 / 4)) := by
            have hpd := surf.sites.circle_mem_puncturedDisk hp hθ₀_unit
            rw [surf.sites.remainingPlane_iff]; intro q hq hm
            linarith [surf.sites.mem_puncturedPlane_iff.mp hpd.2 q hq, closedDisk_mem.mp hm]
          let mid_pt : M := T6.Φ (surf.parametrization (surf.sites.planeInclusion z_mid))
          have hOther₁ : (range C₁.disc.core ∩ T6.Φ '' surf.image) \ {mid_pt} ⊆ X_forb := by
            rw [hHit₁]; rintro y ⟨(hy | rfl), hne⟩
            · change y ∈ (range C_k.disc.core ∩ T6.Φ '' surf.image) \ {C_k.disc.core (y_hit idx)}
              rwa [← hx₀_eq]
            · exact (hne rfl).elim
          obtain ⟨Φ₂, C₂, O_X2, hOX2_o, hX_OX2, hΦ₂_out, hΦ₂_Z, hΦ₂_OX2, hΦ₂p, hFr₂, _, hCo₂, hCo₂_pt,
              hHit₂, hGen₂, _, hgerm₂, hsign₂⟩ :=
            p1bStep3_slide_plane_avoiding_balls P.orient C₁ surf T6.openW T6.smooth T6.injective T6.regular hr2_sub_W
              Fin.elim0 zero_lt_one (fun q => Fin.elim0 q) (fun q => Fin.elim0 q)
              hzmid_b (hz_props (x_t idx)).1.1 hzmid_r (hz_props (x_t idx)).1.2
              (fun q => Fin.elim0 q) (fun q => Fin.elim0 q)
              T6.openV (image_mono hr2_sub_W) hO_open hO_bdy hO_Z hK_Z
              hXf_fin hZ_disj_pl (by rw [hHit₁]; exact Or.inr rfl) hOther₁
              (fun h => hmid_nX1 (Or.inl h)) (hqtgt_eq ▸ hq_nX) ⟨hdp₁, htr₁, hnt₁, hdp_fin₁⟩
          refine ⟨Φ₁.trans Φ₂, C₂, O_X1 ∩ O_X2, hOX1_o.inter hOX2_o,
            subset_inter (subset_union_left.trans hX1_OX1) hX_OX2,
            fun x hx => by change Φ₂ (Φ₁ x) = x; rw [hΦ₁_out x hx, hΦ₂_out x hx],
            fun x hx => by change Φ₂ (Φ₁ x) = x; rw [hΦ₁_Z x hx, hΦ₂_Z x hx],
            fun x hx => by change Φ₂ (Φ₁ x) = x; rw [hΦ₁_OX1 x hx.1, hΦ₂_OX2 x hx.2],
            by change Φ₂ (Φ₁ _) = q_tgt; rw [hΦ₁p, hΦ₂p, hqtgt_eq],
            by rw [hFr₂, hFr₁, ← image_comp]; rfl,
            by rw [hCo₂, hCo₁, ← image_comp]; rfl,
            fun u => by change discCoreMap4D C₂.disc u = Φ₂ (Φ₁ (discCoreMap4D C_k.disc u)); rw [hCo₂_pt u, hCo₁_pt u],
            ?_, hGen₂, hgerm₂.trans hgerm₁, fun u₀ hu₀ hCu₀ => ?_⟩
          · rw [hHit₂, hHit₁, ← hqtgt_eq]; ext y; simp only [mem_union, Set.mem_sdiff, mem_singleton_iff]
            constructor
            · rintro (⟨(⟨hy, hnp⟩ | rfl), hnm⟩ | rfl)
              · exact Or.inl ⟨hy, hnp⟩
              · exact (hnm rfl).elim
              · exact Or.inr rfl
            · rintro (⟨hy, hnp⟩ | rfl)
              · refine Or.inl ⟨Or.inl ⟨hy, hnp⟩, fun h => hmid_nX1 (Or.inl (by
                  change mid_pt ∈ (range C_k.disc.core ∩ T6.Φ '' surf.image) \ {C_k.disc.core (y_hit idx)}
                  dsimp only [mid_pt]; rw [← hx₀_eq, ← h]; exact ⟨hy, hnp⟩))⟩
              · exact Or.inr rfl
          · exact (hsign₂ u₀ hu₀ (by rw [hCo₁_pt u₀, hCu₀, hΦ₁p])).trans (hsign₁ u₀ hu₀ hCu₀)
      obtain ⟨Φ_s, C_s, O_X, hOX_o, hX_OX, hΦs_out, hΦs_Z, hΦs_OX, hΦsp, hFrs, hCos, hCos_pt,
          hHits, hGens, hgs, hsgns⟩ := hStep
      have hCore_s (u : ClosedD2) : C_s.disc.core u = Φ_s (C_k.disc.core u) := by
        rw [← discCoreMap4D_eq_core C_s.disc u, hCos_pt u.1, discCoreMap4D_eq_core C_k.disc u]
      have hSet_s : {u : ClosedD2 | C_s.disc.core u ∈ T6.Φ '' surf.image} =
          {u : ClosedD2 | C_k.disc.core u ∈ T6.Φ '' surf.image} := by
        ext u; simp only [mem_ofPred_eq]; constructor
        · intro huS
          have hmem : C_s.disc.core u ∈ range C_s.disc.core ∩ T6.Φ '' surf.image := ⟨mem_range_self u, huS⟩
          rw [hHits] at hmem
          rcases hmem with ⟨⟨hCk, hS⟩, hne⟩ | hEq
          · exact (Φ_s.injective ((hCore_s u).symm.trans (hΦs_OX _ (hX_OX ⟨⟨hCk, hS⟩, hx₀_eq ▸ hne⟩)).symm)).symm ▸ hS
          · exact (Φ_s.injective ((hCore_s u).symm.trans (hEq.trans hΦsp.symm))).symm ▸ (hx₀_eq ▸ hC_idx_S)
        · intro huS
          by_cases hu_eq : u = y_hit idx
          · subst hu_eq; rw [hCore_s, ← hx₀_eq, hΦsp]; exact hF_core_sub_S (mem_range_self (x_t idx))
          · have hne : C_k.disc.core u ≠ T6.Φ (surf.parametrization x₀) := fun h => hu_eq (hy_uniq u (h.trans hx₀_eq))
            rw [hCore_s, hΦs_OX _ (hX_OX ⟨⟨mem_range_self u, huS⟩, hx₀_eq ▸ hne⟩)]; exact huS
      have hGood_s : P1BStep2GoodSurfaceHits P.orient C_s surf T6.Φ := by
        refine ⟨hSet_s.symm ▸ hGoodk.1, fun u huS => ?_⟩
        have huSk : C_k.disc.core u ∈ T6.Φ '' surf.image := by
          change u ∈ {v : ClosedD2 | C_k.disc.core v ∈ T6.Φ '' surf.image}; rwa [← hSet_s]
        obtain ⟨hu_open, hu_uniq, xu, hxu_reg, hxu_eq, hxu_sign⟩ := hGoodk.2 u huSk
        have hu_uniq_s : ∀ v : ClosedD2, C_s.disc.core v = C_s.disc.core u → v = u := fun v hv =>
          hu_uniq v (Φ_s.injective ((hCore_s v).symm.trans (hv.trans (hCore_s u))))
        by_cases hu_eq : u = y_hit idx
        · subst hu_eq; have hz := (hz_props (x_t idx)).1
          refine ⟨hu_open, hu_uniq_s, surf.sites.planeInclusion z_tgt, ft03a_plane_mem_regInt surf hz.1 hz.2,
            hqtgt_eq.symm.trans (hΦsp.symm.trans (by rw [hx₀_eq, hCore_s])), ?_⟩
          rw [hsgns (y_hit idx).1 (y_hit idx).2 (by rw [discCoreMap4D_eq_core C_k.disc, hx₀_eq])]; exact hx₀_sign
        · have hne : C_k.disc.core u ≠ C_k.disc.core (y_hit idx) := fun h => hu_eq (hy_uniq u h)
          have hmemO : C_k.disc.core u ∈ O_X := hX_OX ⟨⟨mem_range_self u, huSk⟩, hne⟩
          have hfix : C_s.disc.core u = C_k.disc.core u := (hCore_s u).trans (hΦs_OX _ hmemO)
          have hev : discCoreMap4D C_s.disc =ᶠ[𝓝 u.1] discCoreMap4D C_k.disc := by
            have hcont : ContinuousAt (discCoreMap4D C_k.disc) u.1 :=
              (C_k.disc.contMDiff_extMap.continuous.comp
                (continuous_euc2ProdToEuc4.comp (continuous_id.prodMk continuous_const))).continuousAt
            filter_upwards [hcont.eventually (hOX_o.mem_nhds (discCoreMap4D_eq_core C_k.disc u ▸ hmemO))] with v hv
            rw [hCos_pt v, hΦs_OX _ hv]
          refine ⟨hu_open, hu_uniq_s, xu, hxu_reg, hxu_eq.trans hfix.symm, ?_⟩
          rw [p1bStep2_surfaceOrientedSign4D_congr_nhds_gen P.orient surf T6.Φ _ hev]; exact hxu_sign
      refine ⟨Φ_k.trans Φ_s, C_s,
        fun x hx => by change Φ_s (Φ_k x) = x; rw [hΦk_out x hx, hΦs_out x hx],
        fun x hx => by change Φ_s (Φ_k x) = x; rw [hΦk_Z x hx, hΦs_Z x hx],
        by rw [hFrs, hFrk, ← image_comp]; rfl,
        by rw [hCos, hCok, ← image_comp]; rfl,
        fun u => by change discCoreMap4D C_s.disc u = Φ_s (Φ_k (discCoreMap4D C.disc u)); rw [hCos_pt u, hCok_pt u],
        hGens, hgs.trans hgk, hGood_s, hSet_s.trans hSetk, ?_, ?_⟩
      · intro i hi
        by_cases hik : i.1 < k
        · have hne : C_k.disc.core (y_hit i) ≠ C_k.disc.core (y_hit idx) := fun h =>
            (Nat.ne_of_lt hik) (congrArg Fin.val (hyhit_inj (hy_uniq (y_hit i) h)))
          have hiS : C_k.disc.core (y_hit i) ∈ T6.Φ '' surf.image := by
            change y_hit i ∈ {v | C_k.disc.core v ∈ T6.Φ '' surf.image}; rw [hSetk]; exact hyhit_mem i
          rw [hCore_s, hΦs_OX _ (hX_OX ⟨⟨mem_range_self _, hiS⟩, hne⟩), hDonek i hik]
        · have hi_eq : i = idx := Fin.ext (show i.1 = k by omega); subst hi_eq; rw [hCore_s, ← hx₀_eq, hΦsp]
      · intro i hi
        have hne_i : i ≠ idx := fun h => by have hv := congrArg Fin.val h; dsimp [idx] at hv; omega
        have hne : C_k.disc.core (y_hit i) ≠ C_k.disc.core (y_hit idx) := fun h =>
          hne_i (hyhit_inj (hy_uniq (y_hit i) h))
        have hiS : C_k.disc.core (y_hit i) ∈ T6.Φ '' surf.image := by
          change y_hit i ∈ {v | C_k.disc.core v ∈ T6.Φ '' surf.image}; rw [hSetk]; exact hyhit_mem i
        rw [hCore_s, hΦs_OX _ (hX_OX ⟨⟨mem_range_self _, hiS⟩, hne⟩), hRemk i (Nat.le_of_succ_le hi)]
  obtain ⟨Φ_sl, C_sl, hΦsl_out, hΦsl_Z, hFrsl, hCosl, hCosl_pt, _, hgsl, hGoodsl, hSetsl, hDonesl, _⟩ :=
    hSlideLoop n le_rfl
  have hCsl_open_U : C_sl.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_room := by
    rintro _ ⟨p, hp, rfl⟩
    by_cases hW : C_sl.disc.framing p ∈ T6.Φ '' T6.W
    · exact hW_U hW
    · obtain ⟨_, ⟨q, rfl⟩, hq⟩ := hFrsl ▸ mem_range_self p
      by_cases hqW : C.disc.framing q ∈ T6.Φ '' T6.W
      · exfalso; refine hW (hq ▸ ?_); by_contra hnot
        exact hnot ((Φ_sl.injective (hΦsl_out _ hnot)).symm ▸ hqW)
      · have hfix' : C_sl.disc.framing p = C.disc.framing q := hq.symm.trans (hΦsl_out _ hqW)
        by_cases hqo : (q.1 : Euc2) ∈ OpenD2
        · rw [hfix']; exact hC_open_U ⟨q, hqo, rfl⟩
        · exfalso
          have hq1 : ‖(q.1 : Euc2)‖ = 1 :=
            le_antisymm (mem_closedBall_zero_iff.mp q.1.2) (not_lt.mp fun h => hqo (mem_ball_zero_iff.mpr h))
          exact disjoint_left.mp C_sl.open_disj_bdy ⟨p, hp, rfl⟩
            (hfix'.symm ▸ ⟨⟨q, mem_sphere_zero_iff_norm.mpr hq1⟩, (C.disc.agrees_boundary _).symm⟩)
  have hCsl_core_sub : range C_sl.disc.core ⊆ range C.disc.core ∪ T6.Φ '' T6.W := by
    rintro _ ⟨u, rfl⟩
    have hpt : C_sl.disc.core u = Φ_sl (C.disc.core u) := by
      rw [← discCoreMap4D_eq_core C_sl.disc u, hCosl_pt u.1, discCoreMap4D_eq_core C.disc u]
    rw [hpt]
    by_cases hCu : C.disc.core u ∈ T6.Φ '' T6.W
    · right; by_contra hnot; exact hnot ((Φ_sl.injective (hΦsl_out _ hnot)).symm ▸ hCu)
    · left; rw [hΦsl_out _ hCu]; exact mem_range_self u
  have hCsl_disj_Kkeep : Disjoint (range C_sl.disc.core) K_keep := by
    rw [hCosl, disjoint_left]; rintro _ ⟨y, hyC, rfl⟩ hyK
    exact disjoint_left.mp hC_disj_Kkeep hyC ((Φ_sl.injective (hΦsl_Z _ (hKkeep_Z hyK)).symm) ▸ hyK)
  have hCsl_transv_F : ∀ i : Fin n,
      manifoldTransverseSign4D P.orient (discCoreMap4D C_sl.disc) (discCoreMap4D F_sub)
        (y_hit i).1 (x_t i).1 ≠ 0 := by
    intro i
    have hiS : C_sl.disc.core (y_hit i) ∈ T6.Φ '' surf.image := by
      change y_hit i ∈ {u | C_sl.disc.core u ∈ T6.Φ '' surf.image}; rw [hSetsl]; exact hyhit_mem i
    obtain ⟨_, _, xi, hxi_reg, hxi_eq, hxi_sign⟩ := hGoodsl.2 (y_hit i) hiS
    have hz := (hz_props (x_t i)).1
    have hz_src := ft03a_rem34_sub_chart surf.sites hz.2
    have hz_s : surf.sites.planeInclusion (z_sub (x_t i)) ∈ surf.sites.surface :=
      (surf.sites.planeInclusion_mem_surface_iff hz_src).mpr
        (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp hz.1).le)
    have hxi_eq_z : xi = surf.sites.planeInclusion (z_sub (x_t i)) :=
      surf.embeddingOn_parametrization.injOn hxi_reg.1.1 hz_s
        (T6.injective (hr2_sub_W (mem_image_of_mem _ hxi_reg.1.1)) (hr2_sub_W (mem_image_of_mem _ hz_s))
          (hxi_eq.trans ((hDonesl i i.2).trans (hz_props (x_t i)).2)))
    rw [hxi_eq_z, p1bStep2_surfaceOrientedSign4D_plane P.orient surf T6.Φ _ _ hz_src] at hxi_sign
    exact hF_transv_plane (discCoreMap4D C_sl.disc) (y_hit i).1 (x_t i).1 (hxt_open i)
      (by rw [discCoreMap4D_eq_core C_sl.disc, discCoreMap4D_eq_core F_sub]; exact hDonesl i i.2) hxi_sign
  -- Step 2: Eliminate all `n` hits on `F_sub` one by one!
  have hElimLoop : ∀ k : ℕ, k ≤ n →
      ∃ D_k : SmoothCap4D b,
        D_k.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_room ∧
        range D_k.disc.core ⊆ range C_sl.disc.core ∪ S.closedCarrier ∧
        ((D_k.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
          (C_sl.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
        Disjoint (range D_k.disc.core) K_keep ∧
        P1BStep2GoodSurfaceHits P.orient D_k surf T6.Φ ∧
        {u : ClosedD2 | D_k.disc.core u ∈ T6.Φ '' surf.image} =
          {u : ClosedD2 | ∃ i : Fin n, k ≤ i.1 ∧ u = y_hit i} ∧
        (∀ i : Fin n, k ≤ i.1 → D_k.disc.core (y_hit i) = F_sub.core (x_t i) ∧
          manifoldTransverseSign4D P.orient (discCoreMap4D D_k.disc) (discCoreMap4D F_sub)
            (y_hit i).1 (x_t i).1 ≠ 0) := by
    intro k; induction k with
    | zero =>
      intro _
      refine ⟨C_sl, hCsl_open_U, subset_union_left, EventuallyEq.rfl, hCsl_disj_Kkeep, hGoodsl, ?_,
        fun i _ => ⟨hDonesl i i.2, hCsl_transv_F i⟩⟩
      ext u; simp only [mem_ofPred_eq, Nat.zero_le, true_and]
      rw [show (C_sl.disc.core u ∈ T6.Φ '' surf.image) ↔ (u ∈ {v | C_sl.disc.core v ∈ T6.Φ '' surf.image}) from Iff.rfl, hSetsl]
      constructor
      · intro huS; have hm := hGood.1.mem_toFinset.mpr huS
        exact ⟨eHits.symm ⟨u, hm⟩, (congrArg Subtype.val (eHits.apply_symm_apply ⟨u, hm⟩)).symm⟩
      · rintro ⟨i, rfl⟩; exact hyhit_mem i
    | succ k ih =>
      intro hkle
      obtain ⟨D_k, hDk_U, hDk_sub, hDk_germ, hDk_K, hDk_good, hDk_hits, hDk_rem⟩ := ih (Nat.le_of_succ_le hkle)
      let idx : Fin n := ⟨k, hkle⟩
      have hidx_hit : D_k.disc.core (y_hit idx) ∈ T6.Φ '' surf.image := by
        change y_hit idx ∈ {u | D_k.disc.core u ∈ T6.Φ '' surf.image}; rw [hDk_hits]; exact ⟨idx, le_rfl, rfl⟩
      have hxe_nhit : ∀ u : ClosedD2, D_k.disc.core u ≠ discCoreMap4D F_sub x_end_sub := fun u hEq => by
        have hu_mem : u ∈ {v : ClosedD2 | D_k.disc.core v ∈ T6.Φ '' surf.image} := by
          change D_k.disc.core u ∈ T6.Φ '' surf.image
          rw [hEq, discCoreMap4D_eq_core F_sub ⟨x_end_sub, ball_subset_closedBall hxe_open⟩]
          exact hF_core_sub_S (mem_range_self _)
        rw [hDk_hits] at hu_mem; obtain ⟨i, hi, rfl⟩ := hu_mem
        rw [(hDk_rem i hi).1, discCoreMap4D_eq_core F_sub ⟨x_end_sub, ball_subset_closedBall hxe_open⟩] at hEq
        exact hxt_nend i (congrArg Subtype.val (hF_core_inj hEq))
      obtain ⟨D_next, hDn_U, hDn_sub, hDn_germ, hDn_K, hDn_hits, hDn_good, hDn_rem⟩ :=
        p1bStep3_stage2Dual_tube_one_hit T6 dec i₁ S F_sub hF_inj hF_bij hF_rng hF_core_sub_S hF_off_disj
          hxe_open hM_hit_eq hM_hit_tr hM_core_S_only D_k hDk_good hUroom_open hDk_U hS_U hKkeep_cpt hDk_K
          (Disjoint.union_left hS_disj_Kkeep hFsub_disj_Kb)
          (hDk_good.2 (y_hit idx) hidx_hit).1 (hxt_open idx) (hxt_nend idx)
          (hDk_rem idx le_rfl).1 (hDk_rem idx le_rfl).2 hxe_nhit
      refine ⟨D_next, hDn_U, hDn_sub.trans (union_subset hDk_sub subset_union_right),
        hDn_germ.trans hDk_germ, hDn_K, hDn_good, ?_, fun i hi => ?_⟩
      · rw [hDn_hits, hDk_hits]; ext u; simp only [Set.mem_sdiff, mem_singleton_iff, mem_ofPred_eq]
        constructor
        · rintro ⟨⟨i, hi, rfl⟩, hne⟩
          exact ⟨i, by by_contra hlt; push Not at hlt; exact hne (congrArg y_hit (Fin.ext (by dsimp [idx]; omega))), rfl⟩
        · rintro ⟨i, hi, rfl⟩
          exact ⟨⟨i, Nat.le_of_succ_le hi, rfl⟩, fun hEq => by have hv := congrArg Fin.val (hyhit_inj hEq); dsimp [idx] at hv; omega⟩
      · have hi_ge : k ≤ i.1 := Nat.le_of_succ_le hi
        have hne_i : y_hit i ≠ y_hit idx := fun hEq => by have hv := congrArg Fin.val (hyhit_inj hEq); dsimp [idx] at hv; omega
        have hiS : D_k.disc.core (y_hit i) ∈ T6.Φ '' surf.image := by
          change y_hit i ∈ {u | D_k.disc.core u ∈ T6.Φ '' surf.image}; rw [hDk_hits]; exact ⟨i, hi_ge, rfl⟩
        obtain ⟨hEq_i, hGerm_i⟩ := hDn_rem (y_hit i) hiS hne_i
        refine ⟨hEq_i.trans (hDk_rem i hi_ge).1, ?_⟩
        rw [p1bStep2_manifoldTransverseSign4D_congr_nhds P.orient hGerm_i EventuallyEq.rfl]
        exact (hDk_rem i hi_ge).2
  obtain ⟨D_fin, hDf_U, hDf_sub, hDf_germ, hDf_K, _, hDf_hits, _⟩ := hElimLoop n le_rfl
  refine ⟨D_fin, hDf_U, hDf_sub.trans (union_subset (hCsl_core_sub.trans subset_union_left) subset_union_right),
    hDf_germ.trans hgsl, ?_, hDf_K⟩
  rw [disjoint_left]; rintro _ ⟨u, rfl⟩ huS
  have hm : u ∈ {v : ClosedD2 | D_fin.disc.core v ∈ T6.Φ '' surf.image} := huS
  rw [hDf_hits] at hm; obtain ⟨i, hi, _⟩ := hm; exact Nat.not_lt.mpr hi i.2

end Stage2DualClearing

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_mapDiffeoRel_preserves_generic_and_signSum
#print axioms Poincare4DModern.Core.p1bStep3_avoid_smooth1DCurves_by_ambientDiffeo
#print axioms Poincare4DModern.Core.p1bStep3_stage2Dual_shrinkPatch
#print axioms Poincare4DModern.Core.p1bStep3_stage2Dual_clear_r2_hits
