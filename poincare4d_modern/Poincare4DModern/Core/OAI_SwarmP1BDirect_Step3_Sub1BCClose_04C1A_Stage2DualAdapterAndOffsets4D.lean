import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1BCClose_04B_AllR1Pi1AndStage1ChildClear4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1DClose_02_Prop181Interface4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmTorusStage2Pairing4D

/-!
# Pillar 1B Direct V2 Step 3A — Stage-2 Dual Adapter, Relative Genericity, & Parallel Offsets
(`OAI_SwarmP1BDirect_Step3_Sub1BCClose_04C1A_Stage2DualAdapterAndOffsets4D`)

Bridges `P1BStep3Stage2DualSphere` (`02_Prop181Interface4D`) into BOTH single-hit (`04A`/`04B`) and
sign-preserving opposite-sign paired (`04C1B`) immersed Stage-2 dual clearing:

1. **Section 1 — Planar Patch Orientation Transfer & `04A` Adapter**:
   - `p1bStep3_stage2Dual_zPatch_signTransfer`: proves `u ↦ complexToEuc2CLE_A8 (S.z_patch u)` is
     `C^∞` with bijective `fderiv` on `OpenD2` via `p1bStep2_framedSurface_planeChart`, yielding a
     constant sign `s_F ∈ {1, -1}` on `OpenD2` relating `manifoldTransverseSign4D` on `S.F_patch`
     to `p1bStep2_surfaceOrientedSign4D` (preserving opposite-sign pairs!).
   - `p1bStep3_stage2Dual_thinPatch`: normal-thins `S.F_patch` so `range framing \ range core` is
     100% disjoint from `T6.Φ '' (dec.r₂ i₁).surface.image`.
   - `P1BStep3Stage2DualSphere.toSingleImmersedDual`: converts any `P1BStep3Stage2DualSphere`
     directly into `04A`'s `P1BStep3SingleImmersedDualSphere`!
2. **Section 2 — Constant Normal-Offset Caps (`p1bStep3_offsetCap`)**:
   - Builds `(w, s)` normal-shifted & thinned `SmoothCap4D` preserving framing injectivity,
     open-interior disjointness (`Δ_w` vs `M_w`), and `discCoreMap4D = discOffsetCore4D`.
   - Proves `p1bStep3_rank1_not_transverse_4d` (a 2D sheet transverse to a 1D curve in 4D is
     automatically disjoint from it).
3. **Section 3 — Sign-Preserving Genericity of `C` Relative to `(S.Δ0, S.M0, S.b_m, S.F_patch)`**:
   - `p1bStep3_make_cap_generic_rel_stage2Dual`: uses `exists_small_normal_shift_transverse_and_avoiding`
     + `disc_pert_transverse_stability_self` + `disc_eliminate_bad_self_dp` so `C'` avoids
     `range S.b_m.core` and `selfDP(S.Δ0)`, is transverse & triple-free with `(S.Δ0, S.M0, S.F_patch)`,
     preserves `discSelfInterSignSum`, exact `𝓝ˢ attachingCircle` germ, `K_keep`, `U_room`, and
     admits a sign-preserving bijection on `C ∩ S.F_patch`!
4. **Section 4 — Two Parallel Normal Shifts of `(S.M0, S.Δ0)`**:
   - `p1bStep3_stage2Dual_two_parallel_offsets`: produces two distinct tiny parallel normal shifts
     `(M₁, Δ₁, V₁)` and `(M₂, Δ₂, V₂)` with `M₁ ∩ M₂ = ∅`, `M₁ ∩ Δ₂ = ∅`, `Δ₁ ∩ M₂ = ∅`,
     `C ∩ (V_i ∪ M_i_col) = ∅`, unique transverse `F_patch`-hits with the same sign as
     `S.M_hit_transv`, and sign-preserving bijections `C ∩ Δ_i ≃ C ∩ S.Δ0`,
     `C ∩ M_i ≃ C ∩ S.M0`, and `Δ₁ ∩ Δ₂ ≃ DP(S.Δ0)` (via `disc_parallelOffset_signs`)!

Zero `sorry`, zero `admit`, zero custom axioms.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real BigOperators
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

/-! ## Section 1 — Planar Patch Orientation Transfer & `P1BStep3SingleImmersedDualSphere` Adapter -/

section Stage2DualAdapter

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

private lemma sub1BC04C1A_rem34_sub_chart (C : HandleSites) :
    C.remainingPlane (closedDisk (3 / 4)) ⊆ C.planeChartSource := by
  intro z hz
  rw [HandleSites.planeChartSource, C.remainingPlane_iff]
  intro p hp hmem
  exact C.remainingPlane_iff.mp hz p hp (closedDisk_mem.mpr ((closedDisk_mem.mp hmem).trans (by norm_num)))

private lemma sub1BC04C1A_r2_sub_W
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower) (i₁ : dec.r₁.Outlet) :
    (dec.r₂ i₁).surface.image ⊆ T6.W := by
  have hh1_tow : (dec.h₁ i₁).support ⊆ T6.tower.support := fun x hx => by
    rw [dec.eq₁]; exact Tower.child_subset dec.h₁ i₁ hx
  have hr2_h1 : (dec.r₂ i₁).surface.image ⊆ (dec.h₁ i₁).support :=
    subset_union_left.trans (p1bStep3_h1_support_eq_r2_union_h2 dec i₁).symm.subset
  exact (hr2_h1.trans hh1_tow).trans (subset_union_left.trans T6.base_sub)

private lemma sub1BC04C1A_planeChart_core_eq
    (S : FramedSurface) (Φ_emb : complexTwoSpace → M) (z : ℂ) :
    p1bStep2_planeChartMap S Φ_emb (euc2ProdToEuc4 (complexToEuc2CLE_A8 z, 0)) =
      Φ_emb (S.parametrization (S.sites.planeInclusion z)) := by
  simp [p1bStep2_planeChartMap, FramedSurface.parametrization, HandleSites.thickenedBase,
    euc4ToEuc2Prod_euc2ProdToEuc4]

/-- **Planar Patch Orientation Transfer (`p1bStep3_stage2Dual_zPatch_signTransfer`)**:
For any `S : P1BStep3Stage2DualSphere T6 dec i₁`, the planar transition map
`u ↦ complexToEuc2CLE_A8 (S.z_patch u)` is `C^∞` with bijective `fderiv` on `OpenD2`, so there
is a **constant sign** `s_F ∈ {1, -1}` on `OpenD2` relating `manifoldTransverseSign4D` against
`S.F_patch` to `p1bStep2_surfaceOrientedSign4D` on `(dec.r₂ i₁).surface`! -/
theorem p1bStep3_stage2Dual_zPatch_signTransfer
    {k : OG.κ} {T6 : P1BDirectRerootedSixLevel D H5.U k}
    {dec : SixLevelTowerDecomp T6.tower} {i₁ : dec.r₁.Outlet}
    (S : P1BStep3Stage2DualSphere T6 dec i₁) :
    ∃ s_F : ℤ, (s_F = 1 ∨ s_F = -1) ∧
      ∀ (α : Euc2 → M) (y x : Euc2) (hx : x ∈ OpenD2),
        α y = discCoreMap4D S.F_patch x →
        manifoldTransverseSign4D P.orient α (discCoreMap4D S.F_patch) y x =
          s_F * p1bStep2_surfaceOrientedSign4D P.orient (dec.r₂ i₁).surface T6.Φ α y
            ((dec.r₂ i₁).surface.sites.planeInclusion (S.z_patch ⟨x, ball_subset_closedBall hx⟩)) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  let surf := (dec.r₂ i₁).surface
  have hImg_sub : surf.image ⊆ T6.W := sub1BC04C1A_r2_sub_W T6 dec i₁
  let K_pl : Set Euc2 := (fun x : ClosedD2 => complexToEuc2CLE_A8 (S.z_patch x)) '' univ
  have hK_cpt : IsCompact K_pl :=
    isCompact_univ.image (complexToEuc2CLE_A8.continuous.comp S.z_cont)
  have hK_src : ∀ u ∈ K_pl, complexToEuc2CLE_A8.symm u ∈ surf.sites.planeChartSource := by
    rintro _ ⟨x, -, rfl⟩
    simpa using sub1BC04C1A_rem34_sub_chart surf.sites (S.z_props x).1.2
  have hK_disk : ∀ u ∈ K_pl, ‖u‖ ≤ 1 := by
    rintro _ ⟨x, -, rfl⟩
    have hlt := mem_ball_zero_iff.mp (S.z_props x).1.1
    simpa [complexToEuc2CLE_A8_norm] using hlt.le
  obtain ⟨W, inv, r_norm, hr_pos, hW_o, hFW_o, hF_cd, hinv_cd, hleft, hright, _, _, hBox⟩ :=
    p1bStep2_framedSurface_planeChart surf T6.openW T6.smooth T6.injective T6.regular
      hImg_sub hK_cpt hK_src hK_disk
  let F_pl := p1bStep2_planeChartMap surf T6.Φ
  let ψ : Euc2 → Euc2 := fun u => (euc4ToEuc2Prod (inv (discCoreMap4D S.F_patch u))).1
  have hFcore_mem_FW : ∀ x : ClosedD2, discCoreMap4D S.F_patch x.1 ∈ F_pl '' W := fun x => by
    have hEq : discCoreMap4D S.F_patch x.1 = F_pl (euc2ProdToEuc4 (complexToEuc2CLE_A8 (S.z_patch x), 0)) := by
      rw [discCoreMap4D_eq_core S.F_patch x, (S.z_props x).2, sub1BC04C1A_planeChart_core_eq]
    rw [hEq]
    exact ⟨_, hBox _ ⟨x, trivial, rfl⟩ 0 (by simpa using hr_pos), rfl⟩
  have hψ_eq : ∀ x : ClosedD2, ψ x.1 = complexToEuc2CLE_A8 (S.z_patch x) := fun x => by
    have hEq : discCoreMap4D S.F_patch x.1 = F_pl (euc2ProdToEuc4 (complexToEuc2CLE_A8 (S.z_patch x), 0)) := by
      rw [discCoreMap4D_eq_core S.F_patch x, (S.z_props x).2, sub1BC04C1A_planeChart_core_eq]
    have hw : euc2ProdToEuc4 (complexToEuc2CLE_A8 (S.z_patch x), 0) ∈ W :=
      hBox _ ⟨x, trivial, rfl⟩ 0 (by simpa using hr_pos)
    dsimp only [ψ]; rw [hEq, hleft _ hw, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hcore_sm : ContMDiff (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D S.F_patch) :=
    S.F_patch.contMDiff_extMap.comp (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contMDiff
  have hψ_cd : ContDiffOn ℝ ∞ ψ OpenD2 := by
    intro u hu
    have h1 : ContMDiffAt (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (inv ∘ discCoreMap4D S.F_patch) u :=
      (hinv_cd.contMDiffAt (hFW_o.mem_nhds (hFcore_mem_FW ⟨u, ball_subset_closedBall hu⟩))).comp u
        hcore_sm.contMDiffAt
    exact (euc4FstCLM.contDiff.contDiffAt.comp u (contMDiffAt_iff_contDiffAt.mp h1)).contDiffWithinAt
  have hψ_bij : ∀ u ∈ OpenD2, Function.Bijective (fderiv ℝ ψ u) := fun u hu => by
    let uC : ClosedD2 := ⟨u, ball_subset_closedBall hu⟩
    have hG_ev : (fun w => inv (discCoreMap4D S.F_patch w)) =ᶠ[𝓝 u] (fun w => euc2ProdToEuc4 (ψ w, 0)) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hu] with w hw
      let wC : ClosedD2 := ⟨w, ball_subset_closedBall hw⟩
      have hEq : discCoreMap4D S.F_patch w = F_pl (euc2ProdToEuc4 (complexToEuc2CLE_A8 (S.z_patch wC), 0)) := by
        rw [discCoreMap4D_eq_core S.F_patch wC, (S.z_props wC).2, sub1BC04C1A_planeChart_core_eq]
      have hW_mem : euc2ProdToEuc4 (complexToEuc2CLE_A8 (S.z_patch wC), 0) ∈ W :=
        hBox _ ⟨wC, trivial, rfl⟩ 0 (by simpa using hr_pos)
      rw [hEq, hleft _ hW_mem, hψ_eq wC]
    have hinv_diff : DifferentiableAt ℝ (inv ∘ discCoreMap4D S.F_patch) u :=
      (contMDiffAt_iff_contDiffAt.mp
        ((hinv_cd.contMDiffAt (hFW_o.mem_nhds (hFcore_mem_FW uC))).comp u hcore_sm.contMDiffAt)).differentiableAt (by simp)
    have hcore_diff_ch : DifferentiableAt ℝ (chartAt Euc4 (discCoreMap4D S.F_patch u) ∘ discCoreMap4D S.F_patch) u := by
      let c := chartAt Euc4 (discCoreMap4D S.F_patch u)
      exact (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (c.open_source.mem_nhds (mem_chart_source _ _))).comp u hcore_sm.contMDiffAt)).differentiableAt (by simp)
    have hch_inv_diff : DifferentiableAt ℝ (chartAt Euc4 (discCoreMap4D S.F_patch u) ∘ F_pl)
        (inv (discCoreMap4D S.F_patch u)) := by
      let c := chartAt Euc4 (discCoreMap4D S.F_patch u)
      have hmemW : inv (discCoreMap4D S.F_patch u) ∈ W := by
        have hEq : discCoreMap4D S.F_patch u = F_pl (euc2ProdToEuc4 (complexToEuc2CLE_A8 (S.z_patch uC), 0)) := by
          rw [discCoreMap4D_eq_core S.F_patch uC, (S.z_props uC).2, sub1BC04C1A_planeChart_core_eq]
        rw [hEq, hleft _ (hBox _ ⟨uC, trivial, rfl⟩ 0 (by simpa using hr_pos))]
        exact hBox _ ⟨uC, trivial, rfl⟩ 0 (by simpa using hr_pos)
      have hF_at := hF_cd.contMDiffAt (hW_o.mem_nhds hmemW)
      have hFr : F_pl (inv (discCoreMap4D S.F_patch u)) = discCoreMap4D S.F_patch u :=
        hright _ (hFcore_mem_FW uC)
      have hc_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ c (F_pl (inv (discCoreMap4D S.F_patch u))) :=
        hFr.symm ▸ (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          (c.open_source.mem_nhds (mem_chart_source _ _))
      exact (contMDiffAt_iff_contDiffAt.mp (hc_at.comp _ hF_at)).differentiableAt (by simp)
    have hcomp_ev : (chartAt Euc4 (discCoreMap4D S.F_patch u) ∘ discCoreMap4D S.F_patch) =ᶠ[𝓝 u]
        ((chartAt Euc4 (discCoreMap4D S.F_patch u) ∘ F_pl) ∘ (inv ∘ discCoreMap4D S.F_patch)) := by
      filter_upwards [hcore_sm.continuous.continuousAt.eventually (hFW_o.mem_nhds (hFcore_mem_FW uC))] with w hw
      change chartAt Euc4 _ (discCoreMap4D S.F_patch w) = chartAt Euc4 _ (F_pl (inv (discCoreMap4D S.F_patch w)))
      rw [hright _ hw]
    have hcore_inj : Injective (fderiv ℝ (chartAt Euc4 (discCoreMap4D S.F_patch u) ∘ discCoreMap4D S.F_patch) u) := by
      let j₀ : Euc2 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp (ContinuousLinearMap.id ℝ Euc2 |>.prod 0)
      have hj₀_inj : Injective j₀ := fun v₁ v₂ h => by
        have hp := congrArg (fun z => (euc4ToEuc2Prod z).1) h
        simpa [j₀, euc4ToEuc2Prod_euc2ProdToEuc4] using hp
      have hFext_diff : DifferentiableAt ℝ (chartAt Euc4 (S.F_patch.extMap (euc2ProdToEuc4 (u, 0))) ∘ S.F_patch.extMap)
          (euc2ProdToEuc4 (u, 0)) := by
        let c := chartAt Euc4 (S.F_patch.extMap (euc2ProdToEuc4 (u, 0)))
        exact (contMDiffAt_iff_contDiffAt.mp
          (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
            (c.open_source.mem_nhds (mem_chart_source _ _))).comp _ S.F_patch.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
      have hfd_eq : fderiv ℝ (chartAt Euc4 (discCoreMap4D S.F_patch u) ∘ discCoreMap4D S.F_patch) u =
          (fderiv ℝ (chartAt Euc4 (S.F_patch.extMap (euc2ProdToEuc4 (u, 0))) ∘ S.F_patch.extMap) (euc2ProdToEuc4 (u, 0))).comp j₀ :=
        (hFext_diff.hasFDerivAt.comp u j₀.hasFDerivAt).fderiv
      rw [hfd_eq]
      exact (S.F_bij (uC, ⟨0, mem_closedBall_self zero_le_one⟩)).1.comp hj₀_inj
    have hψ_inj : Injective (fderiv ℝ ψ u) := fun v₁ v₂ hv => by
      have hψ_diff : DifferentiableAt ℝ ψ u := (hψ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hu)).differentiableAt (by simp)
      have hfdG : fderiv ℝ (inv ∘ discCoreMap4D S.F_patch) u =
          euc2ProdToEuc4CLM.comp ((fderiv ℝ ψ u).prod 0) := by
        rw [hG_ev.fderiv_eq]
        exact (euc2ProdToEuc4CLM.hasFDerivAt.comp u (hψ_diff.hasFDerivAt.prodMk (hasFDerivAt_const (0 : Euc2) u))).fderiv
      have hfd_ch : fderiv ℝ (chartAt Euc4 (discCoreMap4D S.F_patch u) ∘ discCoreMap4D S.F_patch) u =
          (fderiv ℝ (chartAt Euc4 (discCoreMap4D S.F_patch u) ∘ F_pl) (inv (discCoreMap4D S.F_patch u))).comp
            (fderiv ℝ (inv ∘ discCoreMap4D S.F_patch) u) := by
        rw [hcomp_ev.fderiv_eq]; exact (hch_inv_diff.hasFDerivAt.comp u hinv_diff.hasFDerivAt).fderiv
      apply hcore_inj
      rw [hfd_ch, hfdG]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.zero_apply, hv]
    exact ⟨hψ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hψ_inj⟩
  have hdet_ne : ∀ u ∈ OpenD2, LinearMap.det (fderiv ℝ ψ u).toLinearMap ≠ 0 := fun u hu =>
    det_ne_zero_of_bijective_euc2 (hψ_bij u hu)
  have hdet_cont : ContinuousOn (fun u => LinearMap.det (fderiv ℝ ψ u).toLinearMap) OpenD2 := by
    have hfd_cont : ContinuousOn (fderiv ℝ ψ) OpenD2 :=
      (hψ_cd.continuousOn_fderiv_of_isOpen Metric.isOpen_ball (by simp))
    have h1 : Continuous (fun L : Euc2 →L[ℝ] Euc2 => LinearMap.det L.toLinearMap) := by
      have hMat : (fun L : Euc2 →L[ℝ] Euc2 => LinearMap.det L.toLinearMap) =
          fun L => Matrix.det (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
            (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis L.toLinearMap) := by
        funext L; exact (LinearMap.det_toMatrix _ _).symm
      rw [hMat]
      refine continuous_finset_sum _ fun σ _ => continuous_const.mul (continuous_finset_prod _ fun i _ => ?_)
      have hproj : Continuous (fun L : Euc2 →L[ℝ] Euc2 =>
          (EuclideanSpace.basisFun (Fin 2) ℝ).repr (L ((EuclideanSpace.basisFun (Fin 2) ℝ) i)) (σ i)) :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (σ i)).continuous).comp
          ((ContinuousLinearMap.apply ℝ Euc2 ((EuclideanSpace.basisFun (Fin 2) ℝ) i)).continuous)
      exact hproj
    exact h1.comp_continuousOn hfd_cont
  let s_F : ℤ := if 0 < LinearMap.det (fderiv ℝ ψ 0).toLinearMap then 1 else -1
  have hsF_pm : s_F = 1 ∨ s_F = -1 := by dsimp [s_F]; split_ifs <;> simp
  have hdet_const_sign : ∀ u ∈ OpenD2,
      (if 0 < LinearMap.det (fderiv ℝ ψ u).toLinearMap then (1 : ℤ) else -1) = s_F := by
    intro u hu
    have hconn : IsPreconnected OpenD2 := (convex_ball (0 : Euc2) 1).isPreconnected
    have h0_mem : (0 : Euc2) ∈ OpenD2 := Metric.mem_ball_self zero_lt_one
    have hImg_conn : IsPreconnected ((fun v => LinearMap.det (fderiv ℝ ψ v).toLinearMap) '' OpenD2) :=
      hconn.image _ hdet_cont
    have hno0 : (0 : ℝ) ∉ (fun v => LinearMap.det (fderiv ℝ ψ v).toLinearMap) '' OpenD2 := by
      rintro ⟨v, hv, hv0⟩; exact hdet_ne v hv hv0
    by_cases hpos0 : 0 < LinearMap.det (fderiv ℝ ψ 0).toLinearMap
    · have hposu : 0 < LinearMap.det (fderiv ℝ ψ u).toLinearMap := by
        by_contra hle; push Not at hle
        have hlt : LinearMap.det (fderiv ℝ ψ u).toLinearMap < 0 := lt_of_le_of_ne hle (hdet_ne u hu)
        exact hno0 (hImg_conn.intermediate_value ⟨u, hu, rfl⟩ ⟨0, h0_mem, rfl⟩ ⟨hlt.le, hpos0.le⟩)
      simp [s_F, hpos0, hposu]
    · have hlt0 : LinearMap.det (fderiv ℝ ψ 0).toLinearMap < 0 := lt_of_le_of_ne (not_lt.mp hpos0) (hdet_ne 0 h0_mem)
      have hltu : LinearMap.det (fderiv ℝ ψ u).toLinearMap < 0 := by
        by_contra hge; push Not at hge
        have hgt : 0 < LinearMap.det (fderiv ℝ ψ u).toLinearMap := lt_of_le_of_ne hge (hdet_ne u hu).symm
        exact hno0 (hImg_conn.intermediate_value ⟨0, h0_mem, rfl⟩ ⟨u, hu, rfl⟩ ⟨hlt0.le, hgt.le⟩)
      simp [s_F, hpos0, not_lt.mpr hltu.le]
  refine ⟨s_F, hsF_pm, fun α y x hx hEq => ?_⟩
  let xC : ClosedD2 := ⟨x, ball_subset_closedBall hx⟩
  have hz_src : S.z_patch xC ∈ surf.sites.planeChartSource :=
    sub1BC04C1A_rem34_sub_chart surf.sites (S.z_props xC).1.2
  rw [p1bStep2_surfaceOrientedSign4D_plane P.orient surf T6.Φ α y hz_src]
  let β : Euc2 → M := fun u => F_pl (euc2ProdToEuc4 (u, 0))
  have hF_ev : discCoreMap4D S.F_patch =ᶠ[𝓝 x] (β ∘ ψ) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hx] with w hw
    let wC : ClosedD2 := ⟨w, ball_subset_closedBall hw⟩
    change discCoreMap4D S.F_patch w = F_pl (euc2ProdToEuc4 (ψ w, 0))
    rw [hψ_eq wC, discCoreMap4D_eq_core S.F_patch wC, (S.z_props wC).2, sub1BC04C1A_planeChart_core_eq]
  have hβ_diff : DifferentiableAt ℝ (chartAt Euc4 (β (ψ x)) ∘ β) (ψ x) := by
    have hw : euc2ProdToEuc4 (ψ x, 0) ∈ W := by
      rw [hψ_eq xC]; exact hBox _ ⟨xC, trivial, rfl⟩ 0 (by simpa using hr_pos)
    have hβ_at : ContMDiffAt (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ β (ψ x) :=
      (hF_cd.contMDiffAt (hW_o.mem_nhds hw)).comp (ψ x)
        (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contMDiff.contMDiffAt
    let c := chartAt Euc4 (β (ψ x))
    exact (contMDiffAt_iff_contDiffAt.mp
      (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        (c.open_source.mem_nhds (mem_chart_source _ _))).comp (ψ x) hβ_at)).differentiableAt (by simp)
  have hψ_diff : DifferentiableAt ℝ ψ x := (hψ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hx)).differentiableAt (by simp)
  have hEq' : discCoreMap4D S.F_patch x = α y := hEq.symm
  have hEq_β : β (ψ x) = α y := (hF_ev.eq_of_nhds).symm.trans hEq'
  rw [manifoldTransverseSign4D_swap P.orient hEq,
    p1bStep2_manifoldTransverseSign4D_congr_nhds P.orient hF_ev EventuallyEq.rfl,
    manifoldTransverseSign4D_comp_diffeo_left P.orient hβ_diff hψ_diff (hdet_ne x hx),
    hdet_const_sign x hx, hψ_eq xC,
    manifoldTransverseSign4D_swap P.orient (show β (complexToEuc2CLE_A8 (S.z_patch xC)) = α y from hψ_eq xC ▸ hEq_β)]
  ring

/-- **Normal-Thinning of `S.F_patch` off `r₂.surface.image` (`p1bStep3_stage2Dual_thinPatch`)**:
Finds `ρ_F ∈ (0, 1]` such that scaling `S.F_patch`'s normal fiber by `ρ_F` keeps the exact same
core, `F_inj`, `F_bij`, `F_range_sub`, `M_hit_eq`, `M_hit_transv`, `M_hit_uniq`, AND ensures
`Disjoint (range F_thin.framing \ range F_thin.core) (T6.Φ '' (dec.r₂ i₁).surface.image)`! -/
theorem p1bStep3_stage2Dual_thinPatch
    {k : OG.κ} {T6 : P1BDirectRerootedSixLevel D H5.U k}
    {dec : SixLevelTowerDecomp T6.tower} {i₁ : dec.r₁.Outlet}
    (S : P1BStep3Stage2DualSphere T6 dec i₁) :
    ∃ (ρ_F : ℝ) (b_F' : FramedDiskBoundary M OG.obstacleWExt) (F' : CInfFramedDisc b_F'),
      0 < ρ_F ∧ ρ_F ≤ 1 ∧
      Function.Injective F'.framing ∧
      (∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (F'.extMap (handleToEuc4 p)) ∘ F'.extMap) (handleToEuc4 p))) ∧
      range F'.framing ⊆ range S.F_patch.framing ∧
      (∀ u : ClosedD2, F'.core u = S.F_patch.core u) ∧
      discCoreMap4D F' = discCoreMap4D S.F_patch ∧
      Disjoint (range F'.framing \ range F'.core) (T6.Φ '' (dec.r₂ i₁).surface.image) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    (((isCompact_sphere (0 : Euc2) 1).isClosed.preimage (continuous_subtype_val.comp continuous_fst) :
      IsClosed attachingRegion).isCompact)
  let surf := (dec.r₂ i₁).surface
  have hImg_sub : surf.image ⊆ T6.W := sub1BC04C1A_r2_sub_W T6 dec i₁
  let K_pl : Set Euc2 := (fun x : ClosedD2 => complexToEuc2CLE_A8 (S.z_patch x)) '' univ
  have hK_cpt : IsCompact K_pl := isCompact_univ.image (complexToEuc2CLE_A8.continuous.comp S.z_cont)
  have hK_src : ∀ u ∈ K_pl, complexToEuc2CLE_A8.symm u ∈ surf.sites.planeChartSource := by
    rintro _ ⟨x, -, rfl⟩; simpa using sub1BC04C1A_rem34_sub_chart surf.sites (S.z_props x).1.2
  have hK_disk : ∀ u ∈ K_pl, ‖u‖ ≤ 1 := by
    rintro _ ⟨x, -, rfl⟩
    simpa [complexToEuc2CLE_A8_norm] using (mem_ball_zero_iff.mp (S.z_props x).1.1).le
  obtain ⟨W, inv, r_norm, hr_pos, hW_o, hFW_o, hF_cd, hinv_cd, hleft, hright, _, hW_surf, hBox⟩ :=
    p1bStep2_framedSurface_planeChart surf T6.openW T6.smooth T6.injective T6.regular
      hImg_sub hK_cpt hK_src hK_disk
  let F_pl := p1bStep2_planeChartMap surf T6.Φ
  -- Around every `(u, 0)` with `u ∈ ClosedD2`, `inv ∘ S.F_patch.extMap` maps into `W` and its
  -- 2nd component `g(u', v)` has invertible `D_v g(u, 0)` and `g(u', 0) = 0` near `(u, 0)`.
  let g : Euc4 → Euc2 := fun z => (euc4ToEuc2Prod (inv (S.F_patch.extMap z))).2
  have hFcore_mem : ∀ u ∈ ClosedD2, S.F_patch.extMap (euc2ProdToEuc4 (u, 0)) ∈ F_pl '' W := fun u hu => by
    let uC : ClosedD2 := ⟨u, hu⟩
    have hEq : S.F_patch.extMap (euc2ProdToEuc4 (u, 0)) =
        F_pl (euc2ProdToEuc4 (complexToEuc2CLE_A8 (S.z_patch uC), 0)) := by
      rw [S.F_patch.extMap_eq (uC, ⟨0, mem_closedBall_self zero_le_one⟩)]
      change S.F_patch.core uC = _
      rw [(S.z_props uC).2, sub1BC04C1A_planeChart_core_eq]
    rw [hEq]; exact ⟨_, hBox _ ⟨uC, trivial, rfl⟩ 0 (by simpa using hr_pos), rfl⟩
  have hloc : ∀ u ∈ ClosedD2, ∃ δ > 0, ∀ u' ∈ ClosedD2, ‖u' - u‖ < δ → ∀ v : Euc2,
      0 < ‖v‖ → ‖v‖ < δ → S.F_patch.extMap (euc2ProdToEuc4 (u', v)) ∉ T6.Φ '' surf.image := by
    intro u hu
    let uC : ClosedD2 := ⟨u, hu⟩
    let z₀ : Euc4 := euc2ProdToEuc4 (u, 0)
    have hInv_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (inv ∘ S.F_patch.extMap) z₀ :=
      (hinv_cd.contMDiffAt (hFW_o.mem_nhds (hFcore_mem u hu))).comp z₀ S.F_patch.contMDiff_extMap.contMDiffAt
    have hInv_cd : ContDiffAt ℝ ∞ (inv ∘ S.F_patch.extMap) z₀ := contMDiffAt_iff_contDiffAt.mp hInv_at
    -- `inv ∘ S.F_patch.extMap` has bijective `fderiv` at `z₀`:
    have hInv_bij : Function.Bijective (fderiv ℝ (inv ∘ S.F_patch.extMap) z₀) := by
      let c := chartAt Euc4 (S.F_patch.extMap z₀)
      have hw0 : inv (S.F_patch.extMap z₀) ∈ W := by
        have hEq : S.F_patch.extMap z₀ = F_pl (euc2ProdToEuc4 (complexToEuc2CLE_A8 (S.z_patch uC), 0)) := by
          rw [S.F_patch.extMap_eq (uC, ⟨0, mem_closedBall_self zero_le_one⟩)]
          change S.F_patch.core uC = _; rw [(S.z_props uC).2, sub1BC04C1A_planeChart_core_eq]
        rw [hEq, hleft _ (hBox _ ⟨uC, trivial, rfl⟩ 0 (by simpa using hr_pos))]
        exact hBox _ ⟨uC, trivial, rfl⟩ 0 (by simpa using hr_pos)
      have hFr : F_pl (inv (S.F_patch.extMap z₀)) = S.F_patch.extMap z₀ := hright _ (hFcore_mem u hu)
      have hcF_diff : DifferentiableAt ℝ (c ∘ F_pl) (inv (S.F_patch.extMap z₀)) :=
        (contMDiffAt_iff_contDiffAt.mp
          ((hFr.symm ▸ (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
            (c.open_source.mem_nhds (mem_chart_source _ _))).comp _ (hF_cd.contMDiffAt (hW_o.mem_nhds hw0)))).differentiableAt (by simp)
      have hcomp_ev : (c ∘ S.F_patch.extMap) =ᶠ[𝓝 z₀] ((c ∘ F_pl) ∘ (inv ∘ S.F_patch.extMap)) := by
        filter_upwards [S.F_patch.contMDiff_extMap.continuous.continuousAt.eventually
          (hFW_o.mem_nhds (hFcore_mem u hu))] with z hz
        change c (S.F_patch.extMap z) = c (F_pl (inv (S.F_patch.extMap z)))
        rw [hright _ hz]
      have hfd := (hcF_diff.hasFDerivAt.comp z₀ (hInv_cd.differentiableAt (by simp)).hasFDerivAt).fderiv
      rw [← hcomp_ev.fderiv_eq] at hfd
      have hbij := S.F_bij (uC, ⟨0, mem_closedBall_self zero_le_one⟩)
      change Function.Bijective (fderiv ℝ (c ∘ S.F_patch.extMap) z₀) at hbij
      rw [hfd] at hbij
      have hinj : Injective (fderiv ℝ (inv ∘ S.F_patch.extMap) z₀) := Function.Injective.of_comp hbij.1
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    -- Notice `g(u', 0) = 0` for all `u' ∈ ClosedD2`:
    have hg_zero : ∀ u' ∈ ClosedD2, g (euc2ProdToEuc4 (u', 0)) = 0 := fun u' hu' => by
      let u'C : ClosedD2 := ⟨u', hu'⟩
      have hEq : S.F_patch.extMap (euc2ProdToEuc4 (u', 0)) =
          F_pl (euc2ProdToEuc4 (complexToEuc2CLE_A8 (S.z_patch u'C), 0)) := by
        rw [S.F_patch.extMap_eq (u'C, ⟨0, mem_closedBall_self zero_le_one⟩)]
        change S.F_patch.core u'C = _; rw [(S.z_props u'C).2, sub1BC04C1A_planeChart_core_eq]
      dsimp only [g]
      rw [hEq, hleft _ (hBox _ ⟨u'C, trivial, rfl⟩ 0 (by simpa using hr_pos)), euc4ToEuc2Prod_euc2ProdToEuc4]
    -- `D_u g(z₀) = 0` (since `g(u', 0) = 0` on `ClosedD2`, which has nonempty interior and contains `u` as a limit of interior/radial rays):
    let Dg : Euc4 →L[ℝ] Euc2 := euc4SndCLM.comp (fderiv ℝ (inv ∘ S.F_patch.extMap) z₀)
    have hDg_strict : HasStrictFDerivAt g Dg z₀ :=
      euc4SndCLM.hasStrictFDerivAt.comp z₀ (hInv_cd.hasStrictFDerivAt (by simp))
    have hDg_horiz : ∀ h : Euc2, Dg (euc2ProdToEuc4 (h, 0)) = 0 := by
      -- On `ClosedD2`, for any `h` with `u + t • h ∈ ClosedD2` for small `t > 0` (specifically, all `h` in
      -- the nonempty open cone `ball (-u) 1`, which spans `Euc2`!), `t ↦ g(u + t • h, 0) = 0` has right derivative 0!
      have hcone : ∀ h : Euc2, ‖u + h‖ < 1 → Dg (euc2ProdToEuc4 (h, 0)) = 0 := fun h hh => by
        have hderiv : HasDerivAt (fun t : ℝ => g (euc2ProdToEuc4 (u + t • h, 0))) (Dg (euc2ProdToEuc4 (h, 0))) 0 := by
          have h1 : HasDerivAt (fun t : ℝ => euc2ProdToEuc4 (u + t • h, (0 : Euc2)))
              (euc2ProdToEuc4 (h, 0)) 0 := by
            have hlin : (fun t : ℝ => euc2ProdToEuc4 (u + t • h, (0 : Euc2))) =
                fun t => z₀ + t • euc2ProdToEuc4 (h, 0) := by
              funext t; change euc2ProdToEuc4CLM (u + t • h, 0) = euc2ProdToEuc4CLM (u, 0) + t • euc2ProdToEuc4CLM (h, 0)
              rw [← map_smul, ← map_add]; simp
            rw [hlin]
            simpa using (hasDerivAt_id (0 : ℝ)).smul_const (euc2ProdToEuc4 (h, 0)) |>.const_add z₀
          have h0 : euc2ProdToEuc4 (u + (0 : ℝ) • h, 0) = z₀ := by simp [z₀]
          exact (hDg_strict.hasFDerivAt.comp_hasDerivAt 0 (h0.symm ▸ h1))
        have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), g (euc2ProdToEuc4 (u + t • h, 0)) = 0 := by
          filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
          apply hg_zero
          rw [ClosedD2, mem_closedBall_zero_iff]
          have hconv : u + t • h = (1 - t) • u + t • (u + h) := by
            rw [smul_add, sub_smul, one_smul]; abel
          rw [hconv]
          calc ‖(1 - t) • u + t • (u + h)‖
              ≤ ‖(1 - t) • u‖ + ‖t • (u + h)‖ := norm_add_le _ _
            _ = (1 - t) * ‖u‖ + t * ‖u + h‖ := by
                rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [ht.2]), Real.norm_of_nonneg ht.1.le]
            _ ≤ (1 - t) * 1 + t * 1 := by
                have hu1 : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.mp hu
                nlinarith [ht.1, ht.2]
            _ = 1 := by ring
        have h0_deriv : HasDerivWithinAt (fun t : ℝ => g (euc2ProdToEuc4 (u + t • h, 0))) 0 (Ioi 0) 0 :=
          (hasDerivWithinAt_const 0 (Ioi 0) (0 : Euc2)).congr_of_eventuallyEq hev (by simp [hg_zero u hu])
        exact hderiv.hasDerivWithinAt.unique (uniqueDiffWithinAt_Ioi 0) h0_deriv
      intro h
      -- Express any `h : Euc2` as `(1/2)⁻¹ • ((h_1) - (h_0))` where `u + h_0, u + h_1 ∈ OpenD2`:
      let c : ℝ := 1 / (2 * (‖h‖ + 1))
      have hc_pos : 0 < c := by positivity
      let h₀ : Euc2 := -u
      let h₁ : Euc2 := -u + c • h
      have hh0 : ‖u + h₀‖ < 1 := by simp [h₀]
      have hh1 : ‖u + h₁‖ < 1 := by
        have hEq : u + h₁ = c • h := by simp [h₁]
        rw [hEq, norm_smul, Real.norm_of_nonneg hc_pos.le]
        dsimp only [c]
        rw [one_div_mul_eq_div, div_lt_one (by positivity)]
        linarith [norm_nonneg h]
      have hsub : euc2ProdToEuc4 (c • h, 0) = euc2ProdToEuc4 (h₁, 0) - euc2ProdToEuc4 (h₀, 0) := by
        change euc2ProdToEuc4CLM (c • h, 0) = euc2ProdToEuc4CLM (h₁, 0) - euc2ProdToEuc4CLM (h₀, 0)
        rw [← map_sub]; congr 1; ext <;> simp [h₀, h₁]
      have h0 : Dg (euc2ProdToEuc4 (c • h, 0)) = 0 := by
        rw [hsub, map_sub, hcone h₁ hh1, hcone h₀ hh0, sub_self]
      have hsm : euc2ProdToEuc4 (c • h, 0) = c • euc2ProdToEuc4 (h, 0) := by
        change euc2ProdToEuc4CLM (c • h, 0) = c • euc2ProdToEuc4CLM (h, 0); rw [← map_smul]; simp
      rw [hsm, map_smul] at h0
      exact (smul_eq_zero.mp h0).resolve_left hc_pos.ne'
    -- Therefore `Lv := fun v => Dg (euc2ProdToEuc4 (0, v))` is surjective (hence bijective on `Euc2`)!
    let Lv : Euc2 →L[ℝ] Euc2 := Dg.comp (euc2ProdToEuc4CLM.comp ((0 : Euc2 →L[ℝ] Euc2).prod (ContinuousLinearMap.id ℝ Euc2)))
    have hLv_surj : Surjective Lv := fun w => by
      obtain ⟨z, hz⟩ := (euc4SndCLM_surjective.comp hInv_bij.2) w
      refine ⟨(euc4ToEuc2Prod z).2, ?_⟩
      have hsplit : z = euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, 0) + euc2ProdToEuc4 (0, (euc4ToEuc2Prod z).2) := by
        rw [← euc2ProdToEuc4_euc4ToEuc2Prod z]
        change euc2ProdToEuc4CLM _ = euc2ProdToEuc4CLM _ + euc2ProdToEuc4CLM _
        rw [← map_add]; simp
      have hDg_z : Dg z = w := hz
      rw [hsplit, map_add, hDg_horiz, zero_add] at hDg_z
      exact hDg_z
    have hLv_bij : Bijective Lv :=
      ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mpr hLv_surj, hLv_surj⟩
    let Lv_equiv : Euc2 ≃L[ℝ] Euc2 := ContinuousLinearEquiv.ofBijective Lv hLv_bij
    have hLv_lb : ∃ c_lb > 0, ∀ v : Euc2, c_lb * ‖v‖ ≤ ‖Lv v‖ := by
      refine ⟨(‖(Lv_equiv.symm : Euc2 →L[ℝ] Euc2)‖ + 1)⁻¹, by positivity, fun v => ?_⟩
      have h1 : ‖v‖ ≤ ‖(Lv_equiv.symm : Euc2 →L[ℝ] Euc2)‖ * ‖Lv v‖ := by
        simpa using (Lv_equiv.symm : Euc2 →L[ℝ] Euc2).le_opNorm (Lv v)
      have h2 : ‖v‖ ≤ (‖(Lv_equiv.symm : Euc2 →L[ℝ] Euc2)‖ + 1) * ‖Lv v‖ := by
        nlinarith [norm_nonneg (Lv v)]
      rwa [inv_mul_le_iff₀ (by positivity)]
    obtain ⟨c_lb, hclb_pos, hclb⟩ := hLv_lb
    -- Use `HasStrictFDerivAt` at `z₀` and openness of `(inv ∘ F_patch) ⁻¹' W` to pick `δ > 0`:
    have hS_cont : Continuous (fun p : Euc2 × Euc2 => S.F_patch.extMap (euc2ProdToEuc4 p)) :=
      S.F_patch.contMDiff_extMap.continuous.comp euc2ProdToEuc4CLM.continuous
    have hW_pre : ∀ᶠ z in 𝓝 z₀, S.F_patch.extMap z ∈ F_pl '' W ∧ inv (S.F_patch.extMap z) ∈ W := by
      have hw0 : inv (S.F_patch.extMap z₀) ∈ W := by
        have hEq : S.F_patch.extMap z₀ = F_pl (euc2ProdToEuc4 (complexToEuc2CLE_A8 (S.z_patch uC), 0)) := by
          rw [S.F_patch.extMap_eq (uC, ⟨0, mem_closedBall_self zero_le_one⟩)]
          change S.F_patch.core uC = _; rw [(S.z_props uC).2, sub1BC04C1A_planeChart_core_eq]
        rw [hEq, hleft _ (hBox _ ⟨uC, trivial, rfl⟩ 0 (by simpa using hr_pos))]
        exact hBox _ ⟨uC, trivial, rfl⟩ 0 (by simpa using hr_pos)
      filter_upwards [S.F_patch.contMDiff_extMap.continuous.continuousAt.eventually (hFW_o.mem_nhds (hFcore_mem u hu)),
        hInv_cd.continuousAt.eventually (hW_o.mem_nhds hw0)] with z hz1 hz2
      exact ⟨hz1, hz2⟩
    have hrem : ∀ᶠ p : Euc4 × Euc4 in 𝓝 (z₀, z₀),
        ‖g p.1 - g p.2 - Dg (p.1 - p.2)‖ ≤ (c_lb / 2) * ‖p.1 - p.2‖ :=
      hDg_strict.isLittleO.bound (half_pos hclb_pos)
    obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.eventually_nhds_iff.mp hW_pre
    obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ := Metric.eventually_nhds_iff.mp hrem
    let δ : ℝ := min (r₁ / 2) (r₂ / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hr₁_pos) (half_pos hr₂_pos)
    refine ⟨δ, hδ_pos, fun u' hu' hu'_lt v hv_pos hv_lt hmemS => ?_⟩
    let z₁ : Euc4 := euc2ProdToEuc4 (u', v)
    let z₂ : Euc4 := euc2ProdToEuc4 (u', 0)
    have hdist1 : dist z₁ z₀ < r₁ := by
      rw [dist_eq_norm]
      have hsq : ‖z₁ - z₀‖ ^ 2 = ‖u' - u‖ ^ 2 + ‖v‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
        simp [z₁, z₀, euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
      have hle : δ ≤ r₁ / 2 := min_le_left _ _
      have hlt2 : ‖z₁ - z₀‖ ^ 2 < r₁ ^ 2 := by nlinarith [norm_nonneg (u' - u), norm_nonneg v]
      nlinarith [norm_nonneg (z₁ - z₀)]
    have hdist12 : dist (z₁, z₂) (z₀, z₀) < r₂ := by
      rw [Prod.dist_eq, max_lt_iff]
      have hle : δ ≤ r₂ / 2 := min_le_right _ _
      constructor
      · rw [dist_eq_norm]
        have hsq : ‖z₁ - z₀‖ ^ 2 = ‖u' - u‖ ^ 2 + ‖v‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
            Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
          simp [z₁, z₀, euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
        have hlt2 : ‖z₁ - z₀‖ ^ 2 < r₂ ^ 2 := by nlinarith [norm_nonneg (u' - u), norm_nonneg v]
        nlinarith [norm_nonneg (z₁ - z₀)]
      · rw [dist_eq_norm]
        have hsq : ‖z₂ - z₀‖ ^ 2 = ‖u' - u‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
          simp [z₂, z₀, euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
        nlinarith [norm_nonneg (z₂ - z₀), norm_nonneg (u' - u)]
    have hW1 := hr₁_sub hdist1
    have hgz1 : g z₁ = 0 := (hW_surf (inv (S.F_patch.extMap z₁)) hW1.2 (by rwa [hright _ hW1.1])).1
    have hgz2 : g z₂ = 0 := hg_zero u' hu'
    have hdiff_z : z₁ - z₂ = euc2ProdToEuc4 (0, v) := by
      change euc2ProdToEuc4CLM (u', v) - euc2ProdToEuc4CLM (u', 0) = euc2ProdToEuc4CLM (0, v)
      rw [← map_sub]; simp
    have hnorm_diff : ‖z₁ - z₂‖ = ‖v‖ := by
      rw [hdiff_z]
      have hsq : ‖euc2ProdToEuc4 (0, v)‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
        simp [euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]
      nlinarith [norm_nonneg (euc2ProdToEuc4 (0, v)), norm_nonneg v]
    have hbd := hr₂_sub hdist12
    rw [hgz1, hgz2, sub_self, zero_sub, norm_neg, hdiff_z, hnorm_diff] at hbd
    have hlb := hclb v
    change c_lb * ‖v‖ ≤ ‖Dg (euc2ProdToEuc4 (0, v))‖ at hlb
    nlinarith
  choose δ hδ_pos hδ_spec using fun u : ClosedD2 => hloc u.1 u.2
  obtain ⟨s_fin, hs_cov⟩ := (isCompact_closedBall (0 : Euc2) 1).elim_nhds_subcover
    (fun u : ClosedD2 => Metric.ball u.1 (δ u)) (fun u _ => Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (hδ_pos u)))
  have hs_ne : s_fin.Nonempty := by
    by_contra hne; rw [Finset.not_nonempty_iff_eq_empty] at hne
    have h0 := hs_cov (mem_closedBall_self zero_le_one); simp [hne] at h0
  let ρ_F : ℝ := min 1 ((s_fin.image (fun u => δ u)).min' (hs_ne.image _) / 2)
  have hρF_pos : 0 < ρ_F := lt_min zero_lt_one (half_pos (by
    rw [Finset.lt_min'_iff]; intro r hr
    rcases Finset.mem_image.mp hr with ⟨u, _, rfl⟩; exact hδ_pos u))
  have hρF_le1 : ρ_F ≤ 1 := min_le_left _ _
  have hρF_lt : ∀ u ∈ s_fin, ρ_F < δ u := fun u hu => by
    have hle : (s_fin.image (fun w => δ w)).min' (hs_ne.image _) ≤ δ u :=
      Finset.min'_le _ _ (Finset.mem_image.mpr ⟨u, hu, rfl⟩)
    have hle2 : ρ_F ≤ (s_fin.image (fun w => δ w)).min' (hs_ne.image _) / 2 := min_le_right _ _
    linarith [hδ_pos u]
  let scaleH : StandardHandle → StandardHandle := fun p =>
    (p.1, ⟨ρ_F • p.2.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg hρF_pos.le]
      exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp p.2.2) hρF_pos.le).trans (by linarith))⟩)
  have hscaleH_cont : Continuous scaleH :=
    continuous_fst.prodMk (((continuous_subtype_val.comp continuous_snd).const_smul ρ_F).subtype_mk _)
  have hscaleH_inj : Injective scaleH := fun p₁ p₂ hEq =>
    Prod.ext (Prod.mk.inj hEq).1 (Subtype.ext (smul_right_injective Euc2 hρF_pos.ne' (congrArg Subtype.val (Prod.mk.inj hEq).2)))
  let scaleN : Euc4 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp (euc4FstCLM.prod (ρ_F • euc4SndCLM))
  have hscaleN_H (p : StandardHandle) : scaleN (handleToEuc4 p) = handleToEuc4 (scaleH p) := by
    simp [scaleN, scaleH, handleToEuc4, euc4FstCLM, euc4SndCLM, euc2ProdToEuc4CLM, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hscaleN_bij : Function.Bijective scaleN := by
    let invN : Euc4 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp (euc4FstCLM.prod (ρ_F⁻¹ • euc4SndCLM))
    refine ⟨LeftInverse.injective (g := invN) fun z => ?_, RightInverse.surjective (g := invN) fun z => ?_⟩
    · rw [← euc2ProdToEuc4_euc4ToEuc2Prod (invN (scaleN z)), ← euc2ProdToEuc4_euc4ToEuc2Prod z]
      congr 1; ext i <;> simp [scaleN, invN, euc4FstCLM, euc4SndCLM, euc2ProdToEuc4CLM, euc4ToEuc2Prod_euc2ProdToEuc4, hρF_pos.ne']
    · rw [← euc2ProdToEuc4_euc4ToEuc2Prod (scaleN (invN z)), ← euc2ProdToEuc4_euc4ToEuc2Prod z]
      congr 1; ext i <;> simp [scaleN, invN, euc4FstCLM, euc4SndCLM, euc2ProdToEuc4CLM, euc4ToEuc2Prod_euc2ProdToEuc4, hρF_pos.ne']
  let b_F' : FramedDiskBoundary M OG.obstacleWExt :=
    { map := fun p => S.F_patch.framing (scaleH p.1)
      isEmbedding := by
        let sMap : attachingRegion → attachingRegion := fun p => ⟨scaleH p.1, p.2⟩
        have hs_emb : Topology.IsEmbedding sMap :=
          (((hscaleH_cont.comp continuous_subtype_val).subtype_mk _).isClosedEmbedding
            fun p₁ p₂ h => Subtype.ext (hscaleH_inj (congrArg Subtype.val h))).isEmbedding
        have hEqf : (fun p : attachingRegion => S.F_patch.framing (scaleH p.1)) = S.b_F.map ∘ sMap := by
          funext p; exact S.F_patch.agrees_boundary (sMap p)
        rw [hEqf]; exact S.b_F.isEmbedding.comp hs_emb
      disjoint_obstacle := disjoint_left.mpr fun _ hmem hK => by
        rcases hmem with ⟨p, rfl⟩; exact disjoint_left.mp S.F_patch.disjoint_K (mem_range_self _) hK }
  let F' : CInfFramedDisc b_F' :=
    { framing := ⟨fun p => S.F_patch.framing (scaleH p), S.F_patch.framing.continuous.comp hscaleH_cont⟩
      agrees_boundary := fun _ => rfl
      disjoint_K := disjoint_left.mpr fun _ hmem hK => by
        rcases hmem with ⟨p, rfl⟩; exact disjoint_left.mp S.F_patch.disjoint_K (mem_range_self _) hK
      locally_injective := fun p => ⟨univ, univ_mem, fun x _ y _ hEq => hscaleH_inj (S.F_inj hEq)⟩
      extMap := S.F_patch.extMap ∘ scaleN
      contMDiff_extMap := S.F_patch.contMDiff_extMap.comp scaleN.contDiff.contMDiff
      extMap_eq := fun p => by change S.F_patch.extMap (scaleN (handleToEuc4 p)) = _; rw [hscaleN_H p, S.F_patch.extMap_eq] }
  refine ⟨ρ_F, b_F', F', hρF_pos, hρF_le1, fun p₁ p₂ h => hscaleH_inj (S.F_inj h), fun p => ?_, ?_, ?_, ?_, ?_⟩
  · have hq := hscaleN_H p
    have hd1 : DifferentiableAt ℝ (chartAt Euc4 (S.F_patch.extMap (handleToEuc4 (scaleH p))) ∘ S.F_patch.extMap)
        (handleToEuc4 (scaleH p)) :=
      (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := S.F_patch.extMap (handleToEuc4 (scaleH p)))).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
          S.F_patch.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
    have hd1' : HasFDerivAt (chartAt Euc4 (S.F_patch.extMap (handleToEuc4 (scaleH p))) ∘ S.F_patch.extMap)
        (fderiv ℝ (chartAt Euc4 (S.F_patch.extMap (handleToEuc4 (scaleH p))) ∘ S.F_patch.extMap) (handleToEuc4 (scaleH p)))
        (scaleN (handleToEuc4 p)) := hq.symm ▸ hd1.hasFDerivAt
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (S.F_patch.extMap (scaleN (handleToEuc4 p))) ∘
      S.F_patch.extMap) ∘ scaleN) (handleToEuc4 p))
    rw [hq, (hd1'.comp (handleToEuc4 p) scaleN.hasFDerivAt).fderiv]
    exact (S.F_bij (scaleH p)).comp hscaleN_bij
  · rintro _ ⟨p, rfl⟩; exact mem_range_self (scaleH p)
  · intro u; change S.F_patch.framing (scaleH (u, ⟨0, mem_closedBall_self zero_le_one⟩)) = S.F_patch.core u
    have h0 : scaleH (u, ⟨0, mem_closedBall_self zero_le_one⟩) = (u, ⟨0, mem_closedBall_self zero_le_one⟩) := by
      ext <;> simp [scaleH]
    rw [h0]; rfl
  · funext u; change S.F_patch.extMap (scaleN (euc2ProdToEuc4 (u, 0))) = _
    simp [scaleN, discCoreMap4D, euc4FstCLM, euc4SndCLM, euc2ProdToEuc4CLM, euc4ToEuc2Prod_euc2ProdToEuc4]
  · rw [disjoint_left]; rintro _ ⟨⟨p, rfl⟩, hncore⟩ hS
    have hv_ne0 : p.2.1 ≠ 0 := by
      intro h0; apply hncore
      refine ⟨p.1, ?_⟩
      change S.F_patch.framing (scaleH (p.1, ⟨0, mem_closedBall_self zero_le_one⟩)) = S.F_patch.framing (scaleH p)
      congr 1; exact Prod.ext rfl (Subtype.ext (by simp [scaleH, h0]))
    have hmem_cov := hs_cov p.1.2
    obtain ⟨u, hu_s, hu_ball⟩ := mem_iUnion₂.mp hmem_cov
    have hu_lt : ‖p.1.1 - u.1‖ < δ u := by simpa [Metric.mem_ball, dist_eq_norm] using hu_ball
    have hv_pos : 0 < ‖ρ_F • p.2.1‖ := by
      rw [norm_smul, Real.norm_of_nonneg hρF_pos.le]; exact mul_pos hρF_pos (norm_pos_iff.mpr hv_ne0)
    have hv_lt : ‖ρ_F • p.2.1‖ < δ u := by
      rw [norm_smul, Real.norm_of_nonneg hρF_pos.le]
      calc ρ_F * ‖p.2.1‖ ≤ ρ_F * 1 := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp p.2.2) hρF_pos.le
        _ < δ u := by linarith [hρF_lt u hu_s]
    have hpt : F'.framing p = S.F_patch.extMap (euc2ProdToEuc4 (p.1.1, ρ_F • p.2.1)) :=
      (S.F_patch.extMap_eq (scaleH p)).symm
    exact hδ_spec u p.1.1 p.1.2 hu_lt (ρ_F • p.2.1) hv_pos hv_lt (hpt ▸ hS)

/-- **Adapter (`P1BStep3Stage2DualSphere.toSingleImmersedDual`)**:
Unconditionally converts any `P1BStep3Stage2DualSphere T6 dec i₁` (from `02_Prop181Interface4D`)
into `04A`'s `P1BStep3SingleImmersedDualSphere` inside `U_dual \ K_avoid`! -/
theorem P1BStep3Stage2DualSphere.toSingleImmersedDual
    {k : OG.κ} {T6 : P1BDirectRerootedSixLevel D H5.U k}
    {dec : SixLevelTowerDecomp T6.tower} {i₁ : dec.r₁.Outlet}
    (S : P1BStep3Stage2DualSphere T6 dec i₁)
    {U_dual K_avoid : Set M}
    (hS_U : S.closedCarrier ⊆ U_dual) (hS_K : Disjoint S.closedCarrier K_avoid) :
    Nonempty (P1BStep3SingleImmersedDualSphere P.orient OG.obstacleWExt
      (dec.r₂ i₁).surface T6.Φ U_dual K_avoid) := by
  obtain ⟨s_F, hsF_pm, hTransfer⟩ := p1bStep3_stage2Dual_zPatch_signTransfer S
  obtain ⟨_, b_F', F', _, _, hF'_inj, hF'_bij, hF'_rng, hF'_core, hF'_cm, hF'_off⟩ :=
    p1bStep3_stage2Dual_thinPatch S
  have hS_sub : S.closedCarrier ⊆ U_dual \ K_avoid := fun x hx => ⟨hS_U hx, disjoint_left.mp hS_K hx⟩
  have hF_cl : range S.F_patch.framing ⊆ S.closedCarrier := subset_union_right
  have hsp_cl : range S.Δ0.disc.framing ∪ range S.M0.disc.framing ∪ S.V_seam ⊆ S.closedCarrier :=
    union_subset (union_subset (subset_union_left.trans (subset_union_left.trans subset_union_left))
      (subset_union_right.trans (subset_union_left.trans subset_union_left)))
      (subset_closure.trans (subset_union_right.trans subset_union_left))
  have hr2_base : T6.Φ '' (dec.r₂ i₁).surface.image ⊆ T6.baseCarrier := by
    have h1 : (dec.r₂ i₁).surface.image ⊆ T6.tower.support := fun x hx => by
      rw [dec.eq₁]; exact Tower.child_subset dec.h₁ i₁
        ((p1bStep3_h1_support_eq_r2_union_h2 dec i₁).symm.subset (Or.inl hx))
    exact (image_mono (h1.trans subset_union_left)).trans subset_union_left
  refine ⟨{
    b_F := b_F', F_patch := F', z_patch := S.z_patch
    b_m := S.b_m, Δ0 := S.Δ0, M0 := S.M0, V_seam := S.V_seam, x_end := S.x_end
    F_inj := hF'_inj, F_bij := hF'_bij
    F_range_sub := hF'_rng.trans (hF_cl.trans hS_sub)
    F_off_core_disj_S := hF'_off
    z_cont := S.z_cont, z_inj := S.z_inj, z_open_img := S.z_open_img
    z_props := fun x => ⟨(S.z_props x).1, (hF'_core x).trans (S.z_props x).2⟩
    F_transv_of_plane := fun α y x hx hEq hpl => by
      rw [hF'_cm] at hEq ⊢
      rw [hTransfer α y x hx hEq,
        p1bStep2_surfaceOrientedSign4D_plane P.orient (dec.r₂ i₁).surface T6.Φ α y
          (sub1BC04C1A_rem34_sub_chart _ (S.z_props ⟨x, ball_subset_closedBall hx⟩).1.2)]
      exact mul_ne_zero (by rcases hsF_pm with rfl | rfl <;> norm_num) hpl
    sp_sub := hsp_cl.trans hS_sub
    V_seam_props := ⟨S.V_seam_open, S.V_seam_bdy, S.V_seam_cl_obs.mono_left subset_closure⟩
    M0_inj := S.M0_inj, Δ_open_disj_M := S.Δ_open_disj_M
    Δ_sign := S.Δ_sign, Δ_fin := S.Δ_fin, Δ_nt := S.Δ_nt, Δ_bal := S.Δ_bal
    Δ_V_disj_S := (S.Δ_clV_disj_base.mono (union_subset_union Subset.rfl subset_closure) hr2_base)
    M_col_disj_S := S.M_col_disj_base.mono_right hr2_base
    M_core_S_only := fun w hw => by
      have h1 := S.M_base_loc (w, ⟨0, mem_closedBall_self zero_le_one⟩) (hr2_base hw)
      rcases h1 with ⟨u, _, huEq⟩
      exact (S.M_hit_uniq w u huEq.symm).1
    x_end_open := S.x_end_open.1
    M_hit_eq := hF'_cm.symm ▸ S.M_hit_eq
    M_hit_transv := hF'_cm.symm ▸ S.M_hit_transv
    M_hit_uniq := fun w u hEq => S.M_hit_uniq w u (hEq.trans (hF'_core u)) }⟩

end Stage2DualAdapter

/-! ## Section 2 — Constant Normal-Offset Caps & Rank-1 Transversality Exclusion -/

section OffsetCapsAndRank1

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Constant normal offset + scale `(u, v) ↦ (u, w + s • v)` on `attachingRegion` (`‖w‖ + s ≤ 1`). -/
def p1bStep3_offsetBdy {K_obs : Set M} (b : FramedDiskBoundary M K_obs)
    (w : Euc2) {s : ℝ} (hs_pos : 0 < s) (hws : ‖w‖ + s ≤ 1) :
    FramedDiskBoundary M K_obs where
  map := fun p => b.map ⟨(p.1.1, ⟨w + s • p.1.2.1, mem_closedBall_zero_iff.mpr (by
    calc ‖w + s • p.1.2.1‖ ≤ ‖w‖ + ‖s • p.1.2.1‖ := norm_add_le _ _
      _ = ‖w‖ + s * ‖p.1.2.1‖ := by rw [norm_smul, Real.norm_of_nonneg hs_pos.le]
      _ ≤ ‖w‖ + s * 1 := add_le_add_left (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp p.1.2.2) hs_pos.le) _
      _ ≤ 1 := by linarith)⟩), p.2⟩
  isEmbedding := by
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
    have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
      (((isCompact_sphere (0 : Euc2) 1).isClosed.preimage (continuous_subtype_val.comp continuous_fst) :
        IsClosed attachingRegion).isCompact)
    let sh : attachingRegion → attachingRegion := fun p =>
      ⟨(p.1.1, ⟨w + s • p.1.2.1, mem_closedBall_zero_iff.mpr (by
        calc ‖w + s • p.1.2.1‖ ≤ ‖w‖ + ‖s • p.1.2.1‖ := norm_add_le _ _
          _ = ‖w‖ + s * ‖p.1.2.1‖ := by rw [norm_smul, Real.norm_of_nonneg hs_pos.le]
          _ ≤ ‖w‖ + s * 1 := add_le_add_left (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp p.1.2.2) hs_pos.le) _
          _ ≤ 1 := by linarith)⟩), p.2⟩
    have hcont : Continuous sh :=
      ((continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_const.add ((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).const_smul s)).subtype_mk _)).subtype_mk _
    have hinj : Injective sh := fun p₁ p₂ hEq => by
      have hp := congrArg Subtype.val hEq
      have h1 := (Prod.mk.inj hp).1
      have h2 := add_left_cancel (congrArg Subtype.val (Prod.mk.inj hp).2)
      exact Subtype.ext (Prod.ext h1 (Subtype.ext (smul_right_injective Euc2 hs_pos.ne' h2)))
    exact b.isEmbedding.comp (hcont.isClosedEmbedding hinj).isEmbedding
  disjoint_obstacle := disjoint_left.mpr fun _ hmem hK => by
    rcases hmem with ⟨p, rfl⟩; exact disjoint_left.mp b.disjoint_obstacle (mem_range_self _) hK

/-- Constant normal offset + scale `(u, v) ↦ C.extMap (u, w + s • v)` of a `SmoothCap4D b`. -/
def p1bStep3_offsetCap {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (C : SmoothCap4D b) (w : Euc2) {s : ℝ} (hs_pos : 0 < s) (hws : ‖w‖ + s ≤ 1) :
    SmoothCap4D (p1bStep3_offsetBdy b w hs_pos hws) := by
  let offH : StandardHandle → StandardHandle := fun p =>
    (p.1, ⟨w + s • p.2.1, mem_closedBall_zero_iff.mpr (by
      calc ‖w + s • p.2.1‖ ≤ ‖w‖ + ‖s • p.2.1‖ := norm_add_le _ _
        _ = ‖w‖ + s * ‖p.2.1‖ := by rw [norm_smul, Real.norm_of_nonneg hs_pos.le]
        _ ≤ ‖w‖ + s * 1 := add_le_add_left (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp p.2.2) hs_pos.le) _
        _ ≤ 1 := by linarith)⟩)
  have hoffH_cont : Continuous offH :=
    continuous_fst.prodMk ((continuous_const.add ((continuous_subtype_val.comp continuous_snd).const_smul s)).subtype_mk _)
  have hoffH_inj : Injective offH := fun p₁ p₂ hEq =>
    Prod.ext (Prod.mk.inj hEq).1 (Subtype.ext (smul_right_injective Euc2 hs_pos.ne'
      (add_left_cancel (congrArg Subtype.val (Prod.mk.inj hEq).2))))
  let offL : Euc4 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp (euc4FstCLM.prod (s • euc4SndCLM))
  let offE : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (0, w) + offL z
  have hoffE_apply (z : Euc4) : offE z = euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, w + s • (euc4ToEuc2Prod z).2) := by
    change euc2ProdToEuc4CLM (0, w) + euc2ProdToEuc4CLM ((euc4ToEuc2Prod z).1, s • (euc4ToEuc2Prod z).2) = _
    rw [← map_add]; simp
  have hoffE_H (p : StandardHandle) : offE (handleToEuc4 p) = handleToEuc4 (offH p) := by
    rw [hoffE_apply]; simp [offH, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hoffL_bij : Function.Bijective offL := by
    let invL : Euc4 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp (euc4FstCLM.prod (s⁻¹ • euc4SndCLM))
    refine ⟨LeftInverse.injective (g := invL) fun z => ?_, RightInverse.surjective (g := invL) fun z => ?_⟩
    · rw [← euc2ProdToEuc4_euc4ToEuc2Prod (invL (offL z)), ← euc2ProdToEuc4_euc4ToEuc2Prod z]
      congr 1; ext i <;> simp [offL, invL, euc4FstCLM, euc4SndCLM, euc2ProdToEuc4CLM, euc4ToEuc2Prod_euc2ProdToEuc4, hs_pos.ne']
    · rw [← euc2ProdToEuc4_euc4ToEuc2Prod (offL (invL z)), ← euc2ProdToEuc4_euc4ToEuc2Prod z]
      congr 1; ext i <;> simp [offL, invL, euc4FstCLM, euc4SndCLM, euc2ProdToEuc4CLM, euc4ToEuc2Prod_euc2ProdToEuc4, hs_pos.ne']
  let D' : CInfFramedDisc (p1bStep3_offsetBdy b w hs_pos hws) :=
    { framing := ⟨fun p => C.disc.framing (offH p), C.disc.framing.continuous.comp hoffH_cont⟩
      agrees_boundary := fun p => C.disc.agrees_boundary ⟨offH p.1, p.2⟩
      disjoint_K := disjoint_left.mpr fun _ hmem hK => by
        rcases hmem with ⟨p, rfl⟩; exact disjoint_left.mp C.disc.disjoint_K (mem_range_self (offH p)) hK
      locally_injective := fun p => by
        obtain ⟨U, hU, hinj⟩ := C.disc.locally_injective (offH p)
        exact ⟨offH ⁻¹' U, hoffH_cont.continuousAt.preimage_mem_nhds hU, fun x hx y hy h => hoffH_inj (hinj hx hy h)⟩
      extMap := C.disc.extMap ∘ offE
      contMDiff_extMap := C.disc.contMDiff_extMap.comp (contDiff_const.add offL.contDiff).contMDiff
      extMap_eq := fun p => by
        change C.disc.extMap (offE (handleToEuc4 p)) = C.disc.framing (offH p)
        rw [hoffE_H p, C.disc.extMap_eq] }
  refine { disc := D', bij_fderiv := fun p => ?_, open_disj_bdy := ?_ }
  · have hq := hoffE_H p
    have hd1 : DifferentiableAt ℝ (chartAt Euc4 (C.disc.extMap (handleToEuc4 (offH p))) ∘ C.disc.extMap)
        (handleToEuc4 (offH p)) :=
      (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := C.disc.extMap (handleToEuc4 (offH p)))).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
          C.disc.contMDiff_extMap.contMDiffAt)).differentiableAt (by simp)
    have hd1' : HasFDerivAt (chartAt Euc4 (C.disc.extMap (handleToEuc4 (offH p))) ∘ C.disc.extMap)
        (fderiv ℝ (chartAt Euc4 (C.disc.extMap (handleToEuc4 (offH p))) ∘ C.disc.extMap) (handleToEuc4 (offH p)))
        (offE (handleToEuc4 p)) := hq.symm ▸ hd1.hasFDerivAt
    have hd2 : HasFDerivAt offE offL (handleToEuc4 p) := by
      simpa using (hasFDerivAt_const (euc2ProdToEuc4 (0, w)) (handleToEuc4 p)).add offL.hasFDerivAt
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (C.disc.extMap (offE (handleToEuc4 p))) ∘
      C.disc.extMap) ∘ offE) (handleToEuc4 p))
    rw [hq, (hd1'.comp (handleToEuc4 p) hd2).fderiv]
    exact (C.bij_fderiv (offH p)).comp hoffL_bij
  · refine C.open_disj_bdy.mono ?_ ?_
    · rintro _ ⟨p, hp, rfl⟩; exact ⟨offH p, hp, rfl⟩
    · rintro _ ⟨p, rfl⟩; exact mem_range_self _

lemma p1bStep3_offsetCap_coreMap {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (C : SmoothCap4D b) (w : Euc2) {s : ℝ} (hs_pos : 0 < s) (hws : ‖w‖ + s ≤ 1) :
    discCoreMap4D (p1bStep3_offsetCap C w hs_pos hws).disc = discOffsetCore4D C.disc w := by
  funext u
  change C.disc.extMap (euc2ProdToEuc4 (0, w) + euc2ProdToEuc4CLM ((euc4ToEuc2Prod (euc2ProdToEuc4 (u, 0))).1,
    s • (euc4ToEuc2Prod (euc2ProdToEuc4 (u, 0))).2)) = C.disc.extMap (euc2ProdToEuc4 (u, w))
  congr 1
  rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_zero]
  change euc2ProdToEuc4CLM (0, w) + euc2ProdToEuc4CLM (u, 0) = euc2ProdToEuc4CLM (u, w)
  rw [← map_add]; simp

lemma p1bStep3_offsetCap_range_sub {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (C : SmoothCap4D b) (w : Euc2) {s : ℝ} (hs_pos : 0 < s) (hws : ‖w‖ + s ≤ 1) :
    range (p1bStep3_offsetCap C w hs_pos hws).disc.framing ⊆ range C.disc.framing := by
  rintro _ ⟨p, rfl⟩; exact mem_range_self _

lemma p1bStep3_offsetCap_open_sub {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (C : SmoothCap4D b) (w : Euc2) {s : ℝ} (hs_pos : 0 < s) (hws : ‖w‖ + s ≤ 1) :
    (p1bStep3_offsetCap C w hs_pos hws).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
      C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} := by
  rintro _ ⟨p, hp, rfl⟩; exact ⟨_, hp, rfl⟩

lemma p1bStep3_offsetCap_inj {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (C : SmoothCap4D b) (hInj : Injective C.disc.framing)
    (w : Euc2) {s : ℝ} (hs_pos : 0 < s) (hws : ‖w‖ + s ≤ 1) :
    Injective (p1bStep3_offsetCap C w hs_pos hws).disc.framing := by
  intro p₁ p₂ hEq
  have h1 := hInj hEq
  have hu := (Prod.mk.inj h1).1
  have hv := smul_right_injective Euc2 hs_pos.ne' (add_left_cancel (congrArg Subtype.val (Prod.mk.inj h1).2))
  exact Prod.ext hu (Subtype.ext hv)

/-- **Rank-1 Non-Intersection Lemma (`p1bStep3_rank1_not_transverse_4d`)**:
In a 4-manifold, if `g : Euc2 → M` depends only on its first coordinate (`∀ t, g t = γ (t 0)`),
then `IsManifoldTransverseAt 4 f g u y` forces `f u ≠ g y`! -/
lemma p1bStep3_rank1_not_transverse_4d {f g : Euc2 → M} {u y : Euc2}
    (h1d : ∀ t : Euc2, g t = g (WithLp.toLp 2 ![t 0, 0]))
    (htr : IsManifoldTransverseAt 4 f g u y) :
    f u ≠ g y := by
  intro hEq
  have htop := htr hEq
  let c := chartAt Euc4 (f u)
  let L₁ : Euc2 →ₗ[ℝ] Euc4 := (fderiv ℝ (c ∘ f) u).toLinearMap
  let L₂ : Euc2 →ₗ[ℝ] Euc4 := (fderiv ℝ (c ∘ g) y).toLinearMap
  have hzero : L₂ (euc2BasisFun 1) = 0 := by
    let π : Euc2 →L[ℝ] Euc2 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight (euc2BasisFun 0)
    have hcomp : (c ∘ g) = (c ∘ g) ∘ π := by
      funext t; change c (g t) = c (g (π t))
      rw [h1d t]; congr 2; ext i; fin_cases i <;> simp [π, euc2BasisFun]
    have hπ_e1 : π (euc2BasisFun 1) = 0 := by ext i; fin_cases i <;> simp [π, euc2BasisFun]
    by_cases hd : DifferentiableAt ℝ (c ∘ g) (π y)
    · have hfd : fderiv ℝ (c ∘ g) y = (fderiv ℝ (c ∘ g) (π y)).comp π := by
        conv_lhs => rw [hcomp]
        exact (hd.hasFDerivAt.comp y π.hasFDerivAt).fderiv
      change fderiv ℝ (c ∘ g) y (euc2BasisFun 1) = 0
      rw [hfd, ContinuousLinearMap.comp_apply, hπ_e1, map_zero]
    · by_cases hd' : DifferentiableAt ℝ (c ∘ g) y
      · have hconst : ∀ t : ℝ, (c ∘ g) (y + t • euc2BasisFun 1) = (c ∘ g) y := fun t => by
          change c (g (y + t • euc2BasisFun 1)) = c (g y)
          rw [h1d (y + t • euc2BasisFun 1), h1d y]; congr 2; ext i; fin_cases i <;> simp [euc2BasisFun]
        have hderiv1 : HasDerivAt (fun t : ℝ => (c ∘ g) (y + t • euc2BasisFun 1)) (L₂ (euc2BasisFun 1)) 0 := by
          have hlin : HasDerivAt (fun t : ℝ => y + t • euc2BasisFun 1) (euc2BasisFun 1) 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (euc2BasisFun 1)).const_add y
          simpa using hd'.hasFDerivAt.comp_hasDerivAt 0 hlin
        have hderiv0 : HasDerivAt (fun t : ℝ => (c ∘ g) (y + t • euc2BasisFun 1)) 0 0 := by
          simpa [hconst] using hasDerivAt_const (0 : ℝ) ((c ∘ g) y)
        exact hderiv1.unique hderiv0
      · change fderiv ℝ (c ∘ g) y (euc2BasisFun 1) = 0
        rw [fderiv_zero_of_not_differentiableAt hd', ContinuousLinearMap.zero_apply]
  have hr1 : Module.finrank ℝ (LinearMap.range L₁) ≤ 2 := by
    have := Submodule.finrank_map_le L₁ (⊤ : Submodule ℝ Euc2)
    rw [Submodule.map_top, finrank_top, finrank_euclideanSpace_fin] at this; exact this
  have hr2 : Module.finrank ℝ (LinearMap.range L₂) ≤ 1 := by
    have hsub : LinearMap.range L₂ ≤ Submodule.span ℝ {L₂ (euc2BasisFun 0)} := by
      rintro _ ⟨v, rfl⟩
      have hv : v = v 0 • euc2BasisFun 0 + v 1 • euc2BasisFun 1 := by
        ext i; fin_cases i <;> simp [euc2BasisFun]
      rw [hv, map_add, map_smul, map_smul, hzero, smul_zero, add_zero]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    exact (Submodule.finrank_mono hsub).trans (finrank_span_singleton_le _)
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range L₁) (LinearMap.range L₂)
  have htop_rank : Module.finrank ℝ (LinearMap.range L₁ ⊔ LinearMap.range L₂) = 4 := by
    change Module.finrank ℝ (LinearMap.range (fderiv ℝ (c ∘ f) u) ⊔ LinearMap.range (fderiv ℝ (c ∘ g) y)) = 4
    rw [htop, finrank_top, finrank_euclideanSpace_fin]
  omega

/-- Auxiliary: an explicit `C^∞` cutoff `χ : Euc2 → ℝ` equal to `1` on compact `K_in` and `0`
outside open `U_out` (`K_in ⊆ U_out`), obtained by multiplying finite smooth bumps. -/
private lemma p1bStep3_exists_smooth_cutoff_euc2 {K_in U_out : Set Euc2}
    (hK_cpt : IsCompact K_in) (hU_open : IsOpen U_out) (hKU : K_in ⊆ U_out) :
    ∃ χ : Euc2 → ℝ, ContDiff ℝ ∞ χ ∧ (∀ u, 0 ≤ χ u ∧ χ u ≤ 1) ∧
      (∀ u ∈ K_in, χ u = 1) ∧ (∀ u ∉ U_out, χ u = 0) := by
  classical
  have hloc : ∀ x ∈ K_in, ∃ r > 0, Metric.closedBall x (2 * r) ⊆ U_out := fun x hx => by
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hU_open x (hKU hx)
    exact ⟨r / 3, by positivity, (Metric.closedBall_subset_ball (by linarith)).trans hsub⟩
  choose r hr_pos hr_sub using hloc
  obtain ⟨s, hs_sub, hs_cov⟩ := hK_cpt.elim_finite_subcover
    (fun x : K_in => Metric.ball x.1 (r x.1 x.2))
    (fun _ => Metric.isOpen_ball) (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hr_pos x hx)⟩)
  let b (x : K_in) (u : Euc2) : ℝ :=
    Real.smoothTransition ((4 * (r x.1 x.2) ^ 2 - ‖u - x.1‖ ^ 2) / (3 * (r x.1 x.2) ^ 2))
  have hb_cd (x : K_in) : ContDiff ℝ ∞ (b x) := by
    have hsq : ContDiff ℝ ∞ (fun u : Euc2 => ‖u - x.1‖ ^ 2) := by
      have heq : (fun u : Euc2 => ‖u - x.1‖ ^ 2) = fun u => (u 0 - x.1 0) ^ 2 + (u 1 - x.1 1) ^ 2 := by
        funext u; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      rw [heq]
      exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.sub contDiff_const).pow 2).add
        (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.sub contDiff_const).pow 2)
    exact Real.smoothTransition.contDiff.comp ((contDiff_const.sub hsq).div_const _)
  have hb_bnd (x : K_in) (u : Euc2) : 0 ≤ b x u ∧ b x u ≤ 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hb_one (x : K_in) {u : Euc2} (hu : u ∈ Metric.ball x.1 (r x.1 x.2)) : b x u = 1 := by
    have hlt : ‖u - x.1‖ < r x.1 x.2 := by simpa [Metric.mem_ball, dist_eq_norm] using hu
    have hpos : 0 < 3 * (r x.1 x.2) ^ 2 := by positivity
    exact Real.smoothTransition.one_of_one_le ((one_le_div hpos).mpr (by nlinarith [norm_nonneg (u - x.1)]))
  have hb_zero (x : K_in) {u : Euc2} (hu : u ∉ U_out) : b x u = 0 := by
    have hge : 2 * r x.1 x.2 ≤ ‖u - x.1‖ := by
      by_contra hlt; push Not at hlt
      exact hu (hr_sub x.1 x.2 (by simpa [Metric.mem_closedBall, dist_eq_norm] using hlt.le))
    have hpos : 0 < 3 * (r x.1 x.2) ^ 2 := by positivity
    exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by nlinarith [hr_pos x.1 x.2]) hpos.le)
  let χ : Euc2 → ℝ := fun u => 1 - ∏ x ∈ s, (1 - b x u)
  refine ⟨χ, contDiff_const.sub (ContDiff.finset_prod fun x _ => contDiff_const.sub (hb_cd x)), fun u => ?_,
    fun u hu => ?_, fun u hu => ?_⟩
  · have hprod0 : 0 ≤ ∏ x ∈ s, (1 - b x u) := Finset.prod_nonneg fun x _ => by linarith [(hb_bnd x u).2]
    have hprod1 : ∏ x ∈ s, (1 - b x u) ≤ 1 :=
      Finset.prod_le_one (fun x _ => by linarith [(hb_bnd x u).2]) (fun x _ => by linarith [(hb_bnd x u).1])
    dsimp only [χ]; constructor <;> linarith
  · obtain ⟨x, hx_s, hx_b⟩ := mem_iUnion₂.mp (hs_cov hu)
    dsimp only [χ]
    rw [Finset.prod_eq_zero hx_s (by rw [hb_one x hx_b, sub_self]), sub_zero]
  · dsimp only [χ]
    rw [Finset.prod_eq_one fun x _ => by rw [hb_zero x hu, sub_zero], sub_self]

/-- Compact 1D attaching circle `b(S¹ × {0}) ⊆ range b.map`. -/
def p1bStep3_bdyCore {K_obs : Set M} (b : FramedDiskBoundary M K_obs) : Set M :=
  range fun θ : BoundaryS1 => b.map ⟨(boundaryS1ToD2 θ, ⟨0, mem_closedBall_self zero_le_one⟩), θ.2⟩

lemma p1bStep3_bdyCore_compact {K_obs : Set M} (b : FramedDiskBoundary M K_obs) :
    IsCompact (p1bStep3_bdyCore b) := by
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc2) 1)
  have hcont : Continuous (fun θ : BoundaryS1 =>
      (⟨(boundaryS1ToD2 θ, ⟨0, mem_closedBall_self zero_le_one⟩), θ.2⟩ : attachingRegion)) :=
    (((continuous_subtype_val.subtype_mk _).prodMk continuous_const).subtype_mk _)
  exact isCompact_range (b.isEmbedding.continuous.comp hcont)

lemma p1bStep3_bdyCore_subset_range {K_obs : Set M} (b : FramedDiskBoundary M K_obs) :
    p1bStep3_bdyCore b ⊆ range b.map := by
  rintro _ ⟨θ, rfl⟩; exact mem_range_self _

/-- **Sign-Preserving `discSelfInterSignSum` Equality Under Sign-Preserving Bijection**:
If `D₁, D₂` have finite off-diagonal self-double-point sets linked by a sign-preserving equivalence,
then `discSelfInterSignSum orient D₂ = discSelfInterSignSum orient D₁`! -/
lemma p1bStep3_signSum_eq_of_selfEquiv (orient : SmoothOrientation4D M)
    {K₁ K₂ : Set M} {b₁ : FramedDiskBoundary M K₁} {b₂ : FramedDiskBoundary M K₂}
    (D₁ : CInfFramedDisc b₁) (D₂ : CInfFramedDisc b₂)
    (hfin₁ : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D₁.core p.1 = D₁.core p.2}.Finite)
    (e : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D₁.core p.1 = D₁.core p.2} ≃
         {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D₂.core p.1 = D₂.core p.2})
    (hsgn : ∀ p, manifoldTransverseSign4D orient (discCoreMap4D D₂) (discCoreMap4D D₂) (e p).1.1.1 (e p).1.2.1 =
                 manifoldTransverseSign4D orient (discCoreMap4D D₁) (discCoreMap4D D₁) p.1.1.1 p.1.2.1) :
    discSelfInterSignSum orient D₂ = discSelfInterSignSum orient D₁ := by
  classical
  have hfin₂ : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D₂.core p.1 = D₂.core p.2}.Finite :=
    Finite.of_equiv _ e
  let toOrd₁ : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D₁.core p.1 = D₁.core p.2} ≃
      orderedDPSet4D (discCoreMap4D D₁) :=
    { toFun := fun p => ⟨(p.1.1.1, p.1.2.1), p.1.1.2, p.1.2.2,
        fun h => p.2.1 (Subtype.ext h),
        (discCoreMap4D_eq_core D₁ p.1.1).trans (p.2.2.trans (discCoreMap4D_eq_core D₁ p.1.2).symm)⟩
      invFun := fun q => ⟨(⟨q.1.1, q.2.1⟩, ⟨q.1.2, q.2.2.1⟩),
        fun h => q.2.2.2.1 (congrArg Subtype.val h),
        (discCoreMap4D_eq_core D₁ ⟨q.1.1, q.2.1⟩).symm.trans (q.2.2.2.2.trans (discCoreMap4D_eq_core D₁ ⟨q.1.2, q.2.2.1⟩))⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  let toOrd₂ : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D₂.core p.1 = D₂.core p.2} ≃
      orderedDPSet4D (discCoreMap4D D₂) :=
    { toFun := fun p => ⟨(p.1.1.1, p.1.2.1), p.1.1.2, p.1.2.2,
        fun h => p.2.1 (Subtype.ext h),
        (discCoreMap4D_eq_core D₂ p.1.1).trans (p.2.2.trans (discCoreMap4D_eq_core D₂ p.1.2).symm)⟩
      invFun := fun q => ⟨(⟨q.1.1, q.2.1⟩, ⟨q.1.2, q.2.2.1⟩),
        fun h => q.2.2.2.1 (congrArg Subtype.val h),
        (discCoreMap4D_eq_core D₂ ⟨q.1.1, q.2.1⟩).symm.trans (q.2.2.2.2.trans (discCoreMap4D_eq_core D₂ ⟨q.1.2, q.2.2.1⟩))⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  have hord₁ : (orderedDPSet4D (discCoreMap4D D₁)).Finite := Finite.of_equiv _ toOrd₁
  have hord₂ : (orderedDPSet4D (discCoreMap4D D₂)).Finite := Finite.of_equiv _ toOrd₂
  exact (discSelfInterSignSum_eq_of_equiv orient hord₁ hord₂ ((toOrd₁.symm.trans e).trans toOrd₂)
    fun p => hsgn (toOrd₁.symm p)).symm

end OffsetCapsAndRank1

/-! ## Section 3 — Sign-Preserving Genericity of `C` Relative to `P1BStep3Stage2DualSphere` -/

section CapGenericRelDual

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

private lemma sub1BC04C1A_normalShear_tripleFree_margin
    {K_obs : Set M} {b : FramedDiskBoundary M K_obs} (D : CInfFramedDisc b)
    (hnt : ∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z → D.core x = D.core y → D.core x ≠ D.core z) :
    ∃ ε_nt > 0, ∀ (φ : Euc2 → Euc2), (∀ u : ClosedD2, ‖φ u.1‖ < ε_nt) →
      ∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
        D.extMap (euc2ProdToEuc4 (x.1, φ x.1)) = D.extMap (euc2ProdToEuc4 (y.1, φ y.1)) →
        D.extMap (euc2ProdToEuc4 (x.1, φ x.1)) ≠ D.extMap (euc2ProdToEuc4 (z.1, φ z.1)) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  obtain ⟨δ_inj, ε_inj, hδ_pos, hε_pos, _, hinj⟩ := disc_framing_uniform_local_inj_v3 D
  let K3 : Set (ClosedD2 × ClosedD2 × ClosedD2) :=
    {t | δ_inj ≤ dist t.1 t.2.1 ∧ δ_inj ≤ dist t.1 t.2.2 ∧ δ_inj ≤ dist t.2.1 t.2.2}
  have hK3_cpt : IsCompact K3 :=
    ((isClosed_le continuous_const (continuous_fst.dist (continuous_fst.comp continuous_snd))).inter
      ((isClosed_le continuous_const (continuous_fst.dist (continuous_snd.comp continuous_snd))).inter
        (isClosed_le continuous_const ((continuous_fst.comp continuous_snd).dist (continuous_snd.comp continuous_snd))))).isCompact
  let F3 : (ClosedD2 × ClosedD2 × ClosedD2) × (Euc2 × Euc2 × Euc2) → M × M × M :=
    fun p => (D.extMap (euc2ProdToEuc4 (p.1.1.1, p.2.1)),
              D.extMap (euc2ProdToEuc4 (p.1.2.1.1, p.2.2.1)),
              D.extMap (euc2ProdToEuc4 (p.1.2.2.1, p.2.2.2)))
  have hF3_cont : Continuous F3 :=
    (D.contMDiff_extMap.continuous.comp (continuous_euc2ProdToEuc4.comp
      ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk
        (continuous_fst.comp continuous_snd)))).prodMk
    ((D.contMDiff_extMap.continuous.comp (continuous_euc2ProdToEuc4.comp
      ((continuous_subtype_val.comp (continuous_fst.comp (continuous_snd.comp continuous_fst))).prodMk
        (continuous_fst.comp (continuous_snd.comp continuous_snd))))).prodMk
    (D.contMDiff_extMap.continuous.comp (continuous_euc2ProdToEuc4.comp
      ((continuous_subtype_val.comp (continuous_snd.comp (continuous_snd.comp continuous_fst))).prodMk
        (continuous_snd.comp (continuous_snd.comp continuous_snd))))))
  let Diag3 : Set (M × M × M) := {q | q.1 = q.2.1 ∧ q.1 = q.2.2}
  have hDiag3_cl : IsClosed Diag3 :=
    (isClosed_eq continuous_fst (continuous_fst.comp continuous_snd)).inter
      (isClosed_eq continuous_fst (continuous_snd.comp continuous_snd))
  have hsub : K3 ×ˢ ({((0 : Euc2), (0 : Euc2), (0 : Euc2))} : Set (Euc2 × Euc2 × Euc2)) ⊆ F3 ⁻¹' Diag3ᶜ := by
    rintro ⟨⟨x, y, z⟩, v⟩ ⟨⟨hxy, hxz, hyz⟩, hv⟩ ⟨h1, h2⟩
    have hv0 : v = (0, 0, 0) := hv; subst hv0
    have hxy_ne : x ≠ y := fun h => by rw [h, dist_self] at hxy; linarith
    have hxz_ne : x ≠ z := fun h => by rw [h, dist_self] at hxz; linarith
    have hyz_ne : y ≠ z := fun h => by rw [h, dist_self] at hyz; linarith
    have h1' : D.core x = D.core y := by
      simpa only [F3, D.extMap_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩),
        D.extMap_eq (y, ⟨0, mem_closedBall_self zero_le_one⟩)] using h1
    have h2' : D.core x = D.core z := by
      simpa only [F3, D.extMap_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩),
        D.extMap_eq (z, ⟨0, mem_closedBall_self zero_le_one⟩)] using h2
    exact hnt x y z hxy_ne hxz_ne hyz_ne h1' h2'
  obtain ⟨δ₃, hδ₃_pos, hδ₃_sub⟩ :=
    (hK3_cpt.prod isCompact_singleton).exists_thickening_subset_open (hDiag3_cl.isOpen_compl.preimage hF3_cont) hsub
  refine ⟨min ε_inj δ₃, lt_min hε_pos hδ₃_pos, fun φ hφ x y z hxy hxz hyz h1 h2 => ?_⟩
  have hφx : ‖φ x.1‖ < ε_inj := (hφ x).trans_le (min_le_left _ _)
  have hφy : ‖φ y.1‖ < ε_inj := (hφ y).trans_le (min_le_left _ _)
  have hφz : ‖φ z.1‖ < ε_inj := (hφ z).trans_le (min_le_left _ _)
  have hdxy : δ_inj ≤ dist x y := by
    by_contra hlt
    exact hinj x y (φ x.1) (φ y.1) (by simpa [Subtype.dist_eq, dist_eq_norm] using not_le.mp hlt) hφx hφy (Or.inl hxy) h1
  have hdxz : δ_inj ≤ dist x z := by
    by_contra hlt
    exact hinj x z (φ x.1) (φ z.1) (by simpa [Subtype.dist_eq, dist_eq_norm] using not_le.mp hlt) hφx hφz (Or.inl hxz) h2
  have hdyz : δ_inj ≤ dist y z := by
    by_contra hlt
    exact hinj y z (φ y.1) (φ z.1) (by simpa [Subtype.dist_eq, dist_eq_norm] using not_le.mp hlt) hφy hφz (Or.inl hyz) (h1.symm.trans h2)
  have hmem : ((x, y, z), (φ x.1, φ y.1, φ z.1)) ∈
      Metric.thickening δ₃ (K3 ×ˢ ({((0 : Euc2), (0 : Euc2), (0 : Euc2))} : Set (Euc2 × Euc2 × Euc2))) :=
    Metric.mem_thickening_iff.mpr ⟨((x, y, z), (0, 0, 0)), ⟨⟨hdxy, hdxz, hdyz⟩, rfl⟩, by
      simp only [Prod.dist_eq, dist_self, max_lt_iff, dist_zero_right]
      exact ⟨hδ₃_pos, (hφ x).trans_le (min_le_right _ _), (hφ y).trans_le (min_le_right _ _),
        (hφ z).trans_le (min_le_right _ _)⟩⟩
  exact hδ₃_sub hmem ⟨h1, h2⟩

/-- Single bad-DP elimination step via a tiny localized `normalShearDisc` bump around `x`
(preserving exact `𝓝ˢ attachingCircle` germ, exact `r₂` hits, `discSelfInterSignSum`,
`K_keep`, `b_m.core`, `Z_obs`, transversality to `Δ0, M0`, triple-freeness, and strictly reducing
`badDP` cardinality by 2!). -/
private lemma sub1BC04C1A_bump_single_bad_dp
    {k : OG.κ} {T6 : P1BDirectRerootedSixLevel D H5.U k}
    {dec : SixLevelTowerDecomp T6.tower} {i₁ : dec.r₁.Outlet}
    (S : P1BStep3Stage2DualSphere T6 dec i₁)
    {b_C : FramedDiskBoundary M OG.obstacleWExt} (D_cur : SmoothCap4D b_C)
    {K_keep Z_obs : Set M}
    (hKkeep_cpt : IsCompact K_keep) (hZobs_fin : Z_obs.Finite)
    (hbC_disj_S : Disjoint (range b_C.map) S.closedCarrier)
    (hD_dp_open : ∀ x y : ClosedD2, x ≠ y → D_cur.disc.core x = D_cur.disc.core y → ‖x.1‖ < 1 ∧ ‖y.1‖ < 1)
    (hD_self_sign : ∀ x y : ClosedD2, x ≠ y → D_cur.disc.core x = D_cur.disc.core y →
      manifoldTransverseSign4D P.orient (discCoreMap4D D_cur.disc) (discCoreMap4D D_cur.disc) x.1 y.1 ≠ 0)
    (hD_nt : ∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
      D_cur.disc.core x = D_cur.disc.core y → D_cur.disc.core x ≠ D_cur.disc.core z)
    (hD_Kkeep : Disjoint (range D_cur.disc.core) K_keep)
    (hD_bm : Disjoint (range D_cur.disc.core) (p1bStep3_bdyCore S.b_m))
    (hD_Zobs : Disjoint (range D_cur.disc.core) Z_obs)
    (hD_r2_fin : {u : ClosedD2 | D_cur.disc.core u ∈ T6.Φ '' (dec.r₂ i₁).surface.image}.Finite)
    (hD_tr_Δ : ∀ x y : ClosedD2, D_cur.disc.core x = S.Δ0.disc.core y →
      manifoldTransverseSign4D P.orient (discCoreMap4D D_cur.disc) (discCoreMap4D S.Δ0.disc) x.1 y.1 ≠ 0)
    (hD_tr_M : ∀ x y : ClosedD2, D_cur.disc.core x = S.M0.disc.core y →
      manifoldTransverseSign4D P.orient (discCoreMap4D D_cur.disc) (discCoreMap4D S.M0.disc) x.1 y.1 ≠ 0)
    (hD_dp_disj_r2 : ∀ x y : ClosedD2, x ≠ y → D_cur.disc.core x = D_cur.disc.core y →
      D_cur.disc.core x ∉ T6.Φ '' (dec.r₂ i₁).surface.image)
    {x₀ y₀ : ClosedD2} (hx₀y₀_ne : x₀ ≠ y₀)
    (hx₀y₀_eq : D_cur.disc.core x₀ = D_cur.disc.core y₀)
    (hx₀_bad : D_cur.disc.core x₀ ∈ range S.Δ0.disc.core ∪ range S.M0.disc.core) :
    ∃ D_next : SmoothCap4D b_C,
      range D_next.disc.framing ⊆ range D_cur.disc.framing ∧
      D_next.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        D_cur.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∧
      ((D_next.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
        (D_cur.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
      (∀ x y : ClosedD2, x ≠ y → D_next.disc.core x = D_next.disc.core y → ‖x.1‖ < 1 ∧ ‖y.1‖ < 1) ∧
      (∀ x y : ClosedD2, x ≠ y → D_next.disc.core x = D_next.disc.core y →
        manifoldTransverseSign4D P.orient (discCoreMap4D D_next.disc) (discCoreMap4D D_next.disc) x.1 y.1 ≠ 0) ∧
      (∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
        D_next.disc.core x = D_next.disc.core y → D_next.disc.core x ≠ D_next.disc.core z) ∧
      discSelfInterSignSum P.orient D_next.disc = discSelfInterSignSum P.orient D_cur.disc ∧
      Disjoint (range D_next.disc.core) K_keep ∧
      Disjoint (range D_next.disc.core) (p1bStep3_bdyCore S.b_m) ∧
      Disjoint (range D_next.disc.core) Z_obs ∧
      (∀ u : ClosedD2, D_next.disc.core u ∈ T6.Φ '' (dec.r₂ i₁).surface.image ↔
        D_cur.disc.core u ∈ T6.Φ '' (dec.r₂ i₁).surface.image) ∧
      (∀ u : ClosedD2, D_cur.disc.core u ∈ T6.Φ '' (dec.r₂ i₁).surface.image →
        D_next.disc.core u = D_cur.disc.core u ∧
        discCoreMap4D D_next.disc =ᶠ[𝓝 u.1] discCoreMap4D D_cur.disc) ∧
      (∀ x y : ClosedD2, D_next.disc.core x = S.Δ0.disc.core y →
        manifoldTransverseSign4D P.orient (discCoreMap4D D_next.disc) (discCoreMap4D S.Δ0.disc) x.1 y.1 ≠ 0) ∧
      (∀ x y : ClosedD2, D_next.disc.core x = S.M0.disc.core y →
        manifoldTransverseSign4D P.orient (discCoreMap4D D_next.disc) (discCoreMap4D S.M0.disc) x.1 y.1 ≠ 0) ∧
      (∀ x y : ClosedD2, x ≠ y → D_next.disc.core x = D_next.disc.core y →
        D_next.disc.core x ∉ T6.Φ '' (dec.r₂ i₁).surface.image) ∧
      ∃ (hfin_c : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D_cur.disc.core p.1 = D_cur.disc.core p.2 ∧
            D_cur.disc.core p.1 ∈ range S.Δ0.disc.core ∪ range S.M0.disc.core}.Finite)
        (hfin_n : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D_next.disc.core p.1 = D_next.disc.core p.2 ∧
            D_next.disc.core p.1 ∈ range S.Δ0.disc.core ∪ range S.M0.disc.core}.Finite),
        hfin_n.toFinset.card < hfin_c.toFinset.card := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have horient_loc := P.orient.chartSign_locallyConstant
  let surf := (dec.r₂ i₁).surface
  have hImg_sub : surf.image ⊆ T6.W := sub1BC04C1A_r2_sub_W T6 dec i₁
  have hr2_cpt : IsCompact (T6.Φ '' surf.image) :=
    surf.compact_image.image_of_continuousOn (T6.smooth.continuousOn.mono hImg_sub)
  -- Helper: interiority of intersections of `D_cur` with `Δ0` and `M0`
  have hint_Δ : ∀ x y : ClosedD2, D_cur.disc.core x = S.Δ0.disc.core y → ‖x.1‖ < 1 ∧ ‖y.1‖ < 1 := by
    intro x y hEq; constructor <;> by_contra hge
    · have h1 : ‖x.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp x.2) (not_lt.mp hge)
      let q : attachingRegion := ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr h1⟩
      exact disjoint_left.mp hbC_disj_S ⟨q, (D_cur.disc.agrees_boundary q).symm⟩
        (Or.inl (Or.inl (Or.inl (hEq ▸ S.Δ0.disc.range_core_subset (mem_range_self y)))))
    · have h1 : ‖y.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp y.2) (not_lt.mp hge)
      let θ : BoundaryS1 := ⟨y.1, mem_sphere_zero_iff_norm.mpr h1⟩
      exact disjoint_left.mp hD_bm (mem_range_self x)
        ⟨θ, (S.Δ0.disc.agrees_boundary ⟨(boundaryS1ToD2 θ, ⟨0, mem_closedBall_self zero_le_one⟩), θ.2⟩).symm.trans hEq.symm⟩
  have hint_M : ∀ x y : ClosedD2, D_cur.disc.core x = S.M0.disc.core y → ‖x.1‖ < 1 ∧ ‖y.1‖ < 1 := by
    intro x y hEq; constructor <;> by_contra hge
    · have h1 : ‖x.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp x.2) (not_lt.mp hge)
      let q : attachingRegion := ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr h1⟩
      exact disjoint_left.mp hbC_disj_S ⟨q, (D_cur.disc.agrees_boundary q).symm⟩
        (Or.inl (Or.inl (Or.inr (hEq ▸ S.M0.disc.range_core_subset (mem_range_self y)))))
    · have h1 : ‖y.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp y.2) (not_lt.mp hge)
      let θ : BoundaryS1 := ⟨y.1, mem_sphere_zero_iff_norm.mpr h1⟩
      exact disjoint_left.mp hD_bm (mem_range_self x)
        ⟨θ, (S.M0.disc.agrees_boundary ⟨(boundaryS1ToD2 θ, ⟨0, mem_closedBall_self zero_le_one⟩), θ.2⟩).symm.trans hEq.symm⟩
  -- Global stability margins for `D_cur`:
  obtain ⟨hDP_fin, ε_self, hε_self_pos, hstab_self⟩ :=
    disc_pert_transverse_stability_self P.orient horient_loc D_cur.disc D_cur.bij_fderiv hD_dp_open hD_self_sign
  obtain ⟨hΔ_fin, ε_Δ, hε_Δ_pos, hstab_Δ⟩ :=
    disc_pert_transverse_stability_disc P.orient horient_loc D_cur.disc D_cur.bij_fderiv S.Δ0.disc hint_Δ hD_tr_Δ
  obtain ⟨hM_fin, ε_M, hε_M_pos, hstab_M⟩ :=
    disc_pert_transverse_stability_disc P.orient horient_loc D_cur.disc D_cur.bij_fderiv S.M0.disc hint_M hD_tr_M
  obtain ⟨ε_nt, hε_nt_pos, hnt_spec⟩ := sub1BC04C1A_normalShear_tripleFree_margin D_cur.disc hD_nt
  obtain ⟨δ_inj, ε_inj, hδ_inj_pos, hε_inj_pos, _, hinj_loc⟩ := disc_framing_uniform_local_inj_v3 D_cur.disc
  -- Local transverse stability at `(x₀, y₀)`:
  have hEq0 : D_cur.disc.extMap (euc2ProdToEuc4 (x₀.1, 0)) = D_cur.disc.extMap (euc2ProdToEuc4 (y₀.1, 0)) := by
    rw [D_cur.disc.extMap_eq (x₀, ⟨0, mem_closedBall_self zero_le_one⟩),
        D_cur.disc.extMap_eq (y₀, ⟨0, mem_closedBall_self zero_le_one⟩)]; exact hx₀y₀_eq
  obtain ⟨ρ_st, ε_st, hρ_st_pos, hε_st_pos, hloc_st⟩ :=
    local_manifold_transverse_stability_normal_pert P.orient horient_loc
      D_cur.disc.contMDiff_extMap D_cur.disc.contMDiff_extMap hEq0 (hD_self_sign x₀ y₀ hx₀y₀_ne hx₀y₀_eq)
  -- Finite sets of points in `Euc2` to avoid around `x₀` and `y₀`:
  let S_dpPts : Set Euc2 := (fun p : ClosedD2 × ClosedD2 => p.1.1) ''
    {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D_cur.disc.core p.1 = D_cur.disc.core p.2}
  have hSdp_fin : S_dpPts.Finite := hDP_fin.image _
  let S_r2Pts : Set Euc2 := (fun u : ClosedD2 => u.1) '' {u : ClosedD2 | D_cur.disc.core u ∈ T6.Φ '' surf.image}
  have hSr2_fin : S_r2Pts.Finite := hD_r2_fin.image _
  let S_dualPts : Set Euc2 := (fun p : ClosedD2 × ClosedD2 => p.1.1) ''
    ({p : ClosedD2 × ClosedD2 | D_cur.disc.core p.1 = S.Δ0.disc.core p.2} ∪
     {p : ClosedD2 × ClosedD2 | D_cur.disc.core p.1 = S.M0.disc.core p.2})
  have hSdual_fin : S_dualPts.Finite := (hΔ_fin.union hM_fin).image _
  have ⟨hx₀_lt1, hy₀_lt1⟩ := hD_dp_open x₀ y₀ hx₀y₀_ne hx₀y₀_eq
  have hx₀_not_otherDP : x₀.1 ∉ (S_dpPts \ {x₀.1}) ∪ S_r2Pts := by
    rintro (⟨_, hne⟩ | ⟨u, hu, huEq⟩)
    · exact hne rfl
    · have hxu : u = x₀ := Subtype.ext huEq
      exact hD_dp_disj_r2 x₀ y₀ hx₀y₀_ne hx₀y₀_eq (hxu ▸ hu)
  have hy₀_not_otherDual : y₀.1 ∉ (S_dualPts \ {y₀.1}) ∪ S_r2Pts := by
    rintro (⟨_, hne⟩ | ⟨u, hu, huEq⟩)
    · exact hne rfl
    · have hyu : u = y₀ := Subtype.ext huEq
      exact hD_dp_disj_r2 x₀ y₀ hx₀y₀_ne hx₀y₀_eq (hx₀y₀_eq.trans (hyu ▸ hu))
  have hO_x : IsOpen (OpenD2 \ ((S_dpPts \ {x₀.1}) ∪ S_r2Pts)) :=
    Metric.isOpen_ball.sdiff ((hSdp_fin.subset diff_subset).union hSr2_fin).isClosed
  have hO_y : IsOpen (OpenD2 \ ((S_dualPts \ {y₀.1}) ∪ S_r2Pts)) :=
    Metric.isOpen_ball.sdiff ((hSdual_fin.subset diff_subset).union hSr2_fin).isClosed
  obtain ⟨rx, hrx_pos, hrx_sub⟩ := Metric.isOpen_iff.mp hO_x x₀.1 ⟨mem_ball_zero_iff.mpr hx₀_lt1, hx₀_not_otherDP⟩
  obtain ⟨ry, hry_pos, hry_sub⟩ := Metric.isOpen_iff.mp hO_y y₀.1 ⟨mem_ball_zero_iff.mpr hy₀_lt1, hy₀_not_otherDual⟩
  have hdist_xy : 0 < dist x₀.1 y₀.1 := dist_pos.mpr (fun h => hx₀y₀_ne (Subtype.ext h))
  let δ : ℝ := min (min (rx / 2) (ry / 2)) (min (min (dist x₀.1 y₀.1 / 4) (δ_inj / 2)) (min (ρ_st / 2) ((1 - ‖x₀.1‖) / 4)))
  have hδ_pos : 0 < δ :=
    lt_min (lt_min (by positivity) (by positivity))
      (lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by linarith)))
  have hδ_rx : δ ≤ rx / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_ry : δ ≤ ry / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_dxy : δ ≤ dist x₀.1 y₀.1 / 4 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδ_inj : δ ≤ δ_inj / 2 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδ_ρst : δ ≤ ρ_st / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_1x : δ ≤ (1 - ‖x₀.1‖) / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  -- Cutoff `χ` = 1 on `closedBall x₀ (δ / 2)`, 0 outside `ball x₀ δ`:
  obtain ⟨χ, hχ_cd, hχ_bnd, hχ_one, hχ_zero⟩ :=
    p1bStep3_exists_smooth_cutoff_euc2 (isCompact_closedBall x₀.1 (δ / 2)) Metric.isOpen_ball
      (Metric.closedBall_subset_ball (by linarith))
  have hMχ_ex : ∃ Mχ : ℝ, 1 ≤ Mχ ∧ ∀ u ∈ ClosedD2, ‖fderiv ℝ χ u‖ ≤ Mχ := by
    have hcont : Continuous (fun u : Euc2 => ‖fderiv ℝ χ u‖) := (hχ_cd.continuous_fderiv (by simp)).norm
    obtain ⟨um, -, hum_max⟩ := (isCompact_closedBall (0 : Euc2) 1).exists_isMaxOn
      ⟨0, mem_closedBall_self zero_le_one⟩ hcont.continuousOn
    exact ⟨max 1 ‖fderiv ℝ χ um‖, le_max_left _ _, fun u hu => (hum_max hu).trans (le_max_right _ _)⟩
  obtain ⟨Mχ, hMχ_ge1, hMχ_bd⟩ := hMχ_ex
  -- Radius `r₀ < 1` covering `ball x₀ δ`:
  let r₀ : ℝ := max (1 / 2) (‖x₀.1‖ + 2 * δ)
  have hr₀_pos : 0 < r₀ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hr₀_lt1 : r₀ < 1 := max_lt (by norm_num) (by linarith)
  have hball_r0 : ∀ u : Euc2, r₀ < ‖u‖ → u ∉ Metric.ball x₀.1 δ := fun u hu hm => by
    have h1 : ‖u - x₀.1‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hm
    have htr := norm_add_le (u - x₀.1) x₀.1; rw [sub_add_cancel] at htr
    have h2 : ‖x₀.1‖ + 2 * δ ≤ r₀ := le_max_right _ _
    linarith
  -- Compact avoidance margins for `D_cur.extMap (u, v)`:
  let K_av_all : Set M := K_keep ∪ p1bStep3_bdyCore S.b_m ∪ Z_obs
  have hKav_cl : IsClosed K_av_all :=
    (hKkeep_cpt.isClosed.union (p1bStep3_bdyCore_compact S.b_m).isClosed).union hZobs_fin.isClosed
  have hD_ext_cont : Continuous (fun p : ClosedD2 × Euc2 => D_cur.disc.extMap (euc2ProdToEuc4 (p.1.1, p.2))) :=
    D_cur.disc.contMDiff_extMap.continuous.comp (continuous_euc2ProdToEuc4.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
  have hε_av_ex : ∃ ε_av > 0, ∀ u : ClosedD2, ∀ v : Euc2, ‖v‖ < ε_av →
      D_cur.disc.extMap (euc2ProdToEuc4 (u.1, v)) ∉ K_av_all := by
    obtain ⟨e, he_pos, he_sub⟩ := (isCompact_univ.prod isCompact_singleton).exists_thickening_subset_open
      (hKav_cl.isOpen_compl.preimage hD_ext_cont) (by
        rintro ⟨u, v⟩ ⟨-, hv⟩; have hv0 : v = 0 := hv; subst hv0
        change D_cur.disc.extMap (euc2ProdToEuc4 (u.1, 0)) ∉ K_av_all
        rw [D_cur.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)]
        rintro ((hK | hb) | hZ)
        · exact disjoint_left.mp hD_Kkeep (mem_range_self u) hK
        · exact disjoint_left.mp hD_bm (mem_range_self u) hb
        · exact disjoint_left.mp hD_Zobs (mem_range_self u) hZ)
    exact ⟨e, he_pos, fun u v hv => he_sub (Metric.mem_thickening_iff.mpr ⟨(u, 0), ⟨trivial, rfl⟩,
      by simp [Prod.dist_eq, dist_eq_norm, hv]⟩)⟩
  obtain ⟨ε_av, hε_av_pos, hε_av_spec⟩ := hε_av_ex
  -- Avoidance of `T6.Φ '' surf.image` on compact `closedBall x₀ δ` (since `closedBall x₀ δ ⊆ ball x₀ rx` avoids `S_r2Pts`!):
  have hε_r2_ex : ∃ ε_r2 > 0, ∀ u : ClosedD2, u.1 ∈ Metric.closedBall x₀.1 δ → ∀ v : Euc2, ‖v‖ < ε_r2 →
      D_cur.disc.extMap (euc2ProdToEuc4 (u.1, v)) ∉ T6.Φ '' surf.image := by
    let K_bx : Set ClosedD2 := {u : ClosedD2 | u.1 ∈ Metric.closedBall x₀.1 δ}
    have hKbx_cpt : IsCompact K_bx := (Metric.isClosed_closedBall.preimage continuous_subtype_val).isCompact
    obtain ⟨e, he_pos, he_sub⟩ := (hKbx_cpt.prod isCompact_singleton).exists_thickening_subset_open
      (hr2_cpt.isClosed.isOpen_compl.preimage hD_ext_cont) (by
        rintro ⟨u, v⟩ ⟨hu, hv⟩; have hv0 : v = 0 := hv; subst hv0
        change D_cur.disc.extMap (euc2ProdToEuc4 (u.1, 0)) ∉ T6.Φ '' surf.image
        rw [D_cur.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)]
        intro hr2
        have hmem : u.1 ∈ Metric.ball x₀.1 rx := Metric.closedBall_subset_ball (by linarith) hu
        exact (hrx_sub hmem).2 (Or.inr ⟨u, hr2, rfl⟩))
    exact ⟨e, he_pos, fun u hu v hv => he_sub (Metric.mem_thickening_iff.mpr ⟨(u, 0), ⟨hu, rfl⟩,
      by simp [Prod.dist_eq, dist_eq_norm, hv]⟩)⟩
  obtain ⟨ε_r2, hε_r2_pos, hε_r2_spec⟩ := hε_r2_ex
  -- Also ensure perturbed `(x', y')` lands strictly inside `ball x₀ (δ / 2) × ball y₀ δ`!
  -- By `hloc_st`, if we shrink `ρ_loc := min ρ_st (δ / 4)`? Wait: `hloc_st` returns `p ∈ ball x₀ ρ_st × ball y₀ ρ_st`!
  -- Even simpler: compactness of `(closedBall x₀ ρ_st × closedBall y₀ ρ_st) \ (ball x₀ (δ/2) × ball y₀ δ)` gives `ε_loc > 0`!
  let K_ann : Set (Euc2 × Euc2) :=
    (Metric.closedBall x₀.1 ρ_st ×ˢ Metric.closedBall y₀.1 ρ_st) \ (Metric.ball x₀.1 (δ / 2) ×ˢ Metric.ball y₀.1 δ)
  have hKann_cpt : IsCompact K_ann :=
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).diff (Metric.isOpen_ball.prod Metric.isOpen_ball)
  have hKann_ne : ∀ z ∈ K_ann, D_cur.disc.extMap (euc2ProdToEuc4 (z.1, 0)) ≠ D_cur.disc.extMap (euc2ProdToEuc4 (z.2, 0)) := by
    intro z hz hEqz
    obtain ⟨pu, _, _, _, _, huniq0⟩ := hloc_st (fun _ => 0) (fun _ => 0) contDiff_const contDiff_const
      (fun _ _ => by simp [hε_st_pos]) (fun _ _ => by simp [hε_st_pos])
    have hzp : z = (x₀.1, y₀.1) :=
      (huniq0 z hz.1.1 hz.1.2 hEqz).trans
        (huniq0 (x₀.1, y₀.1) (mem_closedBall_self hρ_st_pos.le) (mem_closedBall_self hρ_st_pos.le) hEq0).symm
    exact hz.2 (by rw [hzp]; exact ⟨Metric.mem_ball_self (half_pos hδ_pos), Metric.mem_ball_self hδ_pos⟩)
  have hε_loc_ex : ∃ ε_loc > 0, ∀ z ∈ K_ann, ∀ v : Euc2, ‖v‖ < ε_loc →
      D_cur.disc.extMap (euc2ProdToEuc4 (z.1, v)) ≠ D_cur.disc.extMap (euc2ProdToEuc4 (z.2, 0)) := by
    let F_ann : (Euc2 × Euc2) × Euc2 → M × M :=
      fun p => (D_cur.disc.extMap (euc2ProdToEuc4 (p.1.1, p.2)), D_cur.disc.extMap (euc2ProdToEuc4 (p.1.2, 0)))
    have hF_cont : Continuous F_ann :=
      (D_cur.disc.contMDiff_extMap.continuous.comp (continuous_euc2ProdToEuc4.comp
        ((continuous_fst.comp continuous_fst).prodMk continuous_snd))).prodMk
      (D_cur.disc.contMDiff_extMap.continuous.comp (continuous_euc2ProdToEuc4.comp
        ((continuous_snd.comp continuous_fst).prodMk continuous_const)))
    obtain ⟨e, he_pos, he_sub⟩ := (hKann_cpt.prod isCompact_singleton).exists_thickening_subset_open
      ((isClosed_eq continuous_fst continuous_snd).isOpen_compl.preimage hF_cont) (by
        rintro ⟨z, v⟩ ⟨hz, hv⟩; have hv0 : v = 0 := hv; subst hv0; exact hKann_ne z hz)
    exact ⟨e, he_pos, fun z hz v hv => he_sub (Metric.mem_thickening_iff.mpr ⟨(z, 0), ⟨hz, rfl⟩,
      by simp [Prod.dist_eq, dist_eq_norm, hv]⟩)⟩
  obtain ⟨ε_loc, hε_loc_pos, hε_loc_spec⟩ := hε_loc_ex
  -- Also ensure `‖fderiv ℝ χ u‖ ≤ Mχ_all` on compact `closedBall x₀ (2 * ρ_st)`!
  have hMχ_st_ex : ∃ M_st : ℝ, Mχ ≤ M_st ∧ ∀ u ∈ Metric.closedBall x₀.1 (2 * ρ_st), ‖fderiv ℝ χ u‖ ≤ M_st := by
    have hcont : Continuous (fun u : Euc2 => ‖fderiv ℝ χ u‖) := (hχ_cd.continuous_fderiv (by simp)).norm
    obtain ⟨um, -, hum_max⟩ := (isCompact_closedBall x₀.1 (2 * ρ_st)).exists_isMaxOn
      ⟨x₀.1, mem_closedBall_self (by positivity)⟩ hcont.continuousOn
    exact ⟨max Mχ ‖fderiv ℝ χ um‖, le_max_left _ _, fun u hu => (hum_max hu).trans (le_max_right _ _)⟩
  obtain ⟨M_st, hMst_ge, hMst_bd⟩ := hMχ_st_ex
  have hMst_pos : 0 < M_st := by linarith
  -- Choose a tiny NONZERO shift vector `v₀ := (t_v, 0) : Euc2`!
  let ε_c1 : ℝ := min (min ε_self ε_Δ) (min ε_M ε_st)
  have hεc1_pos : 0 < ε_c1 := lt_min (lt_min hε_self_pos hε_Δ_pos) (lt_min hε_M_pos hε_st_pos)
  let ε_all : ℝ := min (min (1 / 4) (ε_c1 / (2 * M_st))) (min (min ε_nt ε_inj) (min (min ε_av ε_r2) ε_loc))
  have hεall_pos : 0 < ε_all :=
    lt_min (lt_min (by norm_num) (by positivity))
      (lt_min (lt_min hε_nt_pos hε_inj_pos) (lt_min (lt_min hε_av_pos hε_r2_pos) hε_loc_pos))
  let t_v : ℝ := ε_all / 2
  have htv_pos : 0 < t_v := half_pos hεall_pos
  let v₀ : Euc2 := WithLp.toLp 2 ![t_v, 0]
  have hv₀_norm : ‖v₀‖ = t_v := by
    have hsq := EuclideanSpace.norm_sq_eq v₀
    rw [Fin.sum_univ_two] at hsq
    simp only [v₀, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Real.norm_eq_abs, sq_abs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at hsq
    nlinarith [norm_nonneg v₀]
  have hv₀_ne : v₀ ≠ 0 := fun h => by rw [h, norm_zero] at hv₀_norm; linarith
  have hv₀_lt : ‖v₀‖ < ε_all := by rw [hv₀_norm]; dsimp [t_v]; linarith
  let φ : Euc2 → Euc2 := fun u => χ u • v₀
  have hφ_cd : ContDiff ℝ ∞ φ := hχ_cd.smul contDiff_const
  have hφ_supp : ∀ u : Euc2, r₀ < ‖u‖ → φ u = 0 := fun u hu => by simp [φ, hχ_zero u (hball_r0 u hu)]
  have hφ_le_v0 (u : Euc2) : ‖φ u‖ ≤ ‖v₀‖ := by
    rw [show φ u = χ u • v₀ from rfl, norm_smul, Real.norm_of_nonneg (hχ_bnd u).1]
    nlinarith [(hχ_bnd u).2, norm_nonneg v₀]
  have hφ_norm : ∀ u : Euc2, ‖φ u‖ ≤ 1 / 4 := fun u =>
    (hφ_le_v0 u).trans (hv₀_lt.le.trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hφ_c1_bd : ∀ u : Euc2, ‖fderiv ℝ χ u‖ ≤ M_st → ‖φ u‖ < ε_c1 ∧ ‖fderiv ℝ φ u‖ < ε_c1 := fun u hbd => by
    have hv_c1 : ‖v₀‖ < ε_c1 / (2 * M_st) := hv₀_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    constructor
    · have h1 : ε_c1 / (2 * M_st) ≤ ε_c1 := by rw [div_le_iff₀ (by positivity)]; nlinarith
      exact (hφ_le_v0 u).trans_lt (hv_c1.trans_le h1)
    · have hfd : fderiv ℝ φ u = (fderiv ℝ χ u).smulRight v₀ :=
        ((hχ_cd.differentiable (by simp) u).hasFDerivAt.smul_const v₀).fderiv
      rw [hfd, ContinuousLinearMap.norm_smulRight_apply]
      have h2 : M_st * (ε_c1 / (2 * M_st)) = ε_c1 / 2 := by field_simp [(by linarith : M_st ≠ 0)]
      nlinarith [norm_nonneg (fderiv ℝ χ u), norm_nonneg v₀, mul_lt_mul_of_pos_left hv_c1 hMst_pos]
  let D_raw : CInfFramedDisc b_C := normalShearDisc D_cur.disc hr₀_pos hr₀_lt1 φ hφ_cd hφ_supp hφ_norm D_cur.bij_fderiv
  have hDraw_bij := normalShearDisc_bijective_fderiv D_cur.disc hr₀_pos hr₀_lt1 φ hφ_cd hφ_supp hφ_norm D_cur.bij_fderiv
  have hDraw_rng := normalShearDisc_range_subset D_cur.disc hr₀_pos hr₀_lt1 φ hφ_cd hφ_supp hφ_norm D_cur.bij_fderiv
  have hDraw_open : D_raw.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
      D_cur.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨q, hq, hq1, _⟩ := normalShearMap4D_maps_handle hr₀_lt1 hφ_supp hφ_norm p
    refine ⟨q, by rwa [hq1], ?_⟩
    change D_cur.disc.framing q = D_cur.disc.extMap (normalShearMap4D r₀ φ (handleToEuc4 p))
    rw [hq, D_cur.disc.extMap_eq]
  let D_next : SmoothCap4D b_C := ⟨D_raw, hDraw_bij, D_cur.open_disj_bdy.mono_left hDraw_open⟩
  have hDnext_core (u : ClosedD2) : D_next.disc.core u = D_cur.disc.extMap (euc2ProdToEuc4 (u.1, φ u.1)) :=
    normalShearDisc_core_eq D_cur.disc hr₀_pos hr₀_lt1 φ hφ_cd hφ_supp hφ_norm D_cur.bij_fderiv u
  have hDnext_cm (u : Euc2) : discCoreMap4D D_next.disc u = D_cur.disc.extMap (euc2ProdToEuc4 (u, φ u)) := by
    simp [discCoreMap4D, D_next, D_raw, normalShearDisc, cinfFramedDisc_of_global_immersion_4d,
      normalShearMap4D, euc4ToEuc2Prod_euc2ProdToEuc4]
  -- Exact `𝓝ˢ attachingCircle` germ:
  have hDnext_germ : (D_next.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
      (D_cur.disc.extMap ∘ complexTwoToEuc4CLE_A8) := by
    let r_mid : ℝ := (1 + r₀) / 2
    have hrm_gt : r₀ < r_mid := by dsimp [r_mid]; linarith
    have hrm_lt : r_mid < 1 := by dsimp [r_mid]; linarith
    filter_upwards [(isOpen_lt continuous_const (continuous_fst.norm : Continuous fun p : complexTwoSpace => ‖p.1‖)).mem_nhdsSet.mpr
      (fun p hp => by change r_mid < ‖p.1‖; rw [(attachingCircle_iff.mp hp).1]; exact hrm_lt)] with p hp
    have hn : r_mid < ‖(euc4ToEuc2Prod (complexTwoToEuc4CLE_A8 p)).1‖ := by
      simpa [complexTwoToEuc4CLE_A8_apply, euc4ToEuc2Prod_euc2ProdToEuc4, complexToEuc2CLE_A8_norm] using hp
    change D_cur.disc.extMap (normalShearMap4D r₀ φ (complexTwoToEuc4CLE_A8 p)) = D_cur.disc.extMap (complexTwoToEuc4CLE_A8 p)
    congr 1; unfold normalShearMap4D
    rw [normalScaleFactor_eq_one hr₀_lt1 (by dsimp [r_mid] at hn; linarith), one_smul,
      hφ_supp _ (hrm_gt.trans hn), add_zero, euc2ProdToEuc4_euc4ToEuc2Prod]
  -- Stability equivalences:
  have hφ_c1_D2 : ∀ u ∈ ClosedD2, ‖φ u‖ < ε_c1 ∧ ‖fderiv ℝ φ u‖ < ε_c1 := fun u hu => hφ_c1_bd u ((hMχ_bd u hu).trans hMst_ge)
  obtain ⟨e_self, he_self⟩ := hstab_self hr₀_pos hr₀_lt1 φ hφ_cd hφ_supp hφ_norm
    (fun u hu => ⟨(hφ_c1_D2 u hu).1.trans_le ((min_le_left _ _).trans (min_le_left _ _)),
                  (hφ_c1_D2 u hu).2.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩)
  obtain ⟨e_Δ, he_Δ⟩ := hstab_Δ hr₀_pos hr₀_lt1 φ hφ_cd hφ_supp hφ_norm
    (fun u hu => ⟨(hφ_c1_D2 u hu).1.trans_le ((min_le_left _ _).trans (min_le_right _ _)),
                  (hφ_c1_D2 u hu).2.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩)
  obtain ⟨e_M, he_M⟩ := hstab_M hr₀_pos hr₀_lt1 φ hφ_cd hφ_supp hφ_norm
    (fun u hu => ⟨(hφ_c1_D2 u hu).1.trans_le ((min_le_right _ _).trans (min_le_left _ _)),
                  (hφ_c1_D2 u hu).2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩)
  have hDnext_dp_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D_next.disc.core p.1 = D_next.disc.core p.2}.Finite :=
    Finite.of_equiv _ e_self
  have hDnext_self_sign : ∀ x y : ClosedD2, x ≠ y → D_next.disc.core x = D_next.disc.core y →
      manifoldTransverseSign4D P.orient (discCoreMap4D D_next.disc) (discCoreMap4D D_next.disc) x.1 y.1 ≠ 0 := by
    intro x y hne hEq
    let q : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D_next.disc.core p.1 = D_next.disc.core p.2} := ⟨(x, y), hne, hEq⟩
    have h := he_self (e_self.symm q); rw [Equiv.apply_symm_apply] at h
    change manifoldTransverseSign4D P.orient (discCoreMap4D D_next.disc) (discCoreMap4D D_next.disc) x.1 y.1 = _ at h
    rw [h]; exact hD_self_sign _ _ (e_self.symm q).2.1 (e_self.symm q).2.2
  have hDnext_dp_open : ∀ x y : ClosedD2, x ≠ y → D_next.disc.core x = D_next.disc.core y → ‖x.1‖ < 1 ∧ ‖y.1‖ < 1 := by
    intro x y hne hEq
    constructor <;> by_contra hge
    · have h1 : ‖x.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp x.2) (not_lt.mp hge)
      have hxb : D_next.disc.core x ∈ range b_C.map :=
        ⟨⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr h1⟩, (D_next.disc.agrees_boundary _).symm⟩
      by_cases hy1 : ‖y.1‖ < 1
      · exact disjoint_left.mp D_next.open_disj_bdy ⟨(y, ⟨0, mem_closedBall_self zero_le_one⟩), mem_ball_zero_iff.mpr hy1, rfl⟩ (hEq ▸ hxb)
      · have hy1' : ‖y.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp y.2) (not_lt.mp hy1)
        exact hne (Prod.mk.inj (congrArg Subtype.val (b_C.isEmbedding.injective
          ((D_next.disc.agrees_boundary ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr h1⟩).symm.trans
            (hEq.trans (D_next.disc.agrees_boundary ⟨(y, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hy1'⟩)))))).1
    · have h1 : ‖y.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp y.2) (not_lt.mp hge)
      have hyb : D_next.disc.core y ∈ range b_C.map :=
        ⟨⟨(y, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr h1⟩, (D_next.disc.agrees_boundary _).symm⟩
      by_cases hx1 : ‖x.1‖ < 1
      · exact disjoint_left.mp D_next.open_disj_bdy ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), mem_ball_zero_iff.mpr hx1, rfl⟩ (hEq.symm ▸ hyb)
      · have hx1' : ‖x.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp x.2) (not_lt.mp hx1)
        exact hne (Prod.mk.inj (congrArg Subtype.val (b_C.isEmbedding.injective
          ((D_next.disc.agrees_boundary ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hx1'⟩).symm.trans
            (hEq.trans (D_next.disc.agrees_boundary ⟨(y, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr h1⟩)))))).1
  have hDnext_nt : ∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
      D_next.disc.core x = D_next.disc.core y → D_next.disc.core x ≠ D_next.disc.core z := by
    intro x y z hxy hxz hyz h1
    rw [hDnext_core x, hDnext_core y] at h1; rw [hDnext_core x, hDnext_core z]
    exact hnt_spec φ (fun u => (hφ_le_v0 u.1).trans_lt (hv₀_lt.trans_le
      ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))) x y z hxy hxz hyz h1
  have hDnext_signSum : discSelfInterSignSum P.orient D_next.disc = discSelfInterSignSum P.orient D_cur.disc :=
    p1bStep3_signSum_eq_of_selfEquiv P.orient D_cur.disc D_next.disc hDP_fin e_self he_self
  have hDnext_av : ∀ u : ClosedD2, D_next.disc.core u ∉ K_av_all := fun u => by
    rw [hDnext_core u]
    exact hε_av_spec u (φ u.1) ((hφ_le_v0 u.1).trans_lt (hv₀_lt.trans_le
      ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))))
  have hDnext_tr_Δ : ∀ x y : ClosedD2, D_next.disc.core x = S.Δ0.disc.core y →
      manifoldTransverseSign4D P.orient (discCoreMap4D D_next.disc) (discCoreMap4D S.Δ0.disc) x.1 y.1 ≠ 0 := by
    intro x y hEq
    let q : {p : ClosedD2 × ClosedD2 | D_next.disc.core p.1 = S.Δ0.disc.core p.2} := ⟨(x, y), hEq⟩
    have h := he_Δ (e_Δ.symm q); rw [Equiv.apply_symm_apply] at h
    change manifoldTransverseSign4D P.orient (discCoreMap4D D_next.disc) (discCoreMap4D S.Δ0.disc) x.1 y.1 = _ at h
    rw [h]; exact hD_tr_Δ _ _ (e_Δ.symm q).2
  have hDnext_tr_M : ∀ x y : ClosedD2, D_next.disc.core x = S.M0.disc.core y →
      manifoldTransverseSign4D P.orient (discCoreMap4D D_next.disc) (discCoreMap4D S.M0.disc) x.1 y.1 ≠ 0 := by
    intro x y hEq
    let q : {p : ClosedD2 × ClosedD2 | D_next.disc.core p.1 = S.M0.disc.core p.2} := ⟨(x, y), hEq⟩
    have h := he_M (e_M.symm q); rw [Equiv.apply_symm_apply] at h
    change manifoldTransverseSign4D P.orient (discCoreMap4D D_next.disc) (discCoreMap4D S.M0.disc) x.1 y.1 = _ at h
    rw [h]; exact hD_tr_M _ _ (e_M.symm q).2
  -- Exact preservation of `r₂` hits:
  have hDnext_r2_iff : ∀ u : ClosedD2, D_next.disc.core u ∈ T6.Φ '' surf.image ↔ D_cur.disc.core u ∈ T6.Φ '' surf.image := by
    intro u; constructor
    · intro hr2
      have hnot : u.1 ∉ Metric.closedBall x₀.1 δ := fun hm =>
        hε_r2_spec u hm (φ u.1) ((hφ_le_v0 u.1).trans_lt (hv₀_lt.trans_le
          ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))))) (hDnext_core u ▸ hr2)
      have hEq : D_next.disc.core u = D_cur.disc.core u := by
        rw [hDnext_core u, show φ u.1 = 0 from by simp [φ, hχ_zero u.1 (fun h => hnot (Metric.ball_subset_closedBall h))]]
        exact D_cur.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)
      rwa [← hEq]
    · intro hr2
      have hnot : u.1 ∉ Metric.closedBall x₀.1 δ := fun hm =>
        (hrx_sub (Metric.closedBall_subset_ball (by linarith) hm)).2 (Or.inr ⟨u, hr2, rfl⟩)
      have hEq : D_next.disc.core u = D_cur.disc.core u := by
        rw [hDnext_core u, show φ u.1 = 0 from by simp [φ, hχ_zero u.1 (fun h => hnot (Metric.ball_subset_closedBall h))]]
        exact D_cur.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)
      rwa [hEq]
  have hDnext_r2_loc : ∀ u : ClosedD2, D_cur.disc.core u ∈ T6.Φ '' surf.image →
      D_next.disc.core u = D_cur.disc.core u ∧ discCoreMap4D D_next.disc =ᶠ[𝓝 u.1] discCoreMap4D D_cur.disc := by
    intro u hu
    have hnot : u.1 ∉ Metric.closedBall x₀.1 δ := fun hm =>
      (hrx_sub (Metric.closedBall_subset_ball (by linarith) hm)).2 (Or.inr ⟨u, hu, rfl⟩)
    have hev : discCoreMap4D D_next.disc =ᶠ[𝓝 u.1] discCoreMap4D D_cur.disc := by
      filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hnot] with w hw
      rw [hDnext_cm w, show φ w = 0 from by simp [φ, hχ_zero w (fun h => hw (Metric.ball_subset_closedBall h))]]
      rfl
    exact ⟨(discCoreMap4D_eq_core D_next.disc u).symm.trans (hev.eq_of_nhds.trans (discCoreMap4D_eq_core D_cur.disc u)), hev⟩
  -- Key step: locate the moved self-DP `(x', y') ∈ ball x₀ (δ / 2) × ball y₀ δ` and prove `badDP` strictly shrinks!
  obtain ⟨p_new, hp1_st, hp2_st, hp_eq, _, _⟩ :=
    hloc_st φ (fun _ => 0) hφ_cd contDiff_const
      (fun u hu => ⟨(hφ_c1_bd u (hMst_bd u hu)).1.trans_le ((min_le_right _ _).trans (min_le_right _ _)),
                    (hφ_c1_bd u (hMst_bd u hu)).2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩)
      (fun _ _ => by simp [hε_st_pos])
  have hp_in_box : p_new ∈ Metric.ball x₀.1 (δ / 2) ×ˢ Metric.ball y₀.1 δ := by
    by_contra hnot
    exact hε_loc_spec p_new ⟨⟨Metric.ball_subset_closedBall hp1_st, Metric.ball_subset_closedBall hp2_st⟩, hnot⟩
      (φ p_new.1) ((hφ_le_v0 p_new.1).trans_lt (hv₀_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
      hp_eq
  have hx'_D2 : p_new.1 ∈ ClosedD2 := ball_subset_closedBall (hrx_sub (Metric.ball_subset_ball (by linarith) hp_in_box.1)).1
  have hy'_D2 : p_new.2 ∈ ClosedD2 := ball_subset_closedBall (hry_sub (Metric.ball_subset_ball (by linarith) hp_in_box.2)).1
  let x' : ClosedD2 := ⟨p_new.1, hx'_D2⟩
  let y' : ClosedD2 := ⟨p_new.2, hy'_D2⟩
  have hy'_not_ball : y'.1 ∉ Metric.ball x₀.1 δ := fun hm => by
    have h1 : dist y'.1 x₀.1 < δ := Metric.mem_ball.mp hm
    have h2 : dist y'.1 y₀.1 < δ := Metric.mem_ball.mp hp_in_box.2
    have htr := dist_triangle x₀.1 y'.1 y₀.1; rw [dist_comm x₀.1 y'.1] at htr; linarith
  have hx'y'_ne : x' ≠ y' := fun h => hy'_not_ball (h ▸ Metric.ball_subset_ball (by linarith) hp_in_box.1)
  have hx'y'_eq : D_next.disc.core x' = D_next.disc.core y' := by
    rw [hDnext_core x', hDnext_core y', show φ y'.1 = 0 from by simp [φ, hχ_zero y'.1 hy'_not_ball]]
    exact hp_eq
  -- `y' ≠ y₀`, because otherwise `D_cur.extMap (x', v₀) = D_cur.extMap (x₀, 0)` contradicts local injectivity!
  have hy'_ne_y0 : y' ≠ y₀ := by
    intro hyEq
    have hφx' : φ x'.1 = v₀ := by simp [φ, hχ_one x'.1 (Metric.ball_subset_closedBall hp_in_box.1)]
    have hEq_ext : D_cur.disc.extMap (euc2ProdToEuc4 (x'.1, v₀)) = D_cur.disc.extMap (euc2ProdToEuc4 (x₀.1, 0)) := by
      calc D_cur.disc.extMap (euc2ProdToEuc4 (x'.1, v₀))
          = D_cur.disc.extMap (euc2ProdToEuc4 (x'.1, φ x'.1)) := by rw [hφx']
        _ = D_next.disc.core x' := (hDnext_core x').symm
        _ = D_next.disc.core y' := hx'y'_eq
        _ = D_cur.disc.extMap (euc2ProdToEuc4 (y'.1, 0)) := by
            rw [hDnext_core y', show φ y'.1 = 0 from by simp [φ, hχ_zero y'.1 hy'_not_ball]]
        _ = D_cur.disc.core y₀ := by rw [hyEq, D_cur.disc.extMap_eq (y₀, ⟨0, mem_closedBall_self zero_le_one⟩)]
        _ = D_cur.disc.core x₀ := hx₀y₀_eq.symm
        _ = D_cur.disc.extMap (euc2ProdToEuc4 (x₀.1, 0)) := (D_cur.disc.extMap_eq (x₀, ⟨0, mem_closedBall_self zero_le_one⟩)).symm
    have hnorm_lt : ‖x'.1 - x₀.1‖ < δ_inj := by
      have h1 : ‖x'.1 - x₀.1‖ < δ / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hp_in_box.1
      linarith
    have hv_inj : ‖v₀‖ < ε_inj := hv₀_lt.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
    exact hinj_loc x' x₀ v₀ 0 hnorm_lt hv_inj (by simpa using hε_inj_pos) (Or.inr hv₀_ne) hEq_ext
  -- Therefore `D_next.disc.core x' = D_cur.disc.core y'` is NOT in `range S.Δ0.core ∪ range S.M0.core` AND NOT in `r₂`!
  have hDnext_y'_eq : D_next.disc.core y' = D_cur.disc.core y' := by
    rw [hDnext_core y', show φ y'.1 = 0 from by simp [φ, hχ_zero y'.1 hy'_not_ball]]
    exact D_cur.disc.extMap_eq (y', ⟨0, mem_closedBall_self zero_le_one⟩)
  have hx'_not_dual : D_next.disc.core x' ∉ range S.Δ0.disc.core ∪ range S.M0.disc.core := by
    rw [hx'y'_eq, hDnext_y'_eq]
    rintro (⟨w, hw⟩ | ⟨w, hw⟩)
    · have hmem : y'.1 ∈ Metric.ball y₀.1 ry := Metric.ball_subset_ball (by linarith) hp_in_box.2
      exact (hry_sub hmem).2 (Or.inl ⟨⟨(y', w), Or.inl hw.symm, rfl⟩, fun h => hy'_ne_y0 (Subtype.ext h)⟩)
    · have hmem : y'.1 ∈ Metric.ball y₀.1 ry := Metric.ball_subset_ball (by linarith) hp_in_box.2
      exact (hry_sub hmem).2 (Or.inl ⟨⟨(y', w), Or.inr hw.symm, rfl⟩, fun h => hy'_ne_y0 (Subtype.ext h)⟩)
  have hx'_not_r2 : D_next.disc.core x' ∉ T6.Φ '' surf.image := by
    rw [hx'y'_eq, hDnext_y'_eq]
    intro hr2
    exact (hry_sub (Metric.ball_subset_ball (by linarith) hp_in_box.2)).2 (Or.inr ⟨y', hr2, rfl⟩)
  -- Exact classification of `DP(D_next) = DP_other ∪ {(x', y'), (y', x')}` by finite cardinality!
  let DP_c : Set (ClosedD2 × ClosedD2) := {p | p.1 ≠ p.2 ∧ D_cur.disc.core p.1 = D_cur.disc.core p.2}
  let DP_n : Set (ClosedD2 × ClosedD2) := {p | p.1 ≠ p.2 ∧ D_next.disc.core p.1 = D_next.disc.core p.2}
  let DP_other : Set (ClosedD2 × ClosedD2) := DP_c \ {(x₀, y₀), (y₀, x₀)}
  have hDPo_sub_n : DP_other ⊆ DP_n := by
    rintro ⟨a, b⟩ ⟨⟨hab, hEq⟩, hnot⟩
    have ha_ne : a ≠ x₀ := by
      intro h; subst h
      by_cases hb : b = y₀
      · exact hnot (Or.inl (Prod.ext rfl hb))
      · exact hD_nt a b y₀ hab hx₀y₀_ne hb hEq hx₀y₀_eq
    have hb_ne : b ≠ x₀ := by
      intro h; subst h
      by_cases ha : a = y₀
      · exact hnot (Or.inr (Prod.ext ha rfl))
      · exact hD_nt b a y₀ hab.symm hx₀y₀_ne ha hEq.symm hx₀y₀_eq
    have ha_out : a.1 ∉ Metric.ball x₀.1 δ := fun hm =>
      (hrx_sub (Metric.ball_subset_ball (by linarith) hm)).2
        (Or.inl ⟨⟨(a, b), ⟨hab, hEq⟩, rfl⟩, fun h => ha_ne (Subtype.ext h)⟩)
    have hb_out : b.1 ∉ Metric.ball x₀.1 δ := fun hm =>
      (hrx_sub (Metric.ball_subset_ball (by linarith) hm)).2
        (Or.inl ⟨⟨(b, a), ⟨hab.symm, hEq.symm⟩, rfl⟩, fun h => hb_ne (Subtype.ext h)⟩)
    refine ⟨hab, ?_⟩
    rw [hDnext_core a, hDnext_core b, show φ a.1 = 0 from by simp [φ, hχ_zero a.1 ha_out],
      show φ b.1 = 0 from by simp [φ, hχ_zero b.1 hb_out],
      D_cur.disc.extMap_eq (a, ⟨0, mem_closedBall_self zero_le_one⟩),
      D_cur.disc.extMap_eq (b, ⟨0, mem_closedBall_self zero_le_one⟩)]
    exact hEq
  have hDPo_core_eq : ∀ p ∈ DP_other, D_next.disc.core p.1 = D_cur.disc.core p.1 := by
    rintro ⟨a, b⟩ ⟨⟨hab, hEq⟩, hnot⟩
    have ha_ne : a ≠ x₀ := by
      intro h; subst h
      by_cases hb : b = y₀
      · exact hnot (Or.inl (Prod.ext rfl hb))
      · exact hD_nt a b y₀ hab hx₀y₀_ne hb hEq hx₀y₀_eq
    have ha_out : a.1 ∉ Metric.ball x₀.1 δ := fun hm =>
      (hrx_sub (Metric.ball_subset_ball (by linarith) hm)).2
        (Or.inl ⟨⟨(a, b), ⟨hab, hEq⟩, rfl⟩, fun h => ha_ne (Subtype.ext h)⟩)
    rw [hDnext_core a, show φ a.1 = 0 from by simp [φ, hχ_zero a.1 ha_out]]
    exact D_cur.disc.extMap_eq (a, ⟨0, mem_closedBall_self zero_le_one⟩)
  have hxy'_not_o : (x', y') ∉ DP_other := by
    rintro ⟨⟨_, hEq⟩, hnot⟩
    have hx'_out : x'.1 ∉ Metric.ball x₀.1 δ := by
      have hx'_ne : x' ≠ x₀ := by
        intro h; subst h
        exact hy'_ne_y0 (by by_contra hne; exact hD_nt x' y' y₀ hx'y'_ne hx₀y₀_ne hne hEq hx₀y₀_eq)
      exact fun hm => (hrx_sub (Metric.ball_subset_ball (by linarith) hm)).2
        (Or.inl ⟨⟨(x', y'), ⟨hx'y'_ne, hEq⟩, rfl⟩, fun h => hx'_ne (Subtype.ext h)⟩)
    exact hx'_out (Metric.ball_subset_ball (by linarith) hp_in_box.1)
  have hyx'_not_o : (y', x') ∉ DP_other := by
    rintro ⟨⟨_, hEq⟩, hnot⟩
    exact hxy'_not_o ⟨⟨hx'y'_ne, hEq.symm⟩, fun h => by
      rcases h with h1 | h2
      · exact hnot (Or.inr (Prod.ext (Prod.mk.inj h1).2 (Prod.mk.inj h1).1))
      · exact hnot (Or.inl (Prod.ext (Prod.mk.inj h2).2 (Prod.mk.inj h2).1))⟩
  have hDPn_eq : DP_n = DP_other ∪ {(x', y'), (y', x')} := by
    have hsub_n : DP_other ∪ {(x', y'), (y', x')} ⊆ DP_n :=
      union_subset hDPo_sub_n (by rintro p (rfl | rfl); exact ⟨hx'y'_ne, hx'y'_eq⟩; exact ⟨hx'y'_ne.symm, hx'y'_eq.symm⟩)
    have hfin_o : DP_other.Finite := hDP_fin.subset diff_subset
    have hfin_u : (DP_other ∪ {(x', y'), (y', x')}).Finite :=
      hfin_o.union ((finite_singleton _).union (finite_singleton _))
    have hcard_eq : hfin_u.toFinset.card = hDnext_dp_fin.toFinset.card := by
      have hcard_c : hDP_fin.toFinset.card = hDnext_dp_fin.toFinset.card := by
        have h1 := Fintype.card_congr e_self
        rwa [← Set.Finite.card_toFinset hDP_fin, ← Set.Finite.card_toFinset hDnext_dp_fin] at h1
      rw [← hcard_c]
      have hpair_sub : ({(x₀, y₀), (y₀, x₀)} : Finset (ClosedD2 × ClosedD2)) ⊆ hDP_fin.toFinset := by
        intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton, Set.Finite.mem_toFinset] at hp ⊢
        rcases hp with rfl | rfl; exact ⟨hx₀y₀_ne, hx₀y₀_eq⟩; exact ⟨hx₀y₀_ne.symm, hx₀y₀_eq.symm⟩
      have hpair_ne : (x₀, y₀) ≠ (y₀, x₀) := fun h => hx₀y₀_ne (Prod.mk.inj h).1
      have hpair'_ne : (x', y') ≠ (y', x') := fun h => hx'y'_ne (Prod.mk.inj h).1
      have hto_o : hfin_o.toFinset = hDP_fin.toFinset \ {(x₀, y₀), (y₀, x₀)} := by
        ext p; simp [DP_other]
      have hto_u : hfin_u.toFinset = insert (x', y') (insert (y', x') hfin_o.toFinset) := by
        ext p; simp; tauto
      rw [hto_u, Finset.card_insert_of_notMem (by simp [hpair'_ne, hxy'_not_o]),
        Finset.card_insert_of_notMem (by simp [hyx'_not_o]), hto_o,
        Finset.card_sdiff hpair_sub, Finset.card_pair hpair_ne]
      have hge2 : 2 ≤ hDP_fin.toFinset.card := by
        have := Finset.card_le_card hpair_sub; rwa [Finset.card_pair hpair_ne] at this
      omega
    have hfs_eq : hfin_u.toFinset = hDnext_dp_fin.toFinset :=
      Finset.eq_of_subset_of_card_le (fun p hp => hDnext_dp_fin.mem_toFinset.mpr (hsub_n (hfin_u.mem_toFinset.mp hp))) hcard_eq.ge
    ext p; rw [← hDnext_dp_fin.mem_toFinset, ← hfs_eq, hfin_u.mem_toFinset]
  -- Deduce `hDnext_dp_disj_r2` and strict drop of `badDP`!
  have hDnext_dp_disj_r2 : ∀ x y : ClosedD2, x ≠ y → D_next.disc.core x = D_next.disc.core y →
      D_next.disc.core x ∉ T6.Φ '' surf.image := by
    intro x y hne hEq
    have hmem : (x, y) ∈ DP_other ∪ {(x', y'), (y', x')} := hDPn_eq ▸ ⟨hne, hEq⟩
    rcases hmem with ho | (h1 | h2)
    · rw [hDnext_core_eq := hDPo_core_eq (x, y) ho]
      exact hD_dp_disj_r2 x y ho.1.1 ho.1.2
    · cases h1; exact hx'_not_r2
    · cases h2; rw [hEq]; exact hx'_not_r2
  let Bad_c : Set (ClosedD2 × ClosedD2) :=
    {p | p.1 ≠ p.2 ∧ D_cur.disc.core p.1 = D_cur.disc.core p.2 ∧
      D_cur.disc.core p.1 ∈ range S.Δ0.disc.core ∪ range S.M0.disc.core}
  let Bad_n : Set (ClosedD2 × ClosedD2) :=
    {p | p.1 ≠ p.2 ∧ D_next.disc.core p.1 = D_next.disc.core p.2 ∧
      D_next.disc.core p.1 ∈ range S.Δ0.disc.core ∪ range S.M0.disc.core}
  have hBadc_fin : Bad_c.Finite := hDP_fin.subset fun p hp => ⟨hp.1, hp.2.1⟩
  have hBadn_fin : Bad_n.Finite := hDnext_dp_fin.subset fun p hp => ⟨hp.1, hp.2.1⟩
  have hBadn_ssub : hBadn_fin.toFinset ⊂ hBadc_fin.toFinset := by
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨(x₀, y₀), hBadc_fin.mem_toFinset.mpr ⟨hx₀y₀_ne, hx₀y₀_eq, hx₀_bad⟩, ?_⟩
      rw [hBadn_fin.mem_toFinset]
      intro hmem
      have h1 : (x₀, y₀) ∈ DP_other ∪ {(x', y'), (y', x')} := hDPn_eq ▸ ⟨hmem.1, hmem.2.1⟩
      rcases h1 with ho | (h1 | h2)
      · exact ho.2 (Or.inl rfl)
      · exact hy'_ne_y0 (Prod.mk.inj h1).2.symm
      · exact hx'_not_dual (by rw [← (Prod.mk.inj h2).2, ← hmem.2.1]; exact hmem.2.2)
    · intro p hp
      have hpm := hBadn_fin.mem_toFinset.mp hp
      have h1 : p ∈ DP_other ∪ {(x', y'), (y', x')} := hDPn_eq ▸ ⟨hpm.1, hpm.2.1⟩
      rcases h1 with ho | (rfl | rfl)
      · rw [hBadc_fin.mem_toFinset]
        exact ⟨ho.1.1, ho.1.2, hDPo_core_eq p ho ▸ hpm.2.2⟩
      · exact False.elim (hx'_not_dual hpm.2.2)
      · exact False.elim (hx'_not_dual (hpm.2.1 ▸ hpm.2.2))
  refine ⟨D_next, hDraw_rng, hDraw_open, hDnext_germ, hDnext_dp_open, hDnext_self_sign, hDnext_nt,
    hDnext_signSum,
    disjoint_left.mpr (fun _ ⟨u, rfl⟩ hK => hDnext_av u (Or.inl (Or.inl hK))),
    disjoint_left.mpr (fun _ ⟨u, rfl⟩ hb => hDnext_av u (Or.inl (Or.inr hb))),
    disjoint_left.mpr (fun _ ⟨u, rfl⟩ hZ => hDnext_av u (Or.inr hZ)),
    hDnext_r2_iff, hDnext_r2_loc, hDnext_tr_Δ, hDnext_tr_M, hDnext_dp_disj_r2,
    hBadc_fin, hBadn_fin, Finset.card_lt_card hBadn_ssub⟩

set_option maxHeartbeats 3200000 in
/-- **Sign-Preserving Relative Genericity of `C` Against `S : P1BStep3Stage2DualSphere`**:
Given generic `C : SmoothCap4D b_C` whose hits on `T6.Φ '' (dec.r₂ i₁).surface.image` ALREADY lie
inside `S.F_patch.core '' (OpenD2 \ {S.x_end})` (simple and transverse, finite), with `range b_C.map`
disjoint from `S.closedCarrier` and `range C.disc.core` disjoint from compact `K_keep`, produces a
small normal-bundle perturbation `C' : SmoothCap4D b_C` inside `range C.disc.framing` such that:
- `discSelfInterSignSum P.orient C'.disc = discSelfInterSignSum P.orient C.disc`,
- exact `𝓝ˢ attachingCircle` germ preservation (`C'.extMap =ᶠ C.extMap`),
- `P1BStep2GenericCap P.orient C'` and `P1BStep2GoodSurfaceHits P.orient C' (dec.r₂ i₁).surface T6.Φ`,
- `Disjoint (range C'.disc.core) K_keep`, `Disjoint (range C'.disc.core) (p1bStep3_bdyCore S.b_m)`,
  `∀ u, C'.disc.core u ≠ discCoreMap4D S.F_patch S.x_end`,
- `C'.disc.core` is **transverse & triple-free** with `S.Δ0.disc.core`, `S.M0.disc.core`, and `S.F_patch.core`
  (and avoids `selfDP(S.Δ0)`),
- AND there is a **sign-preserving bijection** `e_F : (C ∩ S.F_patch) ≃ (C' ∩ S.F_patch)` (whose image
  equals ALL hits of `C'` on `T6.Φ '' (dec.r₂ i₁).surface.image`)! -/
theorem p1bStep3_make_cap_generic_rel_stage2Dual
    {k : OG.κ} {T6 : P1BDirectRerootedSixLevel D H5.U k}
    {dec : SixLevelTowerDecomp T6.tower} {i₁ : dec.r₁.Outlet}
    (S : P1BStep3Stage2DualSphere T6 dec i₁)
    {b_C : FramedDiskBoundary M OG.obstacleWExt} (C : SmoothCap4D b_C)
    (hGen : P1BStep2GenericCap P.orient C)
    (hGood : P1BStep2GoodSurfaceHits P.orient C (dec.r₂ i₁).surface T6.Φ)
    (hHits_on_F : ∀ u : ClosedD2, C.disc.core u ∈ T6.Φ '' (dec.r₂ i₁).surface.image →
      ∃ x : ClosedD2, x.1 ∈ OpenD2 ∧ x.1 ≠ S.x_end ∧ C.disc.core u = S.F_patch.core x)
    {U_room K_keep : Set M}
    (hUroom_open : IsOpen U_room)
    (hC_open_U : C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_room)
    (hKkeep_cpt : IsCompact K_keep)
    (hC_disj_Kkeep : Disjoint (range C.disc.core) K_keep)
    (hbC_disj_S : Disjoint (range b_C.map) S.closedCarrier)
    (hbC_disj_r2 : Disjoint (range b_C.map) (T6.Φ '' (dec.r₂ i₁).surface.image)) :
    ∃ (C' : SmoothCap4D b_C)
      (e_F : {p : ClosedD2 × ClosedD2 | C.disc.core p.1 = S.F_patch.core p.2} ≃
             {p : ClosedD2 × ClosedD2 | C'.disc.core p.1 = S.F_patch.core p.2}),
      C'.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_room ∧
      range C'.disc.core ⊆ U_room ∪ range b_C.map ∧
      range C'.disc.framing ⊆ range C.disc.framing ∧
      ((C'.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
        (C.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
      P1BStep2GenericCap P.orient C' ∧
      discSelfInterSignSum P.orient C'.disc = discSelfInterSignSum P.orient C.disc ∧
      Disjoint (range C'.disc.core) K_keep ∧
      Disjoint (range C'.disc.core) (p1bStep3_bdyCore S.b_m) ∧
      (∀ u : ClosedD2, C'.disc.core u ≠ discCoreMap4D S.F_patch S.x_end) ∧
      (∀ u : ClosedD2, C'.disc.core u ∈ T6.Φ '' (dec.r₂ i₁).surface.image →
        ∃ x : ClosedD2, x.1 ∈ OpenD2 ∧ x.1 ≠ S.x_end ∧ C'.disc.core u = S.F_patch.core x) ∧
      P1BStep2GoodSurfaceHits P.orient C' (dec.r₂ i₁).surface T6.Φ ∧
      (∀ p, manifoldTransverseSign4D P.orient (discCoreMap4D C'.disc) (discCoreMap4D S.F_patch) (e_F p).1.1.1 (e_F p).1.2.1 =
            manifoldTransverseSign4D P.orient (discCoreMap4D C.disc) (discCoreMap4D S.F_patch) p.1.1.1 p.1.2.1) ∧
      (∀ x y : ClosedD2, C'.disc.core x = S.Δ0.disc.core y →
        manifoldTransverseSign4D P.orient (discCoreMap4D C'.disc) (discCoreMap4D S.Δ0.disc) x.1 y.1 ≠ 0) ∧
      (∀ x y : ClosedD2, C'.disc.core x = S.M0.disc.core y →
        manifoldTransverseSign4D P.orient (discCoreMap4D C'.disc) (discCoreMap4D S.M0.disc) x.1 y.1 ≠ 0) ∧
      (∀ x y : ClosedD2, C'.disc.core x = S.F_patch.core y →
        manifoldTransverseSign4D P.orient (discCoreMap4D C'.disc) (discCoreMap4D S.F_patch) x.1 y.1 ≠ 0) ∧
      (∀ x₁ x₂ y : ClosedD2, x₁ ≠ x₂ → C'.disc.core x₁ = C'.disc.core x₂ → C'.disc.core x₁ ≠ S.Δ0.disc.core y) ∧
      (∀ x₁ x₂ y : ClosedD2, x₁ ≠ x₂ → C'.disc.core x₁ = C'.disc.core x₂ → C'.disc.core x₁ ≠ S.M0.disc.core y) ∧
      (∀ x₁ x₂ y : ClosedD2, x₁ ≠ x₂ → C'.disc.core x₁ = C'.disc.core x₂ → C'.disc.core x₁ ≠ S.F_patch.core y) ∧
      (∀ x y₁ y₂ : ClosedD2, y₁ ≠ y₂ → S.Δ0.disc.core y₁ = S.Δ0.disc.core y₂ → C'.disc.core x ≠ S.Δ0.disc.core y₁) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc2) 1)
  have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    (((isCompact_sphere (0 : Euc2) 1).isClosed.preimage (continuous_subtype_val.comp continuous_fst) :
      IsClosed attachingRegion).isCompact)
  have horient_loc := P.orient.chartSign_locallyConstant
  let surf := (dec.r₂ i₁).surface
  have hImg_sub : surf.image ⊆ T6.W := sub1BC04C1A_r2_sub_W T6 dec i₁
  have hr2_cpt : IsCompact (T6.Φ '' surf.image) :=
    surf.compact_image.image_of_continuousOn (T6.smooth.continuousOn.mono hImg_sub)
  have hF_core_inj : Injective S.F_patch.core := fun a b h => (Prod.mk.inj (S.F_inj h)).1
  have hF_core_sub_r2 : range S.F_patch.core ⊆ T6.Φ '' surf.image := by
    rintro _ ⟨x, rfl⟩; rw [(S.z_props x).2]; have hz := (S.z_props x).1
    exact mem_image_of_mem _ (mem_image_of_mem _
      ((surf.sites.planeInclusion_mem_surface_iff (sub1BC04C1A_rem34_sub_chart surf.sites hz.2)).mpr
        (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp hz.1).le)))
  have hr2_base : T6.Φ '' surf.image ⊆ T6.baseCarrier := by
    have h1 : surf.image ⊆ T6.tower.support := fun x hx => by
      rw [dec.eq₁]; exact Tower.child_subset dec.h₁ i₁
        ((p1bStep3_h1_support_eq_r2_union_h2 dec i₁).symm.subset (Or.inl hx))
    exact (image_mono (h1.trans subset_union_left)).trans subset_union_left
  obtain ⟨s_F, hsF_pm, hTransfer⟩ := p1bStep3_stage2Dual_zPatch_signTransfer S
  have hsF_ne : s_F ≠ 0 := by rcases hsF_pm with rfl | rfl <;> norm_num
  -- Self-transversality in sign form on `C`:
  have hC_self_sign : ∀ x y : ClosedD2, x ≠ y → C.disc.core x = C.disc.core y →
      manifoldTransverseSign4D P.orient (discCoreMap4D C.disc) (discCoreMap4D C.disc) x.1 y.1 ≠ 0 := by
    intro x y hne hEq
    have hEq' : discCoreMap4D C.disc x.1 = discCoreMap4D C.disc y.1 := by
      rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hEq
    exact (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hEq').mpr
      (hGen.transverse x.1 x.2 y.1 y.2 (fun h => hne (Subtype.ext h)) hEq')
  have hC_dp_open' : ∀ x y : ClosedD2, x ≠ y → C.disc.core x = C.disc.core y → ‖x.1‖ < 1 ∧ ‖y.1‖ < 1 := by
    intro x y hne hEq
    have hEq' : discCoreMap4D C.disc x.1 = discCoreMap4D C.disc y.1 := by
      rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hEq
    exact hGen.dp_open x.1 x.2 y.1 y.2 (fun h => hne (Subtype.ext h)) hEq'
  -- Step 1: Identify the compact subset `K_bad ⊆ OpenD2` where `C.core` meets `Δ0 ∪ M0 ∪ b_m.core`.
  -- Note `K_bad` is disjoint from `{u | C.core u ∈ T6.Φ '' surf.image}` (because `Δ0, b_m` avoid `T6.baseCarrier`
  -- and `M0` only hits `T6.baseCarrier` at `F_patch x_end`, which `C` avoids!).
  let S_dualCore : Set M := range S.Δ0.disc.core ∪ range S.M0.disc.core ∪ p1bStep3_bdyCore S.b_m
  have hSdc_cpt : IsCompact S_dualCore :=
    ((isCompact_range S.Δ0.disc.core.continuous).union (isCompact_range S.M0.disc.core.continuous)).union
      (p1bStep3_bdyCore_compact S.b_m)
  have hSdc_sub_cl : S_dualCore ⊆ S.closedCarrier :=
    union_subset (union_subset
      (S.Δ0.disc.range_core_subset.trans (subset_union_left.trans (subset_union_left.trans subset_union_left)))
      (S.M0.disc.range_core_subset.trans (subset_union_right.trans (subset_union_left.trans subset_union_left))))
      ((p1bStep3_bdyCore_subset_range S.b_m).trans
        (S.V_seam_bdy.trans (subset_closure.trans (subset_union_right.trans subset_union_left))))
  let K_bad : Set Euc2 := {u : Euc2 | u ∈ ClosedD2 ∧ discCoreMap4D C.disc u ∈ S_dualCore}
  have hKbad_cpt : IsCompact K_bad :=
    (isCompact_closedBall (0 : Euc2) 1).of_isClosed_subset
      ((isClosed_closedBall (x := (0 : Euc2)) (r := 1)).inter
        (hSdc_cpt.isClosed.preimage (C.disc.contMDiff_extMap.continuous.comp
          (continuous_euc2ProdToEuc4.comp (continuous_id.prodMk continuous_const)))))
      (fun _ h => h.1)
  have hKbad_open : K_bad ⊆ OpenD2 := by
    intro u ⟨huD, huS⟩
    by_contra hnot
    have hu1 : ‖u‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp huD) (not_lt.mp fun h => hnot (mem_ball_zero_iff.mpr h))
    let q : attachingRegion := ⟨(⟨u, huD⟩, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hu1⟩
    have hbq : discCoreMap4D C.disc u = b_C.map q :=
      (discCoreMap4D_eq_core C.disc ⟨u, huD⟩).trans (C.disc.agrees_boundary q)
    exact disjoint_left.mp hbC_disj_S ⟨q, hbq.symm⟩ (hSdc_sub_cl huS)
  -- `K_bad` is disjoint from `Y_r2 := {u ∈ ClosedD2 | C.core u ∈ T6.Φ '' surf.image}`!
  let Y_r2 : Set Euc2 := (fun u : ClosedD2 => u.1) '' {u : ClosedD2 | C.disc.core u ∈ T6.Φ '' surf.image}
  have hYr2_fin : Y_r2.Finite := hGood.1.image _
  have hKbad_disj_Yr2 : Disjoint K_bad Y_r2 := by
    rw [disjoint_left]; rintro u ⟨huD, huS⟩ ⟨uC, huCr2, rfl⟩
    have hcore : C.disc.core uC ∈ S_dualCore := (discCoreMap4D_eq_core C.disc uC) ▸ huS
    obtain ⟨x, hxO, hxne, hxEq⟩ := hHits_on_F uC huCr2
    rcases hcore with (⟨w, hwEq⟩ | ⟨w, hwEq⟩) | ⟨θ, hθEq⟩
    · exact disjoint_left.mp S.Δ_clV_disj_base (Or.inl (hwEq ▸ mem_range_self _)) (hr2_base huCr2)
    · exact hxne ((S.M_hit_uniq w x (hwEq.trans hxEq)).2).symm
    · exact disjoint_left.mp S.Δ_clV_disj_base
        (Or.inr (subset_closure (S.V_seam_bdy (hθEq ▸ mem_range_self _)))) (hr2_base huCr2)
  -- Pick `r₀ ∈ (0, 1)` and open `U_bad ⊆ ball 0 r₀ \ Y_r2` with `K_bad ⊆ U_bad` and compact `K_0 ⊆ U_bad`
  -- containing a neighborhood of `K_bad`, plus smooth cutoff `χ` = 1 on `K_0`, 0 outside `U_bad`.
  have hUout_open : IsOpen (OpenD2 \ Y_r2) := Metric.isOpen_ball.sdiff hYr2_fin.isClosed
  have hKbad_sub_Uout : K_bad ⊆ OpenD2 \ Y_r2 := fun u hu => ⟨hKbad_open hu, disjoint_left.mp hKbad_disj_Yr2 hu⟩
  obtain ⟨δ_k, hδk_pos, hδk_sub⟩ := hKbad_cpt.exists_cthickening_subset_open hUout_open hKbad_sub_Uout
  let K₀ : Set Euc2 := Metric.cthickening (δ_k / 2) K_bad
  have hK₀_cpt : IsCompact K₀ :=
    isCompact_iff_isClosed_bounded.mpr ⟨isClosed_cthickening, hKbad_cpt.isBounded.cthickening⟩
  have hK₀_sub : K₀ ⊆ Metric.thickening δ_k K_bad :=
    Metric.cthickening_subset_thickening' (by linarith) K_bad
  have hUbad_open : IsOpen (Metric.thickening δ_k K_bad) := Metric.isOpen_thickening
  have hUbad_sub_Uout : Metric.thickening δ_k K_bad ⊆ OpenD2 \ Y_r2 :=
    (Metric.thickening_subset_cthickening δ_k K_bad).trans hδk_sub
  -- Pick `r₀ ∈ (0, 1)` so `cthickening δ_k K_bad ⊆ closedBall 0 r₀`:
  have hcth_cpt : IsCompact (Metric.cthickening δ_k K_bad) :=
    isCompact_iff_isClosed_bounded.mpr ⟨isClosed_cthickening, hKbad_cpt.isBounded.cthickening⟩
  have hr₀_ex : ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ < 1 ∧ Metric.cthickening δ_k K_bad ⊆ Metric.closedBall (0 : Euc2) r₀ := by
    by_cases hne : (Metric.cthickening δ_k K_bad).Nonempty
    · obtain ⟨xm, hxm_in, hxm_max⟩ := hcth_cpt.exists_isMaxOn hne continuous_norm.continuousOn
      have hxm_lt : ‖xm‖ < 1 := mem_ball_zero_iff.mp (hδk_sub hxm_in).1
      refine ⟨max (1 / 2) ((1 + ‖xm‖) / 2), lt_of_lt_of_le (by norm_num) (le_max_left _ _),
        max_lt (by norm_num) (by linarith), fun u hu => mem_closedBall_zero_iff.mpr ?_⟩
      exact (hxm_max hu).trans ((by linarith : ‖xm‖ ≤ (1 + ‖xm‖) / 2).trans (le_max_right _ _))
    · refine ⟨1 / 2, by norm_num, by norm_num, fun u hu => False.elim (hne ⟨u, hu⟩)⟩
  obtain ⟨r₀, hr₀_pos, hr₀_lt1, hcth_r0⟩ := hr₀_ex
  obtain ⟨χ, hχ_cd, hχ_bnd, hχ_one, hχ_zero⟩ :=
    p1bStep3_exists_smooth_cutoff_euc2 hK₀_cpt hUbad_open hK₀_sub
  -- Bound `‖fderiv ℝ χ u‖` on compact `ClosedD2`:
  have hMχ_ex : ∃ Mχ : ℝ, 1 ≤ Mχ ∧ ∀ u ∈ ClosedD2, ‖fderiv ℝ χ u‖ ≤ Mχ := by
    have hcont : Continuous (fun u : Euc2 => ‖fderiv ℝ χ u‖) :=
      (hχ_cd.continuous_fderiv (by simp)).norm
    obtain ⟨um, -, hum_max⟩ := (isCompact_closedBall (0 : Euc2) 1).exists_isMaxOn
      ⟨0, mem_closedBall_self zero_le_one⟩ hcont.continuousOn
    exact ⟨max 1 ‖fderiv ℝ χ um‖, le_max_left _ _, fun u hu => (hum_max hu).trans (le_max_right _ _)⟩
  obtain ⟨Mχ, hMχ_ge1, hMχ_bd⟩ := hMχ_ex
  -- Step 2: Uniform stability & avoidance margins for `normalShearDisc C` with `φ u := χ u • c`:
  -- (a) Self-DP stability (`disc_pert_transverse_stability_self`)
  obtain ⟨_, ε_self, hε_self_pos, hstab_self⟩ :=
    disc_pert_transverse_stability_self P.orient horient_loc C.disc C.bij_fderiv hC_dp_open' hC_self_sign
  -- (b0) Triple-free margin for `normalShearDisc C`:
  obtain ⟨ε_nt, hε_nt_pos, hnt_spec⟩ := sub1BC04C1A_normalShear_tripleFree_margin C.disc (fun x y z hxy hxz hyz h1 h2 => by
    have h1' : discCoreMap4D C.disc x.1 = discCoreMap4D C.disc y.1 := by rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact h1
    have h2' : discCoreMap4D C.disc x.1 = discCoreMap4D C.disc z.1 := by rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact h2
    exact hGen.no_triple x.1 x.2 y.1 y.2 z.1 z.2 (fun h => hxy (Subtype.ext h)) (fun h => hxz (Subtype.ext h))
      (fun h => hyz (Subtype.ext h)) h1' h2')
  -- (b) Compact avoidance of `K_keep` on all of `ClosedD2`
  have hC_ext_cont : Continuous (fun p : ClosedD2 × Euc2 => C.disc.extMap (euc2ProdToEuc4 (p.1.1, p.2))) :=
    C.disc.contMDiff_extMap.continuous.comp (continuous_euc2ProdToEuc4.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
  have hε_Kkeep_ex : ∃ ε_K > 0, ∀ u : ClosedD2, ∀ v : Euc2, ‖v‖ < ε_K →
      C.disc.extMap (euc2ProdToEuc4 (u.1, v)) ∉ K_keep := by
    let U_pre : Set (ClosedD2 × Euc2) := (fun p : ClosedD2 × Euc2 => C.disc.extMap (euc2ProdToEuc4 (p.1.1, p.2))) ⁻¹' K_keepᶜ
    have hUpre_o : IsOpen U_pre := hKkeep_cpt.isClosed.isOpen_compl.preimage hC_ext_cont
    have hK0_cpt : IsCompact (univ ×ˢ ({0} : Set Euc2)) := isCompact_univ.prod isCompact_singleton
    have hK0_sub : (univ ×ˢ ({0} : Set Euc2) : Set (ClosedD2 × Euc2)) ⊆ U_pre := by
      rintro ⟨u, v⟩ ⟨-, hv⟩; have hv0 : v = 0 := hv; subst hv0
      change C.disc.extMap (euc2ProdToEuc4 (u.1, 0)) ∉ K_keep
      rw [C.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)]
      exact disjoint_left.mp hC_disj_Kkeep (mem_range_self u)
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := hK0_cpt.exists_thickening_subset_open hUpre_o hK0_sub
    exact ⟨δ, hδ_pos, fun u v hv => hδ_sub (Metric.mem_thickening_iff.mpr ⟨(u, 0), ⟨trivial, rfl⟩,
      by simp [Prod.dist_eq, dist_eq_norm, hv]⟩)⟩
  obtain ⟨ε_K, hεK_pos, hεK_spec⟩ := hε_Kkeep_ex
  -- (c) Outside `K₀` (i.e. on compact `ClosedD2 \ interior K₀`), `C.core` avoids `S_dualCore`, so small shifts avoid `S_dualCore`!
  have hKbad_intK0 : K_bad ⊆ interior K₀ :=
    (Metric.self_subset_thickening (half_pos hδk_pos) K_bad).trans
      (interior_maximal (Metric.thickening_subset_cthickening _ _) Metric.isOpen_thickening)
  have hε_outS_ex : ∃ ε_S > 0, ∀ u : ClosedD2, u.1 ∉ interior K₀ → ∀ v : Euc2, ‖v‖ < ε_S →
      C.disc.extMap (euc2ProdToEuc4 (u.1, v)) ∉ S_dualCore := by
    let K_out : Set ClosedD2 := {u : ClosedD2 | u.1 ∉ interior K₀}
    have hKout_cpt : IsCompact K_out := (isOpen_interior.preimage continuous_subtype_val).isClosed_compl.isCompact
    let U_pre : Set (ClosedD2 × Euc2) := (fun p : ClosedD2 × Euc2 => C.disc.extMap (euc2ProdToEuc4 (p.1.1, p.2))) ⁻¹' S_dualCoreᶜ
    have hUpre_o : IsOpen U_pre := hSdc_cpt.isClosed.isOpen_compl.preimage hC_ext_cont
    have hsub : K_out ×ˢ ({0} : Set Euc2) ⊆ U_pre := by
      rintro ⟨u, v⟩ ⟨huo, hv⟩; have hv0 : v = 0 := hv; subst hv0
      change discCoreMap4D C.disc u.1 ∉ S_dualCore
      intro hmem; exact huo (hKbad_intK0 ⟨u.2, hmem⟩)
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := (hKout_cpt.prod isCompact_singleton).exists_thickening_subset_open hUpre_o hsub
    exact ⟨δ, hδ_pos, fun u huo v hv => hδ_sub (Metric.mem_thickening_iff.mpr ⟨(u, 0), ⟨huo, rfl⟩,
      by simp [Prod.dist_eq, dist_eq_norm, hv]⟩)⟩
  obtain ⟨ε_S, hεS_pos, hεS_spec⟩ := hε_outS_ex
  -- (d) On compact `cthickening δ_k K_bad` (disjoint from `Y_r2`), `C.core` avoids `T6.Φ '' surf.image`, so small shifts avoid `T6.Φ '' surf.image`!
  have hε_r2_ex : ∃ ε_r2 > 0, ∀ u : ClosedD2, u.1 ∈ Metric.cthickening δ_k K_bad → ∀ v : Euc2, ‖v‖ < ε_r2 →
      C.disc.extMap (euc2ProdToEuc4 (u.1, v)) ∉ T6.Φ '' surf.image := by
    let K_in : Set ClosedD2 := {u : ClosedD2 | u.1 ∈ Metric.cthickening δ_k K_bad}
    have hKin_cpt : IsCompact K_in := (isClosed_cthickening.preimage continuous_subtype_val).isCompact
    let U_pre : Set (ClosedD2 × Euc2) := (fun p : ClosedD2 × Euc2 => C.disc.extMap (euc2ProdToEuc4 (p.1.1, p.2))) ⁻¹' (T6.Φ '' surf.image)ᶜ
    have hUpre_o : IsOpen U_pre := hr2_cpt.isClosed.isOpen_compl.preimage hC_ext_cont
    have hsub : K_in ×ˢ ({0} : Set Euc2) ⊆ U_pre := by
      rintro ⟨u, v⟩ ⟨hui, hv⟩; have hv0 : v = 0 := hv; subst hv0
      change C.disc.extMap (euc2ProdToEuc4 (u.1, 0)) ∉ T6.Φ '' surf.image
      rw [C.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)]
      intro hr2; exact (hδk_sub hui).2 ⟨u, hr2, rfl⟩
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := (hKin_cpt.prod isCompact_singleton).exists_thickening_subset_open hUpre_o hsub
    exact ⟨δ, hδ_pos, fun u hui v hv => hδ_sub (Metric.mem_thickening_iff.mpr ⟨(u, 0), ⟨hui, rfl⟩,
      by simp [Prod.dist_eq, dist_eq_norm, hv]⟩)⟩
  obtain ⟨ε_r2, hεr2_pos, hεr2_spec⟩ := hε_r2_ex
  -- Step 3: Call `exists_small_normal_shift_transverse_and_avoiding` on `K₀` against
  -- `surf 0 = Δ0.core`, `surf 1 = M0.core`, `surf 2 = 1D curve S.b_m.core`, and finite `Z_obs = selfDP(Δ0) ∪ {F x_end}`!
  let Z_obs : Set M := (S.Δ0.disc.core '' (Prod.fst '' {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ S.Δ0.disc.core p.1 = S.Δ0.disc.core p.2})) ∪
    {discCoreMap4D S.F_patch S.x_end}
  have hZobs_fin : Z_obs.Finite := ((S.Δ_fin.image Prod.fst).image S.Δ0.disc.core).union (finite_singleton _)
  let γ_bm : Euc2 → M := fun t => S.M0.disc.extMap (euc2ProdToEuc4 (rotAngle2D (t 0) torusBaseE0, 0))
  have hγbm_sm : ContMDiffOn (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ γ_bm univ :=
    (S.M0.disc.contMDiff_extMap.comp (contDiff_euc2ProdToEuc4.comp
      ((contDiff_rotAngle2D.comp ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.prodMk contDiff_const)).prodMk contDiff_const)).contMDiff).contMDiffOn
  have hγbm_1d : ∀ t : Euc2, γ_bm t = γ_bm (WithLp.toLp 2 ![t 0, 0]) := fun t => by simp [γ_bm]
  have hγbm_cov : p1bStep3_bdyCore S.b_m ⊆ range γ_bm := by
    rintro _ ⟨θ, rfl⟩
    let z : ℂ := ⟨θ.1 0, θ.1 1⟩
    have hzn : ‖z‖ = 1 := by
      have h1 := EuclideanSpace.norm_sq_eq θ.1
      rw [Fin.sum_univ_two, mem_sphere_zero_iff_norm.mp θ.2] at h1
      simp only [Real.norm_eq_abs, sq_abs] at h1
      have h2 : ‖z‖ ^ 2 = (θ.1 0) ^ 2 + (θ.1 1) ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; simp [z, sq]
      nlinarith [norm_nonneg z]
    have hθ_eq : rotAngle2D z.arg torusBaseE0 = θ.1 := by
      ext i; fin_cases i
      · simpa [rotAngle2D, torusBaseE0, z, hzn] using Complex.cos_arg (show z ≠ 0 by intro h; rw [h, norm_zero] at hzn; norm_num at hzn)
      · simpa [rotAngle2D, torusBaseE0, z, hzn] using Complex.sin_arg z
    refine ⟨WithLp.toLp 2 ![z.arg, 0], ?_⟩
    change S.M0.disc.extMap (euc2ProdToEuc4 (rotAngle2D z.arg torusBaseE0, 0)) = _
    rw [hθ_eq]
    exact (S.M0.disc.extMap_eq (boundaryS1ToD2 θ, ⟨0, mem_closedBall_self zero_le_one⟩)).trans
      (S.M0.disc.agrees_boundary ⟨(boundaryS1ToD2 θ, ⟨0, mem_closedBall_self zero_le_one⟩), θ.2⟩)
  let surfs : Fin 3 → Euc2 → M := ![discCoreMap4D S.Δ0.disc, discCoreMap4D S.M0.disc, γ_bm]
  let Vs : Fin 3 → Set Euc2 := fun _ => univ
  have hsurfs_sm : ∀ j : Fin 3, ContMDiffOn (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (surfs j) (Vs j) := fun j => by
    fin_cases j
    · exact (S.Δ0.disc.contMDiff_extMap.comp (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contMDiff).contMDiffOn
    · exact (S.M0.disc.contMDiff_extMap.comp (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contMDiff).contMDiffOn
    · exact hγbm_sm
  let η : ℝ := min (1 / 4) (min (min (ε_self / (2 * Mχ)) ε_nt) (min ε_K (min ε_S ε_r2)))
  have hη_pos : 0 < η := lt_min (by norm_num) (lt_min (lt_min (by positivity) hε_nt_pos) (lt_min hεK_pos (lt_min hεS_pos hεr2_pos)))
  have hK₀_D2 : K₀ ⊆ ClosedD2 := fun u hu => ball_subset_closedBall (hUbad_sub_Uout (hK₀_sub hu)).1
  obtain ⟨c, hc_lt, hc_tr, hc_Z⟩ :=
    exists_small_normal_shift_transverse_and_avoiding C.disc.contMDiff_extMap hK₀_cpt
      (fun u hu => C.bij_fderiv (⟨u, hK₀_D2 hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩))
      (fun _ => isOpen_univ) hsurfs_sm hZobs_fin hη_pos
  -- Build `D₁ := normalShearDisc C.disc` with `φ u := χ u • c`:
  let φ : Euc2 → Euc2 := fun u => χ u • c
  have hφ_cd : ContDiff ℝ ∞ φ := hχ_cd.smul contDiff_const
  have hφ_supp : ∀ u : Euc2, r₀ < ‖u‖ → φ u = 0 := fun u hu => by
    have hnot : u ∉ Metric.thickening δ_k K_bad := fun hm =>
      not_le.mpr hu (mem_closedBall_zero_iff.mp (hcth_r0 (Metric.thickening_subset_cthickening δ_k K_bad hm)))
    simp [φ, hχ_zero u hnot]
  have hφ_norm : ∀ u : Euc2, ‖φ u‖ ≤ 1 / 4 := fun u => by
    rw [show φ u = χ u • c from rfl, norm_smul, Real.norm_of_nonneg (hχ_bnd u).1]
    have hc14 : ‖c‖ < 1 / 4 := hc_lt.trans_le (min_le_left _ _)
    nlinarith [(hχ_bnd u).2, norm_nonneg c]
  have hφ_c1 : ∀ u ∈ ClosedD2, ‖φ u‖ < ε_self ∧ ‖fderiv ℝ φ u‖ < ε_self := fun u hu => by
    have hc_s : ‖c‖ < ε_self / (2 * Mχ) := hc_lt.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
    constructor
    · rw [show φ u = χ u • c from rfl, norm_smul, Real.norm_of_nonneg (hχ_bnd u).1]
      have h1 : ε_self / (2 * Mχ) ≤ ε_self := by rw [div_le_iff₀ (by positivity)]; nlinarith
      nlinarith [(hχ_bnd u).2, norm_nonneg c]
    · have hfd : fderiv ℝ φ u = (fderiv ℝ χ u).smulRight c :=
        ((hχ_cd.differentiable (by simp) u).hasFDerivAt.smul_const c).fderiv
      rw [hfd, ContinuousLinearMap.norm_smulRight_apply]
      have hbd := hMχ_bd u hu
      have h2 : Mχ * (ε_self / (2 * Mχ)) = ε_self / 2 := by field_simp [(by linarith : Mχ ≠ 0)]
      nlinarith [norm_nonneg (fderiv ℝ χ u), norm_nonneg c, mul_lt_mul_of_pos_left hc_s (by linarith : (0 : ℝ) < Mχ)]
  let D₁ : CInfFramedDisc b_C := normalShearDisc C.disc hr₀_pos hr₀_lt1 φ hφ_cd hφ_supp hφ_norm C.bij_fderiv
  have hD₁_bij := normalShearDisc_bijective_fderiv C.disc hr₀_pos hr₀_lt1 φ hφ_cd hφ_supp hφ_norm C.bij_fderiv
  have hD₁_rng := normalShearDisc_range_subset C.disc hr₀_pos hr₀_lt1 φ hφ_cd hφ_supp hφ_norm C.bij_fderiv
  have hD₁_int := normalShearDisc_int_subset C.disc hr₀_pos hr₀_lt1 φ hφ_cd hφ_supp hφ_norm C.bij_fderiv
  have hD₁_core (u : ClosedD2) : D₁.core u = C.disc.extMap (euc2ProdToEuc4 (u.1, φ u.1)) :=
    normalShearDisc_core_eq C.disc hr₀_pos hr₀_lt1 φ hφ_cd hφ_supp hφ_norm C.bij_fderiv u
  have hD₁_cm (u : Euc2) : discCoreMap4D D₁ u = C.disc.extMap (euc2ProdToEuc4 (u, φ u)) := by
    simp [discCoreMap4D, D₁, normalShearDisc, cinfFramedDisc_of_global_immersion_4d, normalShearMap4D,
      euc4ToEuc2Prod_euc2ProdToEuc4]
  have hD₁_germ : (D₁.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
      (C.disc.extMap ∘ complexTwoToEuc4CLE_A8) := by
    let r_mid : ℝ := (1 + r₀) / 2
    have hrm_gt : r₀ < r_mid := by dsimp [r_mid]; linarith
    have hrm_lt : r_mid < 1 := by dsimp [r_mid]; linarith
    let U_col : Set complexTwoSpace := {p : complexTwoSpace | r_mid < ‖p.1‖}
    have hUcol_o : IsOpen U_col := isOpen_lt continuous_const (continuous_fst.norm)
    have hatt_sub : attachingCircle ⊆ U_col := fun p hp => by
      change r_mid < ‖p.1‖; rw [(attachingCircle_iff.mp hp).1]; exact hrm_lt
    filter_upwards [hUcol_o.mem_nhdsSet.mpr hatt_sub] with p hp
    have hn : r_mid < ‖(euc4ToEuc2Prod (complexTwoToEuc4CLE_A8 p)).1‖ := by
      simpa [complexTwoToEuc4CLE_A8_apply, euc4ToEuc2Prod_euc2ProdToEuc4, complexToEuc2CLE_A8_norm] using hp
    change C.disc.extMap (normalShearMap4D r₀ φ (complexTwoToEuc4CLE_A8 p)) = C.disc.extMap (complexTwoToEuc4CLE_A8 p)
    congr 1; unfold normalShearMap4D
    have h1 : normalScaleFactor r₀ ‖(euc4ToEuc2Prod (complexTwoToEuc4CLE_A8 p)).1‖ = 1 :=
      normalScaleFactor_eq_one hr₀_lt1 (by dsimp [r_mid] at hn; linarith)
    rw [h1, one_smul, hφ_supp _ (hrm_gt.trans hn), add_zero, euc2ProdToEuc4_euc4ToEuc2Prod]
  obtain ⟨e_self₁, he_self₁⟩ := hstab_self hr₀_pos hr₀_lt1 φ hφ_cd hφ_supp hφ_norm hφ_c1
  have hD₁_dp_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D₁.core p.1 = D₁.core p.2}.Finite :=
    Finite.of_equiv _ e_self₁
  have hD₁_self_sign : ∀ x y : ClosedD2, x ≠ y → D₁.core x = D₁.core y →
      manifoldTransverseSign4D P.orient (discCoreMap4D D₁) (discCoreMap4D D₁) x.1 y.1 ≠ 0 := by
    intro x y hne hEq
    let q : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D₁.core p.1 = D₁.core p.2} := ⟨(x, y), hne, hEq⟩
    have h := he_self₁ (e_self₁.symm q); rw [Equiv.apply_symm_apply] at h
    change manifoldTransverseSign4D P.orient (discCoreMap4D D₁) (discCoreMap4D D₁) x.1 y.1 = _ at h
    rw [h]; exact hC_self_sign _ _ (e_self₁.symm q).2.1 (e_self₁.symm q).2.2
  have hD₁_dp_open : ∀ x y : ClosedD2, x ≠ y → D₁.core x = D₁.core y → ‖x.1‖ < 1 ∧ ‖y.1‖ < 1 := by
    intro x y hne hEq
    -- Note `D₁` agrees with `C` on `{r_mid < ‖u‖}` and `D₁.framing ⊆ C.framing` (Wait: `C.open_disj_bdy`!).
    have hD₁_open_sub : D₁.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} := by
      rintro _ ⟨p, hp, rfl⟩
      obtain ⟨q, hq, hq1, _⟩ := normalShearMap4D_maps_handle hr₀_lt1 hφ_supp hφ_norm p
      refine ⟨q, by rwa [hq1], ?_⟩
      change C.disc.framing q = C.disc.extMap (normalShearMap4D r₀ φ (handleToEuc4 p))
      rw [hq, C.disc.extMap_eq]
    have hD₁_open_bdy : Disjoint (D₁.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) (range b_C.map) :=
      C.open_disj_bdy.mono_left hD₁_open_sub
    constructor <;> by_contra hge
    · have hx1 : ‖x.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp x.2) (not_lt.mp hge)
      have hxb : D₁.core x ∈ range b_C.map := ⟨⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hx1⟩,
        (D₁.agrees_boundary _).symm⟩
      by_cases hy1 : ‖y.1‖ < 1
      · exact disjoint_left.mp hD₁_open_bdy ⟨(y, ⟨0, mem_closedBall_self zero_le_one⟩), mem_ball_zero_iff.mpr hy1, rfl⟩ (hEq ▸ hxb)
      · have hy1' : ‖y.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp y.2) (not_lt.mp hy1)
        let px : attachingRegion := ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hx1⟩
        let py : attachingRegion := ⟨(y, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hy1'⟩
        have hbEq : b_C.map px = b_C.map py := (D₁.agrees_boundary px).symm.trans (hEq.trans (D₁.agrees_boundary py))
        exact hne (Prod.mk.inj (congrArg Subtype.val (b_C.isEmbedding.injective hbEq))).1
    · have hy1 : ‖y.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp y.2) (not_lt.mp hge)
      have hyb : D₁.core y ∈ range b_C.map := ⟨⟨(y, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hy1⟩,
        (D₁.agrees_boundary _).symm⟩
      by_cases hx1 : ‖x.1‖ < 1
      · exact disjoint_left.mp hD₁_open_bdy ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), mem_ball_zero_iff.mpr hx1, rfl⟩ (hEq.symm ▸ hyb)
      · have hx1' : ‖x.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp x.2) (not_lt.mp hx1)
        let px : attachingRegion := ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hx1'⟩
        let py : attachingRegion := ⟨(y, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hy1⟩
        have hbEq : b_C.map px = b_C.map py := (D₁.agrees_boundary px).symm.trans (hEq.trans (D₁.agrees_boundary py))
        exact hne (Prod.mk.inj (congrArg Subtype.val (b_C.isEmbedding.injective hbEq))).1
  have hφ_le_c (u : Euc2) : ‖φ u‖ ≤ ‖c‖ := by
    rw [show φ u = χ u • c from rfl, norm_smul, Real.norm_of_nonneg (hχ_bnd u).1]
    nlinarith [(hχ_bnd u).2, norm_nonneg c]
  have hD₁_Kkeep : Disjoint (range D₁.core) K_keep := by
    rw [disjoint_left]; rintro _ ⟨u, rfl⟩ hK
    rw [hD₁_core u] at hK
    exact hεK_spec u (φ u) ((hφ_le_c u.1).trans_lt (hc_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))) hK
  -- Every hit of `D₁` on `S_dualCore` lies inside `interior K₀`, where `φ = c` is CONSTANT!
  have hD₁_Sdc_in_K0 : ∀ u : ClosedD2, D₁.core u ∈ S_dualCore → u.1 ∈ interior K₀ := fun u huS => by
    by_contra hnot
    exact hεS_spec u hnot (φ u.1) ((hφ_le_c u.1).trans_lt (hc_lt.trans_le
      ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))) (hD₁_core u ▸ huS)
  have hD₁_ev_c : ∀ u : Euc2, u ∈ interior K₀ → discCoreMap4D D₁ =ᶠ[𝓝 u] (fun w => C.disc.extMap (euc2ProdToEuc4 (w, c))) :=
    fun u hu => by
      filter_upwards [isOpen_interior.mem_nhds hu] with w hw
      rw [hD₁_cm w]; simp [φ, hχ_one w (interior_subset hw)]
  have hD₁_disj_bm : Disjoint (range D₁.core) (p1bStep3_bdyCore S.b_m) := by
    rw [disjoint_left]; rintro _ ⟨u, rfl⟩ hbm
    have hu_int : u.1 ∈ interior K₀ := hD₁_Sdc_in_K0 u (Or.inr hbm)
    obtain ⟨t, htEq⟩ := hγbm_cov hbm
    have htr := hc_tr 2 u.1 (interior_subset hu_int) t trivial
    have hne := p1bStep3_rank1_not_transverse_4d hγbm_1d htr
    apply hne
    have heq : D₁.core u = C.disc.extMap (euc2ProdToEuc4 (u.1, c)) := by
      rw [hD₁_core u]; simp [φ, hχ_one u.1 (interior_subset hu_int)]
    exact heq.symm.trans htEq.symm
  have hD₁_tr_Δ : ∀ x y : ClosedD2, D₁.core x = S.Δ0.disc.core y →
      manifoldTransverseSign4D P.orient (discCoreMap4D D₁) (discCoreMap4D S.Δ0.disc) x.1 y.1 ≠ 0 := by
    intro x y hEq
    have hx_int : x.1 ∈ interior K₀ := hD₁_Sdc_in_K0 x (Or.inl (Or.inl (hEq ▸ mem_range_self y)))
    have htr := hc_tr 0 x.1 (interior_subset hx_int) y.1 trivial
    rw [p1bStep2_manifoldTransverseSign4D_congr_nhds P.orient (hD₁_ev_c x.1 hx_int) EventuallyEq.rfl]
    have hEq' : C.disc.extMap (euc2ProdToEuc4 (x.1, c)) = discCoreMap4D S.Δ0.disc y.1 := by
      have h1 : D₁.core x = C.disc.extMap (euc2ProdToEuc4 (x.1, c)) := by
        rw [hD₁_core x]; simp [φ, hχ_one x.1 (interior_subset hx_int)]
      rw [← h1, hEq, discCoreMap4D_eq_core]
    exact (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hEq').mpr htr
  have hD₁_tr_M : ∀ x y : ClosedD2, D₁.core x = S.M0.disc.core y →
      manifoldTransverseSign4D P.orient (discCoreMap4D D₁) (discCoreMap4D S.M0.disc) x.1 y.1 ≠ 0 := by
    intro x y hEq
    have hx_int : x.1 ∈ interior K₀ := hD₁_Sdc_in_K0 x (Or.inl (Or.inr (hEq ▸ mem_range_self y)))
    have htr := hc_tr 1 x.1 (interior_subset hx_int) y.1 trivial
    rw [p1bStep2_manifoldTransverseSign4D_congr_nhds P.orient (hD₁_ev_c x.1 hx_int) EventuallyEq.rfl]
    have hEq' : C.disc.extMap (euc2ProdToEuc4 (x.1, c)) = discCoreMap4D S.M0.disc y.1 := by
      have h1 : D₁.core x = C.disc.extMap (euc2ProdToEuc4 (x.1, c)) := by
        rw [hD₁_core x]; simp [φ, hχ_one x.1 (interior_subset hx_int)]
      rw [← h1, hEq, discCoreMap4D_eq_core]
    exact (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hEq').mpr htr
  have hD₁_disj_Zobs : Disjoint (range D₁.core) Z_obs := by
    rw [disjoint_left]; rintro _ ⟨u, rfl⟩ hZ
    rcases hZ with ⟨_, ⟨p, hp, rfl⟩, hEq⟩ | hEq
    · have hu_int : u.1 ∈ interior K₀ := hD₁_Sdc_in_K0 u (Or.inl (Or.inl ⟨p.1, hEq⟩))
      have h1 : D₁.core u = C.disc.extMap (euc2ProdToEuc4 (u.1, c)) := by
        rw [hD₁_core u]; simp [φ, hχ_one u.1 (interior_subset hu_int)]
      exact hc_Z u.1 (interior_subset hu_int) (Or.inl ⟨p.1, ⟨p, hp, rfl⟩, hEq.trans h1⟩)
    · have hu_int : u.1 ∈ interior K₀ :=
        hD₁_Sdc_in_K0 u (Or.inl (Or.inr ⟨⟨0, mem_closedBall_self zero_le_one⟩,
          (discCoreMap4D_eq_core S.M0.disc ⟨0, mem_closedBall_self zero_le_one⟩).symm.trans (S.M_hit_eq.trans hEq.symm)⟩))
      have h1 : D₁.core u = C.disc.extMap (euc2ProdToEuc4 (u.1, c)) := by
        rw [hD₁_core u]; simp [φ, hχ_one u.1 (interior_subset hu_int)]
      exact hc_Z u.1 (interior_subset hu_int) (Or.inr (h1.symm.trans hEq))
  -- Exact preservation of ALL `r₂` hits (every hit of `D₁` on `r₂` lies outside `cthickening δ_k K_bad`, where `φ = 0` identically!):
  have hD₁_r2_iff : ∀ u : ClosedD2, D₁.core u ∈ T6.Φ '' surf.image →
      u.1 ∉ Metric.cthickening δ_k K_bad ∧ D₁.core u = C.disc.core u ∧ discCoreMap4D D₁ =ᶠ[𝓝 u.1] discCoreMap4D C.disc := by
    intro u hur2
    have hnot : u.1 ∉ Metric.cthickening δ_k K_bad := fun hm =>
      hεr2_spec u hm (φ u.1) ((hφ_le_c u.1).trans_lt (hc_lt.trans_le
        ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))) (hD₁_core u ▸ hur2)
    have hev : discCoreMap4D D₁ =ᶠ[𝓝 u.1] discCoreMap4D C.disc := by
      filter_upwards [isClosed_cthickening.isOpen_compl.mem_nhds hnot] with w hw
      rw [hD₁_cm w, show φ w = 0 from by simp [φ, hχ_zero w (fun h => hw (Metric.thickening_subset_cthickening _ _ h))]]
      rfl
    exact ⟨hnot, (discCoreMap4D_eq_core D₁ u).symm.trans ((hev.eq_of_nhds).trans (discCoreMap4D_eq_core C.disc u)), hev⟩
  have hD₁_F_eq : ∀ u : ClosedD2, D₁.core u ∈ T6.Φ '' surf.image ↔ C.disc.core u ∈ T6.Φ '' surf.image := fun u => by
    constructor
    · intro h; rw [← (hD₁_r2_iff u h).2.1]; exact h
    · intro h
      have hnot : u.1 ∉ Metric.thickening δ_k K_bad := fun hm => (hUbad_sub_Uout hm).2 ⟨u, h, rfl⟩
      have hEq : D₁.core u = C.disc.core u := by
        rw [hD₁_core u, show φ u.1 = 0 from by simp [φ, hχ_zero u.1 hnot]]
        exact C.disc.extMap_eq (u, ⟨0, mem_closedBall_self zero_le_one⟩)
      rwa [hEq]
  have hD₁_tr_F : ∀ x y : ClosedD2, D₁.core x = S.F_patch.core y →
      manifoldTransverseSign4D P.orient (discCoreMap4D D₁) (discCoreMap4D S.F_patch) x.1 y.1 ≠ 0 := by
    intro x y hEq
    have hxr2 : D₁.core x ∈ T6.Φ '' surf.image := hEq ▸ hF_core_sub_r2 (mem_range_self y)
    have hxr2_C : C.disc.core x ∈ T6.Φ '' surf.image := (hD₁_F_eq x).mp hxr2
    obtain ⟨x', hx'O, _, hx'Eq⟩ := hHits_on_F x hxr2_C
    have hy_eq : y = x' := hF_core_inj (hEq.symm.trans ((hD₁_r2_iff x hxr2).2.1.trans hx'Eq))
    subst hy_eq
    rw [p1bStep2_manifoldTransverseSign4D_congr_nhds P.orient (hD₁_r2_iff x hxr2).2.2 EventuallyEq.rfl]
    have hpt : discCoreMap4D C.disc x.1 = discCoreMap4D S.F_patch y.1 := by
      rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hx'Eq
    rw [hTransfer (discCoreMap4D C.disc) x.1 y.1 hx'O hpt]
    obtain ⟨_, _, x₀, hx₀_reg, hx₀_eq, hx₀_sign⟩ := hGood.2 x hxr2_C
    have hz_src := sub1BC04C1A_rem34_sub_chart surf.sites (S.z_props y).1.2
    have hz_s : surf.sites.planeInclusion (S.z_patch y) ∈ surf.sites.surface :=
      (surf.sites.planeInclusion_mem_surface_iff hz_src).mpr (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp (S.z_props y).1.1).le)
    have hx0_z : x₀ = surf.sites.planeInclusion (S.z_patch y) :=
      surf.embeddingOn_parametrization.injOn hx₀_reg.1.1 hz_s
        (T6.injective (hImg_sub (mem_image_of_mem _ hx₀_reg.1.1)) (hImg_sub (mem_image_of_mem _ hz_s))
          (hx₀_eq.trans (hx'Eq.trans (S.z_props y).2)))
    rw [hx0_z] at hx₀_sign
    exact mul_ne_zero hsF_ne hx₀_sign
  -- Step 4: Inductively bump away any bad self-DP of `D₁` lying on `range S.Δ0.core ∪ range S.M0.core`
  -- via `sub1BC04C1A_bump_single_bad_dp` (preserving exact `𝓝ˢ attachingCircle` germ, exact `r₂` hits,
  -- `discSelfInterSignSum`, `K_keep`, `b_m.core`, `Z_obs`, `U_room`, and triple-freeness!).
  have hD₁_open_sub : D₁.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
      C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨q, hq, hq1, _⟩ := normalShearMap4D_maps_handle hr₀_lt1 hφ_supp hφ_norm p
    refine ⟨q, by rwa [hq1], ?_⟩
    change C.disc.framing q = C.disc.extMap (normalShearMap4D r₀ φ (handleToEuc4 p))
    rw [hq, C.disc.extMap_eq]
  let D₁_cap : SmoothCap4D b_C := ⟨D₁, hD₁_bij, C.open_disj_bdy.mono_left hD₁_open_sub⟩
  have hD₁_nt : ∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z → D₁.core x = D₁.core y → D₁.core x ≠ D₁.core z := by
    intro x y z hxy hxz hyz h1
    rw [hD₁_core x, hD₁_core y] at h1; rw [hD₁_core x, hD₁_core z]
    exact hnt_spec φ (fun u => (hφ_le_c u.1).trans_lt (hc_lt.trans_le
      ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))))) x y z hxy hxz hyz h1
  have hD₁_signSum : discSelfInterSignSum P.orient D₁ = discSelfInterSignSum P.orient C.disc :=
    p1bStep3_signSum_eq_of_selfEquiv P.orient C.disc D₁
      (by
        have hC_dp_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C.disc.core p.1 = C.disc.core p.2}.Finite := by
          obtain ⟨hfin, _⟩ := disc_pert_transverse_stability_self P.orient horient_loc C.disc C.bij_fderiv hC_dp_open' hC_self_sign
          exact hfin
        exact hC_dp_fin)
      e_self₁ he_self₁
  have hD₁_dp_disj_r2 : ∀ x y : ClosedD2, x ≠ y → D₁.core x = D₁.core y → D₁.core x ∉ T6.Φ '' surf.image := by
    intro x y hne hEq hr2
    have hxr2_C : C.disc.core x ∈ T6.Φ '' surf.image := (hD₁_F_eq x).mp hr2
    have hyr2_C : C.disc.core y ∈ T6.Φ '' surf.image := (hD₁_F_eq y).mp (hEq ▸ hr2)
    have hx_eq : D₁.core x = C.disc.core x := (hD₁_r2_iff x hr2).2.1
    have hy_eq : D₁.core y = C.disc.core y := (hD₁_r2_iff y (hEq ▸ hr2)).2.1
    obtain ⟨_, hsimp, _⟩ := hGood.2 x hxr2_C
    exact hsimp y (fun h => hne (Subtype.ext h.symm)) (hy_eq.symm.trans (hEq.symm.trans hx_eq))
  -- Strong induction on the number of bad self-DPs lying on `range S.Δ0.core ∪ range S.M0.core`:
  have hind : ∀ (n : ℕ) (Dc : SmoothCap4D b_C),
      range Dc.disc.framing ⊆ range C.disc.framing →
      Dc.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_room →
      ((Dc.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
        (C.disc.extMap ∘ complexTwoToEuc4CLE_A8)) →
      (∀ x y : ClosedD2, x ≠ y → Dc.disc.core x = Dc.disc.core y → ‖x.1‖ < 1 ∧ ‖y.1‖ < 1) →
      (∀ x y : ClosedD2, x ≠ y → Dc.disc.core x = Dc.disc.core y →
        manifoldTransverseSign4D P.orient (discCoreMap4D Dc.disc) (discCoreMap4D Dc.disc) x.1 y.1 ≠ 0) →
      (∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z → Dc.disc.core x = Dc.disc.core y → Dc.disc.core x ≠ Dc.disc.core z) →
      discSelfInterSignSum P.orient Dc.disc = discSelfInterSignSum P.orient C.disc →
      Disjoint (range Dc.disc.core) K_keep →
      Disjoint (range Dc.disc.core) (p1bStep3_bdyCore S.b_m) →
      Disjoint (range Dc.disc.core) Z_obs →
      (∀ u : ClosedD2, Dc.disc.core u ∈ T6.Φ '' surf.image ↔ C.disc.core u ∈ T6.Φ '' surf.image) →
      (∀ u : ClosedD2, C.disc.core u ∈ T6.Φ '' surf.image →
        Dc.disc.core u = C.disc.core u ∧ discCoreMap4D Dc.disc =ᶠ[𝓝 u.1] discCoreMap4D C.disc) →
      (∀ x y : ClosedD2, Dc.disc.core x = S.Δ0.disc.core y →
        manifoldTransverseSign4D P.orient (discCoreMap4D Dc.disc) (discCoreMap4D S.Δ0.disc) x.1 y.1 ≠ 0) →
      (∀ x y : ClosedD2, Dc.disc.core x = S.M0.disc.core y →
        manifoldTransverseSign4D P.orient (discCoreMap4D Dc.disc) (discCoreMap4D S.M0.disc) x.1 y.1 ≠ 0) →
      (∀ x y : ClosedD2, x ≠ y → Dc.disc.core x = Dc.disc.core y → Dc.disc.core x ∉ T6.Φ '' surf.image) →
      (hfin_bad : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ Dc.disc.core p.1 = Dc.disc.core p.2 ∧
        Dc.disc.core p.1 ∈ range S.Δ0.disc.core ∪ range S.M0.disc.core}.Finite) →
      hfin_bad.toFinset.card ≤ n →
      ∃ C' : SmoothCap4D b_C,
        range C'.disc.framing ⊆ range C.disc.framing ∧
        C'.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_room ∧
        ((C'.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
          (C.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
        (∀ x y : ClosedD2, x ≠ y → C'.disc.core x = C'.disc.core y → ‖x.1‖ < 1 ∧ ‖y.1‖ < 1) ∧
        (∀ x y : ClosedD2, x ≠ y → C'.disc.core x = C'.disc.core y →
          manifoldTransverseSign4D P.orient (discCoreMap4D C'.disc) (discCoreMap4D C'.disc) x.1 y.1 ≠ 0) ∧
        (∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z → C'.disc.core x = C'.disc.core y → C'.disc.core x ≠ C'.disc.core z) ∧
        discSelfInterSignSum P.orient C'.disc = discSelfInterSignSum P.orient C.disc ∧
        Disjoint (range C'.disc.core) K_keep ∧
        Disjoint (range C'.disc.core) (p1bStep3_bdyCore S.b_m) ∧
        Disjoint (range C'.disc.core) Z_obs ∧
        (∀ u : ClosedD2, C'.disc.core u ∈ T6.Φ '' surf.image ↔ C.disc.core u ∈ T6.Φ '' surf.image) ∧
        (∀ u : ClosedD2, C.disc.core u ∈ T6.Φ '' surf.image →
          C'.disc.core u = C.disc.core u ∧ discCoreMap4D C'.disc =ᶠ[𝓝 u.1] discCoreMap4D C.disc) ∧
        (∀ x y : ClosedD2, C'.disc.core x = S.Δ0.disc.core y →
          manifoldTransverseSign4D P.orient (discCoreMap4D C'.disc) (discCoreMap4D S.Δ0.disc) x.1 y.1 ≠ 0) ∧
        (∀ x y : ClosedD2, C'.disc.core x = S.M0.disc.core y →
          manifoldTransverseSign4D P.orient (discCoreMap4D C'.disc) (discCoreMap4D S.M0.disc) x.1 y.1 ≠ 0) ∧
        (∀ x y : ClosedD2, x ≠ y → C'.disc.core x = C'.disc.core y → C'.disc.core x ∉ T6.Φ '' surf.image) ∧
        (∀ x₁ x₂ : ClosedD2, x₁ ≠ x₂ → C'.disc.core x₁ = C'.disc.core x₂ →
          C'.disc.core x₁ ∉ range S.Δ0.disc.core ∪ range S.M0.disc.core) := by
    intro n
    induction n with
    | zero =>
      intro Dc hRng hU hGerm hOpen hSign hNt hSum hK hBm hZ hR2iff hR2loc hTrΔ hTrM hDpR2 hfin hle
      have hempty : hfin.toFinset = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hle)
      refine ⟨Dc, hRng, hU, hGerm, hOpen, hSign, hNt, hSum, hK, hBm, hZ, hR2iff, hR2loc, hTrΔ, hTrM, hDpR2,
        fun x₁ x₂ hne hEq hbad => ?_⟩
      have hmem : (x₁, x₂) ∈ hfin.toFinset := hfin.mem_toFinset.mpr ⟨hne, hEq, hbad⟩
      rw [hempty] at hmem; exact Finset.notMem_empty _ hmem
    | succ m ih =>
      intro Dc hRng hU hGerm hOpen hSign hNt hSum hK hBm hZ hR2iff hR2loc hTrΔ hTrM hDpR2 hfin hle
      by_cases hne_fs : hfin.toFinset.Nonempty
      · obtain ⟨⟨x₀, y₀⟩, hp_mem⟩ := hne_fs
        have hp := hfin.mem_toFinset.mp hp_mem
        have hDc_r2_fin : {u : ClosedD2 | Dc.disc.core u ∈ T6.Φ '' surf.image}.Finite := by
          have : {u : ClosedD2 | Dc.disc.core u ∈ T6.Φ '' surf.image} = {u : ClosedD2 | C.disc.core u ∈ T6.Φ '' surf.image} :=
            Set.ext hR2iff
          rw [this]; exact hGood.1
        obtain ⟨Dn, hDn_rng, hDn_open, hDn_germ, hDn_dpO, hDn_sS, hDn_nt, hDn_sum, hDn_K, hDn_bm, hDn_Z,
            hDn_r2iff, hDn_r2loc, hDn_trΔ, hDn_trM, hDn_dpR2, hfin_c', hfin_n, hlt⟩ :=
          sub1BC04C1A_bump_single_bad_dp S Dc hKkeep_cpt hZobs_fin hbC_disj_S hOpen hSign hNt hK hBm hZ
            hDc_r2_fin hTrΔ hTrM hDpR2 hp.1 hp.2.1 hp.2.2
        have hcard_eq : hfin_c'.toFinset = hfin.toFinset := by ext p; simp
        rw [hcard_eq] at hlt
        exact ih Dn (hDn_rng.trans hRng) (hDn_open.trans hU) (hDn_germ.trans hGerm) hDn_dpO hDn_sS hDn_nt
          (hDn_sum.trans hSum) hDn_K hDn_bm hDn_Z (fun u => (hDn_r2iff u).trans (hR2iff u))
          (fun u hu => ⟨(hDn_r2loc u ((hR2iff u).mpr hu)).1.trans (hR2loc u hu).1,
            (hDn_r2loc u ((hR2iff u).mpr hu)).2.trans (hR2loc u hu).2⟩)
          hDn_trΔ hDn_trM hDn_dpR2 hfin_n (by omega)
      · rw [Finset.not_nonempty_iff_eq_empty] at hne_fs
        refine ⟨Dc, hRng, hU, hGerm, hOpen, hSign, hNt, hSum, hK, hBm, hZ, hR2iff, hR2loc, hTrΔ, hTrM, hDpR2,
          fun x₁ x₂ hne hEq hbad => ?_⟩
        have hmem : (x₁, x₂) ∈ hfin.toFinset := hfin.mem_toFinset.mpr ⟨hne, hEq, hbad⟩
        rw [hne_fs] at hmem; exact Finset.notMem_empty _ hmem
  have hfin_bad₁ : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D₁_cap.disc.core p.1 = D₁_cap.disc.core p.2 ∧
      D₁_cap.disc.core p.1 ∈ range S.Δ0.disc.core ∪ range S.M0.disc.core}.Finite :=
    hD₁_dp_fin.subset fun p hp => ⟨hp.1, hp.2.1⟩
  obtain ⟨C', hC'_rng, hC'_U, hC'_germ, hC'_dpO, hC'_sS, hC'_nt, hC'_sum, hC'_K, hC'_bm, hC'_Z,
      hC'_r2iff, hC'_r2loc, hC'_trΔ, hC'_trM, hC'_dpR2, hC'_noBad⟩ :=
    hind hfin_bad₁.toFinset.card D₁_cap hD₁_rng (hD₁_open_sub.trans hC_open_U) hD₁_germ
      hD₁_dp_open hD₁_self_sign hD₁_nt hD₁_signSum hD₁_Kkeep hD₁_disj_bm hD₁_disj_Zobs
      hD₁_F_eq (fun u hu => ⟨(hD₁_r2_iff u ((hD₁_F_eq u).mpr hu)).2.1, (hD₁_r2_iff u ((hD₁_F_eq u).mpr hu)).2.2⟩)
      hD₁_tr_Δ hD₁_tr_M hD₁_dp_disj_r2 hfin_bad₁ le_rfl
  -- Package `C'` and identity `e_F`:
  have hC'_core_sub : range C'.disc.core ⊆ U_room ∪ range b_C.map := by
    rintro _ ⟨u, rfl⟩
    by_cases hu : ‖u.1‖ < 1
    · exact Or.inl (hC'_U ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_ball_zero_iff.mpr hu, rfl⟩)
    · have hu1 : ‖u.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu)
      exact Or.inr ⟨⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hu1⟩,
        (C'.disc.agrees_boundary _).symm⟩
  have hC'_gen : P1BStep2GenericCap P.orient C' :=
    { dp_open := fun x hx y hy hne hEq =>
        hC'_dpO ⟨x, hx⟩ ⟨y, hy⟩ (fun h => hne (congrArg Subtype.val h))
          ((discCoreMap4D_eq_core C'.disc ⟨x, hx⟩).symm.trans (hEq.trans (discCoreMap4D_eq_core C'.disc ⟨y, hy⟩)))
      transverse := fun x hx y hy hne hEq =>
        (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hEq).mp
          (hC'_sS ⟨x, hx⟩ ⟨y, hy⟩ (fun h => hne (congrArg Subtype.val h))
            ((discCoreMap4D_eq_core C'.disc ⟨x, hx⟩).symm.trans (hEq.trans (discCoreMap4D_eq_core C'.disc ⟨y, hy⟩))))
      no_triple := fun x hx y hy z hz hxy hxz hyz h1 h2 =>
        hC'_nt ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩
          (fun h => hxy (congrArg Subtype.val h)) (fun h => hxz (congrArg Subtype.val h))
          (fun h => hyz (congrArg Subtype.val h))
          ((discCoreMap4D_eq_core C'.disc ⟨x, hx⟩).symm.trans (h1.trans (discCoreMap4D_eq_core C'.disc ⟨y, hy⟩)))
          ((discCoreMap4D_eq_core C'.disc ⟨x, hx⟩).symm.trans (h2.trans (discCoreMap4D_eq_core C'.disc ⟨z, hz⟩))) }
  have hC'_F_eq : ∀ p : ClosedD2 × ClosedD2, C'.disc.core p.1 = S.F_patch.core p.2 ↔ C.disc.core p.1 = S.F_patch.core p.2 := by
    intro ⟨u, x⟩; constructor
    · intro hEq
      have hr2 : C'.disc.core u ∈ T6.Φ '' surf.image := hEq ▸ hF_core_sub_r2 (mem_range_self x)
      rw [← (hC'_r2loc u ((hC'_r2iff u).mp hr2)).1]; exact hEq
    · intro hEq
      have hr2 : C.disc.core u ∈ T6.Φ '' surf.image := hEq ▸ hF_core_sub_r2 (mem_range_self x)
      rw [(hC'_r2loc u hr2).1]; exact hEq
  let e_F : {p : ClosedD2 × ClosedD2 | C.disc.core p.1 = S.F_patch.core p.2} ≃
      {p : ClosedD2 × ClosedD2 | C'.disc.core p.1 = S.F_patch.core p.2} :=
    Equiv.setCongr (Set.ext fun p => (hC'_F_eq p).symm)
  have hC'_good : P1BStep2GoodSurfaceHits P.orient C' surf T6.Φ := by
    refine ⟨?_, fun u hu => ?_⟩
    · have : {u : ClosedD2 | C'.disc.core u ∈ T6.Φ '' surf.image} = {u : ClosedD2 | C.disc.core u ∈ T6.Φ '' surf.image} :=
        Set.ext hC'_r2iff
      rw [this]; exact hGood.1
    · have huC : C.disc.core u ∈ T6.Φ '' surf.image := (hC'_r2iff u).mp hu
      obtain ⟨hu_open, hsimp, x₀, hx₀_reg, hx₀_eq, hx₀_sgn⟩ := hGood.2 u huC
      refine ⟨hu_open, fun u' hu' hEq => hC'_dpR2 u u' (fun h => hu' (congrArg Subtype.val h.symm)) hEq.symm hu,
        x₀, hx₀_reg, (hC'_r2loc u huC).1.trans hx₀_eq, ?_⟩
      -- `p1bStep2_surfaceOrientedSign4D` only depends on germ of `discCoreMap4D` at `u.1`!
      have hEv := (hC'_r2loc u huC).2
      -- Wait: transfer via `hTransfer` using `S.F_patch`!
      obtain ⟨xF, hxFO, _, hxFEq⟩ := hHits_on_F u huC
      have hz_src := sub1BC04C1A_rem34_sub_chart surf.sites (S.z_props xF).1.2
      have hz_s : surf.sites.planeInclusion (S.z_patch xF) ∈ surf.sites.surface :=
        (surf.sites.planeInclusion_mem_surface_iff hz_src).mpr (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp (S.z_props xF).1.1).le)
      have hx0_z : x₀ = surf.sites.planeInclusion (S.z_patch xF) :=
        surf.embeddingOn_parametrization.injOn hx₀_reg.1.1 hz_s
          (T6.injective (hImg_sub (mem_image_of_mem _ hx₀_reg.1.1)) (hImg_sub (mem_image_of_mem _ hz_s))
            (hx₀_eq.symm.trans (hxFEq.trans (S.z_props xF).2)))
      rw [hx0_z] at hx₀_sgn ⊢
      have hptC : discCoreMap4D C.disc u.1 = discCoreMap4D S.F_patch xF.1 := by
        rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hxFEq
      have hptC' : discCoreMap4D C'.disc u.1 = discCoreMap4D S.F_patch xF.1 := by
        rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core, (hC'_r2loc u huC).1]; exact hxFEq
      have h1 := hTransfer (discCoreMap4D C'.disc) u.1 xF.1 hxFO hptC'
      have h2 := hTransfer (discCoreMap4D C.disc) u.1 xF.1 hxFO hptC
      have h3 := p1bStep2_manifoldTransverseSign4D_congr_nhds P.orient hEv EventuallyEq.rfl
      have hmul : s_F * p1bStep2_surfaceOrientedSign4D P.orient surf T6.Φ (discCoreMap4D C'.disc) u.1
            (surf.sites.planeInclusion (S.z_patch xF)) =
          s_F * p1bStep2_surfaceOrientedSign4D P.orient surf T6.Φ (discCoreMap4D C.disc) u.1
            (surf.sites.planeInclusion (S.z_patch xF)) := by
        rw [← h1, ← h2, h3]
      intro h0; rw [h0, mul_zero] at hmul; exact mul_ne_zero hsF_ne hx₀_sgn hmul.symm
  refine ⟨C', e_F, hC'_U, hC'_core_sub, hC'_rng, hC'_germ, hC'_gen, hC'_sum, hC'_K, hC'_bm,
    fun u hEq => disjoint_left.mp hC'_Z (mem_range_self u) (Or.inr hEq),
    fun u hu => by
      obtain ⟨x, hxO, hxne, hxEq⟩ := hHits_on_F u ((hC'_r2iff u).mp hu)
      exact ⟨x, hxO, hxne, (hC'_r2loc u ((hC'_r2iff u).mp hu)).1.trans hxEq⟩,
    hC'_good,
    fun p => p1bStep2_manifoldTransverseSign4D_congr_nhds P.orient
      (hC'_r2loc p.1.1 (p.2 ▸ hF_core_sub_r2 (mem_range_self p.1.2))).2 EventuallyEq.rfl,
    hC'_trΔ, hC'_trM,
    fun x y hEq => by
      have hr2 : C'.disc.core x ∈ T6.Φ '' surf.image := hEq ▸ hF_core_sub_r2 (mem_range_self y)
      have hxr2_C : C.disc.core x ∈ T6.Φ '' surf.image := (hC'_r2iff x).mp hr2
      rw [p1bStep2_manifoldTransverseSign4D_congr_nhds P.orient (hC'_r2loc x hxr2_C).2 EventuallyEq.rfl]
      have hD₁_eq : D₁.core x = S.F_patch.core y :=
        (hD₁_r2_iff x ((hD₁_F_eq x).mpr hxr2_C)).2.1.trans ((hC'_r2loc x hxr2_C).1.symm.trans hEq)
      rw [← p1bStep2_manifoldTransverseSign4D_congr_nhds P.orient
        (hD₁_r2_iff x ((hD₁_F_eq x).mpr hxr2_C)).2.2 EventuallyEq.rfl]
      exact hD₁_tr_F x y hD₁_eq,
    fun x₁ x₂ y hne hEq hHit => hC'_noBad x₁ x₂ hne hEq (Or.inl ⟨y, hHit.symm⟩),
    fun x₁ x₂ y hne hEq hHit => hC'_noBad x₁ x₂ hne hEq (Or.inr ⟨y, hHit.symm⟩),
    fun x₁ x₂ y hne hEq hHit => hC'_dpR2 x₁ x₂ hne hEq (hHit ▸ hF_core_sub_r2 (mem_range_self y)),
    fun x y₁ y₂ hne hEq hHit => disjoint_left.mp hC'_Z (mem_range_self x)
      (Or.inl ⟨y₁, ⟨(y₁, y₂), ⟨hne, hEq⟩, rfl⟩, hHit.symm⟩)⟩

end CapGenericRelDual

end Poincare4DModern.Core

