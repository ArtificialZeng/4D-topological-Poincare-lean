import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1E_03D1_Stage3ClearCore4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step2_FramedSurfaceSlide4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step2_PushDownChild4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3A — Sub1E Part 3D2: Balanced Stage-3 Hit Clearing Engine
(`OAI_SwarmP1BDirect_Step3_Sub1E_03D2_Stage3ClearHits4D`)

Implements the complete Stage-3 hit-clearing pipeline (`p1bStep3_sub1E_stage3_clear_hits_balanced`),
taking ANY balanced `SwarmLevel4OutletDisk` `C` with `P1BStep2GoodSurfaceHits` on Stage-3 surface
`S3 := (dec.r₃ i₁ i₂).surface` and a dual-sphere factory producing `P1BStep3Stage3DualSpheres`,
and eliminating ALL `N` Stage-3 crossings with zero change to `discSelfInterSignSum`, exact
`collar` preservation, `K_other` pointwise invariance, and open-neighborhood `O_X ⊇ X_forbid`
pointwise + `=ᶠ[𝓝 u.1]` germ invariance:
1. Slide all `N` hits off torus handles onto `N` distinct planar points `z_mid q ∈ U_pl`
   (`p1bStep2_slide_surface_to_plane`), staying inside `T6.Φ '' T6.W \ (K_other ∪ closure O_bdy ∪ OG.obstacleWExt)`.
2. Call the dual-sphere factory on `C_mid` to obtain `DS : P1BStep3Stage3DualSpheres`.
3. Shrink each `DS.V_seam q` to compact-closure open `V_seam' q`, pick `N` distinct targets
   `x_start q` near `DS.x_safe`, and slide `z_mid q → DS.z_patch (x_start q)` avoiding sites,
   `DS.z_ball q'`, and fixing `K_other ∪ closure O_bdy ∪ OG.obstacleWExt ∪ ⋃ q, (Δ0 q ∪ M0 q ∪ closure (V_seam' q))`
   (`p1bStep3_sub1E_planarArc_avoiding_sites_and_balls` + `p1bStep2_slide_cap_along_arc_in_flatChart`).
4. Compress `C_slid` (`p1bStep3_sub1E_outletDisk_compressNormal_open_and_bdy`), eliminate all `N`
   hits one by one (`sub1E_cap_linearNormalCompress` + `p1bStep3_sub1E_eliminate_crossing_coreLoc`),
   and restore the exact `𝓝ˢ attachingCircle` collar germ (`p1bStep3_sub1E_restore_collar_germ`).
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real BigOperators
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

/-! ## Section 1 — Stage-3 Geometry, Sign Conversion, & Linear Normal Compression Helpers -/

section Stage3Helpers

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

private lemma sub1E_r3_image_sub_W
    {l : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U l)
    (dec : SixLevelTowerDecomp T6.tower)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet) :
    (dec.r₃ i₁ i₂).surface.image ⊆ T6.W := by
  have h1 : (dec.r₃ i₁ i₂).surface.image ⊆ (dec.r₃ i₁ i₂).support := (dec.r₃ i₁ i₂).body
  have h2 : (dec.r₃ i₁ i₂).support ⊆ (Tower.attach (dec.r₃ i₁ i₂) (dec.h₃ i₁ i₂)).support :=
    Tower.stage _
  have h3 : (dec.h₂ i₁ i₂).support ⊆ (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).support :=
    Tower.child_subset (dec.h₂ i₁) i₂
  have h4 : (dec.h₁ i₁).support ⊆ (Tower.attach dec.r₁ dec.h₁).support :=
    Tower.child_subset dec.h₁ i₁
  rw [← dec.eq₃ i₁ i₂] at h2
  rw [← dec.eq₂ i₁] at h3
  rw [← dec.eq₁] at h4
  exact (h1.trans (h2.trans (h3.trans h4))).trans (subset_union_left.trans T6.base_sub)

private lemma sub1E_remPlane_sub_planeChartSource (S : FramedSurface) :
    S.sites.remainingPlane (closedDisk (3 / 4)) ⊆ S.sites.planeChartSource := by
  intro z hz
  rw [HandleSites.planeChartSource, S.sites.remainingPlane_iff]
  intro p hp hm
  exact S.sites.remainingPlane_iff.mp hz p hp
    (closedDisk_mem.mpr ((closedDisk_mem.mp hm).trans (by norm_num)))

private lemma sub1E_planeInclusion_mem_regInt (S : FramedSurface) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1 ∩ S.sites.remainingPlane (closedDisk (3 / 4))) :
    S.sites.planeInclusion z ∈ S.sites.regularInterior :=
  (S.sites.planeInclusion_regularInterior (sub1E_remPlane_sub_planeChartSource S hz.2)).mpr
    (mem_ball_zero_iff.mp hz.1)

private lemma sub1E_torusInclusion_mem_regInt (S : FramedSurface) {p : ScaledDisk}
    (hp : p ∈ S.sites.sites) {w : ℂ}
    (hw : w ∈ openUnitSquare \ punctureDisk.parametrize '' closedDisk (1 / 2)) :
    S.sites.torusInclusion p (torusParam w) ∈ S.sites.regularInterior := by
  have htor_src : torusParam w ∈ torusChartSource := by
    rintro ⟨q, hq, heq⟩
    have hqe := torusParam_eq_of_interior
      (openUnitSquare_subset (punctureDisk_mem_openUnitSquare ((closedDisk_mem.mp hq).trans (by norm_num))))
      hw.1 heq
    exact hw.2 ⟨q, hq, hqe⟩
  have hax : torusParam w ∉ axes := by
    have hav := torusParam_avoids_axes hw.1
    rintro (h1 | h2) <;> [exact hav.1 h1; exact hav.2 h2]
  exact (S.sites.torusInclusion_regularInterior hp htor_src).mpr hax

private lemma sub1E_Upl_open (S : FramedSurface) :
    IsOpen (ball (0 : ℂ) 1 ∩ S.sites.remainingPlane (closedDisk (3 / 4))) := by
  have hcomp_cpt : IsCompact (⋃ p ∈ S.sites.sites, p.parametrize '' closedDisk (3 / 4)) :=
    S.sites.finite.isCompact_biUnion fun p _ => (isCompact_closedDisk _).image p.continuous_parametrize
  exact isOpen_ball.inter hcomp_cpt.isClosed.isOpen_compl

private lemma sub1E_exists_injective_in_Upl (S : FramedSurface) (N : ℕ)
    {Z_fin : Set ℂ} (hZ_fin : Z_fin.Finite) :
    ∃ z : Fin N → ℂ,
      Function.Injective z ∧
      (∀ q : Fin N, z q ∈ ball (0 : ℂ) 1 ∩ S.sites.remainingPlane (closedDisk (3 / 4))) ∧
      (∀ q : Fin N, z q ∉ Z_fin) := by
  classical
  let K_s : Set ℂ := ⋃ p ∈ S.sites.sites, p.parametrize '' closedDisk (3 / 4)
  have hKs_cpt : IsCompact K_s :=
    S.sites.finite.isCompact_biUnion fun p _ => (isCompact_closedDisk _).image p.continuous_parametrize
  have hKs_lt1 : ∀ w ∈ K_s, ‖w‖ < 1 := by
    intro w hw
    rcases mem_iUnion₂.mp hw with ⟨p, hp, z, hz, rfl⟩
    have hdd : p.parametrize z ∈ p.doubleDisk :=
      ⟨z, closedDisk_mem.mpr (by linarith [closedDisk_mem.mp hz]), rfl⟩
    exact S.sites.norm_lt_one_on_doubleDisk hp hdd
  obtain ⟨r_hi, hr_lo, hr_lt1, hr_gt⟩ :
      ∃ r_hi : ℝ, 0 ≤ r_hi ∧ r_hi < 1 ∧ ∀ w ∈ K_s, ‖w‖ ≤ r_hi := by
    by_cases hne : K_s.Nonempty
    · obtain ⟨w₀, hw₀, hmax⟩ := hKs_cpt.exists_isMaxOn hne continuous_norm.continuousOn
      exact ⟨‖w₀‖, norm_nonneg w₀, hKs_lt1 w₀ hw₀, fun w hw => hmax hw⟩
    · exact ⟨0, le_rfl, zero_lt_one, fun w hw => (hne ⟨w, hw⟩).elim⟩
  let A : Set ℂ := ((↑) : ℝ → ℂ) '' Ioo r_hi 1
  have hA_inf : A.Infinite := (Ioo_infinite hr_lt1).image (Complex.ofReal_injective.injOn)
  have hA_sub : A ⊆ ball (0 : ℂ) 1 ∩ S.sites.remainingPlane (closedDisk (3 / 4)) := by
    rintro _ ⟨t, ⟨ht1, ht2⟩, rfl⟩
    refine ⟨mem_ball_zero_iff.mpr (by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]; exact ht2), ?_⟩
    rw [S.sites.remainingPlane_iff]; intro p hp hm
    have hle := hr_gt (t : ℂ) (mem_iUnion₂.mpr ⟨p, hp, ScaledDisk.mem_image_iff.mpr hm⟩)
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)] at hle
    linarith
  obtain ⟨s, hs_sub, hs_card⟩ := (hA_inf.sdiff hZ_fin).exists_subset_card_eq N
  let e : Fin N ≃ s := (s.equivFin.trans (finCongr hs_card)).symm
  refine ⟨fun q => (e q).1, fun q₁ q₂ h => e.injective (Subtype.ext h),
    fun q => hA_sub (hs_sub (e q).2).1, fun q => (hs_sub (e q).2).2⟩

omit [SecondCountableTopology M] in
private lemma sub1E_collar_nhds_of_bdy
    {K_obs : Set M} {b₁ b₂ : FramedDiskBoundary M K_obs}
    (D₁ : CInfFramedDisc b₁) (D₂ : CInfFramedDisc b₂)
    (hgerm : (D₁.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
      (D₂.extMap ∘ complexTwoToEuc4CLE_A8))
    {u : Euc2} (hu : ‖u‖ = 1) :
    discCoreMap4D D₁ =ᶠ[𝓝 u] discCoreMap4D D₂ := by
  obtain ⟨U, hU_mem, hU_eq⟩ := Filter.eventually_iff_exists_mem.mp hgerm
  obtain ⟨V, hV_open, hatt_V, hVU⟩ := mem_nhdsSet_iff_exists.mp hU_mem
  let φ : Euc2 → complexTwoSpace := fun v => (complexToEuc2CLE_A8.symm v, (0 : ℂ))
  have hφ_cont : Continuous φ := complexToEuc2CLE_A8.symm.continuous.prodMk continuous_const
  have hφu : φ u ∈ attachingCircle :=
    attachingCircle_iff.mpr ⟨by rw [complexToEuc2CLE_A8_symm_norm]; exact hu, rfl⟩
  have hnh : φ ⁻¹' V ∈ 𝓝 u := (hV_open.preimage hφ_cont).mem_nhds (hatt_V hφu)
  filter_upwards [hnh] with v hv
  have hEq := hU_eq (φ v) (hVU hv)
  change D₁.extMap (complexTwoToEuc4CLE_A8 (φ v)) = D₂.extMap (complexTwoToEuc4CLE_A8 (φ v)) at hEq
  have h4 : complexTwoToEuc4CLE_A8 (φ v) = euc2ProdToEuc4 (v, 0) := by
    simp [φ, complexTwoToEuc4CLE_A8_apply]
  simpa [discCoreMap4D, h4] using hEq

/-- Converts a nonzero Stage-3 `p1bStep2_surfaceOrientedSign4D` at `DS.z_patch x` (`x.1 ∈ OpenD2`)
into a nonzero 4D `manifoldTransverseSign4D` directly against `discCoreMap4D DS.F_patch`. -/
private lemma sub1E_surfSign_to_patchSign
    {l : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U l)
    (dec : SixLevelTowerDecomp T6.tower)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet)
    {K_other K_self : Set M} {N : ℕ}
    (DS : P1BStep3Stage3DualSpheres T6 dec i₁ i₂ K_other K_self N)
    {α : Euc2 → M} {y_D : Euc2} {x : ClosedD2} (hx_open : (x : Euc2) ∈ OpenD2)
    (hα_eq : α y_D = discCoreMap4D DS.F_patch x.1)
    (hsign : p1bStep2_surfaceOrientedSign4D P.orient (dec.r₃ i₁ i₂).surface T6.Φ α y_D
      ((dec.r₃ i₁ i₂).surface.sites.planeInclusion (DS.z_patch x)) ≠ 0) :
    manifoldTransverseSign4D P.orient α (discCoreMap4D DS.F_patch) y_D x.1 ≠ 0 := by
  let S3 := (dec.r₃ i₁ i₂).surface
  have hS3_W : S3.image ⊆ T6.W := sub1E_r3_image_sub_W T6 dec i₁ i₂
  have hzx := DS.z_props x
  have hzx_src : DS.z_patch x ∈ S3.sites.planeChartSource :=
    sub1E_remPlane_sub_planeChartSource S3 hzx.1.2
  rw [p1bStep2_surfaceOrientedSign4D_plane P.orient S3 T6.Φ α y_D hzx_src] at hsign
  let u₀ : Euc2 := complexToEuc2CLE_A8 (DS.z_patch x)
  obtain ⟨W_pl, inv_pl, r_norm, hr_pos, hW_o, hFW_o, hF_cd, hinv_cd, hleft, hright, _, hF_zero, hBox⟩ :=
    p1bStep2_framedSurface_planeChart S3 T6.openW T6.smooth T6.injective T6.regular hS3_W
      (K_pl := {u₀}) isCompact_singleton
      (fun u hu => by
        rw [mem_singleton_iff.mp hu]; dsimp [u₀]; rwa [complexToEuc2CLE_A8.symm_apply_apply])
      (fun u hu => by
        rw [mem_singleton_iff.mp hu]; dsimp [u₀]; rw [complexToEuc2CLE_A8_norm]
        exact (mem_ball_zero_iff.mp hzx.1.1).le)
  let F_pl : Euc4 → M := p1bStep2_planeChartMap S3 T6.Φ
  have hF0_eq : ∀ z : ℂ, F_pl (euc2ProdToEuc4 (complexToEuc2CLE_A8 z, 0)) =
      T6.Φ (S3.parametrization (S3.sites.planeInclusion z)) := fun z => by
    simp [F_pl, p1bStep2_planeChartMap, FramedSurface.parametrization, HandleSites.thickenedBase]
  have hu0_W : euc2ProdToEuc4 (u₀, 0) ∈ W_pl := hBox u₀ rfl 0 (by simpa using hr_pos)
  have hFx_eq : discCoreMap4D DS.F_patch x.1 = F_pl (euc2ProdToEuc4 (u₀, 0)) := by
    rw [discCoreMap4D_eq_core DS.F_patch x, hzx.2, hF0_eq]
  let φ : Euc2 → Euc2 := fun u => (euc4ToEuc2Prod (inv_pl (discCoreMap4D DS.F_patch u))).1
  have hφ_x : φ x.1 = u₀ := by
    dsimp only [φ]; rw [hFx_eq, hleft _ hu0_W, euc4ToEuc2Prod_euc2ProdToEuc4]
  have hcm_cd : ContMDiff (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D DS.F_patch) :=
    DS.F_patch.contMDiff_extMap.comp
      ((contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contMDiff)
  let U_x : Set Euc2 := OpenD2 ∩ (discCoreMap4D DS.F_patch) ⁻¹' (F_pl '' W_pl)
  have hUx_o : IsOpen U_x := isOpen_ball.inter (hFW_o.preimage hcm_cd.continuous)
  have hx_Ux : x.1 ∈ U_x := ⟨hx_open, by rw [mem_preimage, hFx_eq]; exact mem_image_of_mem F_pl hu0_W⟩
  have hF_nhds : discCoreMap4D DS.F_patch =ᶠ[𝓝 x.1]
      (fun u => F_pl (euc2ProdToEuc4 (u, 0))) ∘ φ := by
    filter_upwards [hUx_o.mem_nhds hx_Ux] with u hu
    have hu_cl : u ∈ ClosedD2 := ball_subset_closedBall hu.1
    obtain ⟨w, hwW, hwEq⟩ := hu.2
    have hinv_w : inv_pl (discCoreMap4D DS.F_patch u) = w := by rw [← hwEq, hleft w hwW]
    have hFu_img : discCoreMap4D DS.F_patch u ∈ T6.Φ '' S3.image := by
      rw [discCoreMap4D_eq_core DS.F_patch ⟨u, hu_cl⟩, (DS.z_props ⟨u, hu_cl⟩).2]
      exact mem_image_of_mem T6.Φ (mem_image_of_mem S3.parametrization
        (sub1E_planeInclusion_mem_regInt S3 (DS.z_props ⟨u, hu_cl⟩).1).1.1)
    have hzero : (euc4ToEuc2Prod w).2 = 0 := (hF_zero w hwW (by change F_pl w ∈ _; rw [hwEq]; exact hFu_img)).1
    have hw_rec : euc2ProdToEuc4 (φ u, 0) = w := by
      dsimp only [φ]; rw [hinv_w, ← hzero, euc2ProdToEuc4_euc4ToEuc2Prod]
    change discCoreMap4D DS.F_patch u = F_pl (euc2ProdToEuc4 (φ u, 0))
    rw [hw_rec, hwEq]
  have hφ_cd : ContDiffAt ℝ ∞ φ x.1 := by
    have h1 : ContMDiffAt (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (inv_pl ∘ discCoreMap4D DS.F_patch) x.1 :=
      (hinv_cd.contMDiffAt (hFW_o.mem_nhds hx_Ux.2)).comp x.1 hcm_cd.contMDiffAt
    exact (contDiff_fst.comp contDiff_euc4ToEuc2Prod).contDiffAt.comp x.1
      (contMDiffAt_iff_contDiffAt.mp h1)
  have hφ_diff : DifferentiableAt ℝ φ x.1 := hφ_cd.differentiableAt (by simp)
  -- Injectivity of `fderiv ℝ φ x.1` from `DS.F_bij`
  have hφ_inj : Function.Injective (fderiv ℝ φ x.1) := by
    let p₀ : M := discCoreMap4D DS.F_patch x.1
    let ch : M → Euc4 := chartAt Euc4 p₀
    let g₁ : Euc2 → Euc4 := ch ∘ discCoreMap4D DS.F_patch
    let g₂ : Euc2 → Euc4 := ch ∘ (fun u => F_pl (euc2ProdToEuc4 (u, 0)))
    have hg_ev : g₁ =ᶠ[𝓝 x.1] g₂ ∘ φ := hF_nhds.fun_comp ch
    have hch_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ch p₀ :=
      (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        ((chartAt Euc4 p₀).open_source.mem_nhds (mem_chart_source Euc4 p₀))
    have hg₂_diff : DifferentiableAt ℝ g₂ (φ x.1) := by
      have h_in : ContMDiffAt (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞
          (fun u => F_pl (euc2ProdToEuc4 (u, 0))) (φ x.1) := by
        have hW_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_pl (euc2ProdToEuc4 (φ x.1, 0)) :=
          hF_cd.contMDiffAt (hW_o.mem_nhds (by rw [hφ_x]; exact hu0_W))
        have hE_at : ContMDiffAt (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (fun u : Euc2 => euc2ProdToEuc4 (u, 0)) (φ x.1) :=
          (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contMDiff.contMDiffAt
        exact ContMDiffAt.comp (g := F_pl) (f := fun u : Euc2 => euc2ProdToEuc4 (u, 0)) (φ x.1) hW_at hE_at
      have h_at : ContMDiffAt (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ g₂ (φ x.1) :=
        hch_at.comp_of_eq h_in (by rw [hφ_x, ← hFx_eq])
      exact (contMDiffAt_iff_contDiffAt.mp h_at).differentiableAt (by simp)
    have hfd_eq : fderiv ℝ g₁ x.1 = (fderiv ℝ g₂ (φ x.1)).comp (fderiv ℝ φ x.1) := by
      rw [hg_ev.fderiv_eq, fderiv_comp x.1 hg₂_diff hφ_diff]
    have hExt_diff : DifferentiableAt ℝ (ch ∘ DS.F_patch.extMap) (handleToEuc4 (x, ⟨0, mem_closedBall_self zero_le_one⟩)) := by
      have h_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (ch ∘ DS.F_patch.extMap)
          (handleToEuc4 (x, ⟨0, mem_closedBall_self zero_le_one⟩)) :=
        hch_at.comp_of_eq DS.F_patch.contMDiff_extMap.contMDiffAt rfl
      exact (contMDiffAt_iff_contDiffAt.mp h_at).differentiableAt (by simp)
    let ι₂ : Euc2 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp (ContinuousLinearMap.id ℝ Euc2 |>.prod 0)
    have hg₁_eq : g₁ = (ch ∘ DS.F_patch.extMap) ∘ (ι₂ : Euc2 → Euc4) := by
      funext u; rfl
    have hιx : ι₂ x.1 = handleToEuc4 (x, ⟨0, mem_closedBall_self zero_le_one⟩) := rfl
    have hfd_g₁ : fderiv ℝ g₁ x.1 =
        (fderiv ℝ (ch ∘ DS.F_patch.extMap) (handleToEuc4 (x, ⟨0, mem_closedBall_self zero_le_one⟩))).comp ι₂ := by
      rw [hg₁_eq, fderiv_comp x.1 (by rwa [hιx]) ι₂.differentiableAt, ι₂.fderiv, hιx]
    have hbij := DS.F_bij (x, ⟨0, mem_closedBall_self zero_le_one⟩)
    intro v₁ v₂ hv
    have hcomp_eq : fderiv ℝ g₁ x.1 v₁ = fderiv ℝ g₁ x.1 v₂ := by
      rw [hfd_eq]; simp [ContinuousLinearMap.comp_apply, hv]
    rw [hfd_g₁] at hcomp_eq
    have hι : ι₂ v₁ = ι₂ v₂ := hbij.1 hcomp_eq
    have h1 := congrArg (fun z => (euc4ToEuc2Prod z).1) hι
    simpa [ι₂, euc2ProdToEuc4CLM] using h1
  have hdet_ne : LinearMap.det (fderiv ℝ φ x.1).toLinearMap ≠ 0 := by
    have hbij_φ : Function.Bijective (fderiv ℝ φ x.1).toLinearMap :=
      ⟨hφ_inj, LinearMap.injective_iff_surjective.mp hφ_inj⟩
    let eφ : Euc2 ≃ₗ[ℝ] Euc2 := LinearEquiv.ofBijective (fderiv ℝ φ x.1).toLinearMap hbij_φ
    have h1 : LinearMap.det (eφ.symm.toLinearMap * eφ.toLinearMap) = 1 := by
      have hm : eφ.symm.toLinearMap * eφ.toLinearMap = 1 := LinearMap.ext fun v => eφ.symm_apply_apply v
      rw [hm, map_one]
    rw [map_mul] at h1
    exact right_ne_zero_of_mul (h1.symm ▸ one_ne_zero)
  have hβ_diff : DifferentiableAt ℝ (chartAt Euc4 (α y_D) ∘ (fun u => F_pl (euc2ProdToEuc4 (u, 0)))) (φ x.1) := by
    have hch_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (α y_D)) (α y_D) :=
      (contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        ((chartAt Euc4 (α y_D)).open_source.mem_nhds (mem_chart_source Euc4 (α y_D)))
    have hW_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_pl (euc2ProdToEuc4 (φ x.1, 0)) :=
      hF_cd.contMDiffAt (hW_o.mem_nhds (by rw [hφ_x]; exact hu0_W))
    have hE_at : ContMDiffAt (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (fun u : Euc2 => euc2ProdToEuc4 (u, 0)) (φ x.1) :=
      (contDiff_euc2ProdToEuc4.comp (contDiff_id.prodMk contDiff_const)).contMDiff.contMDiffAt
    have h_in : ContMDiffAt (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞
        (fun u => F_pl (euc2ProdToEuc4 (u, 0))) (φ x.1) :=
      ContMDiffAt.comp (g := F_pl) (f := fun u : Euc2 => euc2ProdToEuc4 (u, 0)) (φ x.1) hW_at hE_at
    have h_at : ContMDiffAt (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞
        (chartAt Euc4 (α y_D) ∘ (fun u => F_pl (euc2ProdToEuc4 (u, 0)))) (φ x.1) :=
      hch_at.comp_of_eq h_in (by rw [hφ_x, ← hFx_eq, ← hα_eq])
    exact (contMDiffAt_iff_contDiffAt.mp h_at).differentiableAt (by simp)
  rw [manifoldTransverseSign4D_congr_nhds P.orient EventuallyEq.rfl hF_nhds,
    manifoldTransverseSign4D_comp_diffeo_right P.orient hβ_diff hφ_diff hdet_ne, hφ_x]
  split_ifs
  · simpa using hsign
  · simpa using neg_ne_zero.mpr hsign

/-- Compactness of `R3_out := T6.Φ '' S3.image \ DS.F_patch.core '' {u | u.1 ∈ OpenD2}`. -/
private lemma sub1E_R3_out_compact
    {l : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U l)
    (dec : SixLevelTowerDecomp T6.tower)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet)
    {K_other K_self : Set M} {N : ℕ}
    (DS : P1BStep3Stage3DualSpheres T6 dec i₁ i₂ K_other K_self N) :
    IsCompact (T6.Φ '' (dec.r₃ i₁ i₂).surface.image \
      DS.F_patch.core '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2}) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let S3 := (dec.r₃ i₁ i₂).surface
  have hS3_W : S3.image ⊆ T6.W := sub1E_r3_image_sub_W T6 dec i₁ i₂
  let K_z : Set Euc2 := (fun x : ClosedD2 => complexToEuc2CLE_A8 (DS.z_patch x)) '' univ
  have hKz_cpt : IsCompact K_z :=
    isCompact_univ.image (complexToEuc2CLE_A8.continuous.comp DS.z_cont)
  obtain ⟨W_pl, inv_pl, r_norm, hr_pos, hW_o, hFW_o, _, hinv_cd, hleft, hright, _, hF_zero, hBox⟩ :=
    p1bStep2_framedSurface_planeChart S3 T6.openW T6.smooth T6.injective T6.regular hS3_W hKz_cpt
      (by rintro _ ⟨x, _, rfl⟩; rw [complexToEuc2CLE_A8.symm_apply_apply]
          exact sub1E_remPlane_sub_planeChartSource S3 (DS.z_props x).1.2)
      (by rintro _ ⟨x, _, rfl⟩; rw [complexToEuc2CLE_A8_norm]
          exact (mem_ball_zero_iff.mp (DS.z_props x).1.1).le)
  let F_pl : Euc4 → M := p1bStep2_planeChartMap S3 T6.Φ
  have hF0_eq : ∀ z : ℂ, F_pl (euc2ProdToEuc4 (complexToEuc2CLE_A8 z, 0)) =
      T6.Φ (S3.parametrization (S3.sites.planeInclusion z)) := fun z => by
    simp [F_pl, p1bStep2_planeChartMap, FramedSurface.parametrization, HandleSites.thickenedBase]
  let O_z : Set ℂ := DS.z_patch '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2}
  let W_p : Set Euc4 := W_pl ∩ (fun z : Euc4 => complexToEuc2CLE_A8.symm (euc4ToEuc2Prod z).1) ⁻¹' O_z
  have hWp_o : IsOpen W_p :=
    hW_o.inter (DS.z_open_img.preimage
      (complexToEuc2CLE_A8.symm.continuous.comp (continuous_fst.comp contDiff_euc4ToEuc2Prod.continuous)))
  let U_A : Set M := (F_pl '' W_pl) ∩ inv_pl ⁻¹' W_p
  have hUA_o : IsOpen U_A := hinv_cd.continuousOn.isOpen_inter_preimage hFW_o hWp_o
  have hEq : T6.Φ '' S3.image \ DS.F_patch.core '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2} =
      T6.Φ '' S3.image \ U_A := by
    ext y; simp only [Set.mem_sdiff]
    refine and_congr_right fun hyS => not_congr ⟨?_, ?_⟩
    · rintro ⟨u, huo, rfl⟩
      have huW : euc2ProdToEuc4 (complexToEuc2CLE_A8 (DS.z_patch u), 0) ∈ W_pl :=
        hBox _ ⟨u, trivial, rfl⟩ 0 (by simpa using hr_pos)
      have hFu : DS.F_patch.core u = F_pl (euc2ProdToEuc4 (complexToEuc2CLE_A8 (DS.z_patch u), 0)) := by
        rw [(DS.z_props u).2, hF0_eq]
      rw [hFu]
      refine ⟨mem_image_of_mem F_pl huW, ?_⟩
      rw [mem_preimage, hleft _ huW]
      refine ⟨huW, ?_⟩
      change complexToEuc2CLE_A8.symm (euc4ToEuc2Prod (euc2ProdToEuc4 (complexToEuc2CLE_A8 (DS.z_patch u), 0))).1 ∈ O_z
      rw [euc4ToEuc2Prod_euc2ProdToEuc4, complexToEuc2CLE_A8.symm_apply_apply]
      exact ⟨u, huo, rfl⟩
    · rintro ⟨hyFW, hyWp⟩
      let w : Euc4 := inv_pl y
      have hwW : w ∈ W_pl := hyWp.1
      have hFw : F_pl w = y := hright y hyFW
      have hw2 : (euc4ToEuc2Prod w).2 = 0 := (hF_zero w hwW (by change F_pl w ∈ _; rw [hFw]; exact hyS)).1
      obtain ⟨u, huo, huEq⟩ := hyWp.2
      refine ⟨u, huo, ?_⟩
      have huEq' : DS.z_patch u = complexToEuc2CLE_A8.symm (euc4ToEuc2Prod w).1 := huEq
      rw [(DS.z_props u).2, ← hF0_eq, huEq', complexToEuc2CLE_A8.apply_symm_apply,
        ← hw2, euc2ProdToEuc4_euc4ToEuc2Prod, hFw]
  rw [hEq]
  exact (S3.isCompact_image.image_of_continuousOn (T6.smooth.continuousOn.mono hS3_W)).diff hUA_o

omit [SecondCountableTopology M] in
/-- Simultaneous linear normal compression `(u, v) ↦ (u, a • v)` of two `SmoothCap4D`s sharing
the same boundary `b_m` (`M0` and `Δ0`), pushing `range M0'.framing` into any open `V ⊇ range M0.core`
while preserving `discCoreMap4D` and `core` identically! -/
private lemma sub1E_pair_linearNormalCompress
    {K_obs : Set M} {b_m : FramedDiskBoundary M K_obs}
    (M0 Δ0 : SmoothCap4D b_m)
    {V : Set M} (hVo : IsOpen V) (hV : range M0.disc.core ⊆ V) :
    ∃ (b' : FramedDiskBoundary M K_obs) (M' Δ' : SmoothCap4D b'),
      range b'.map ⊆ range b_m.map ∧
      range M'.disc.framing ⊆ V ∧
      range M'.disc.framing ⊆ range M0.disc.framing ∧
      range Δ'.disc.framing ⊆ range Δ0.disc.framing ∧
      M'.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        M0.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∧
      Δ'.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆
        Δ0.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ∧
      M'.disc.framing '' {p : StandardHandle | 2 / 3 ≤ ‖(p.1 : Euc2)‖} ⊆
        M0.disc.framing '' {p : StandardHandle | 2 / 3 ≤ ‖(p.1 : Euc2)‖} ∧
      (Function.Injective M0.disc.framing → Function.Injective M'.disc.framing) ∧
      discCoreMap4D M'.disc = discCoreMap4D M0.disc ∧
      discCoreMap4D Δ'.disc = discCoreMap4D Δ0.disc ∧
      (∀ u : ClosedD2, M'.disc.core u = M0.disc.core u) ∧
      (∀ u : ClosedD2, Δ'.disc.core u = Δ0.disc.core u) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let S0 : Set Euc4 := (fun u : ClosedD2 => handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩)) '' univ
  have hS0_cpt : IsCompact S0 :=
    isCompact_univ.image (contDiff_euc2ProdToEuc4.continuous.comp
      (continuous_subtype_val.prodMk continuous_const))
  have hS0_sub : S0 ⊆ M0.disc.extMap ⁻¹' V := by
    rintro _ ⟨u, _, rfl⟩; rw [mem_preimage, M0.disc.extMap_eq]; exact hV ⟨u, rfl⟩
  obtain ⟨r_v, hrv_pos, hrv_sub⟩ := hS0_cpt.exists_thickening_subset_open
    (hVo.preimage M0.disc.contMDiff_extMap.continuous) hS0_sub
  let a : ℝ := min 1 (r_v / 2)
  have ha0 : 0 < a := lt_min zero_lt_one (half_pos hrv_pos)
  have ha1 : a ≤ 1 := min_le_left _ _
  have ha_lt : a < r_v := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hrv_pos)
  let hMap : StandardHandle → StandardHandle := fun p =>
    (p.1, ⟨a • p.2.1, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg ha0.le]
      nlinarith [mem_closedBall_zero_iff.mp p.2.2])⟩)
  have hhMap_cont : Continuous hMap := by
    have h2 : Continuous (fun p : StandardHandle => a • (p.2 : Euc2)) :=
      (continuous_const_smul a).comp (continuous_subtype_val.comp continuous_snd)
    exact continuous_fst.prodMk (h2.subtype_mk _)
  have hhMap_inj : Function.Injective hMap := fun p₁ p₂ h => by
    have h1 : p₁.1 = p₂.1 := by simpa [hMap] using congrArg Prod.fst h
    have h2 : a • (p₁.2 : Euc2) = a • (p₂.2 : Euc2) := by
      simpa [hMap] using congrArg (fun p : StandardHandle => (p.2 : Euc2)) h
    exact Prod.ext h1 (Subtype.ext (smul_right_injective Euc2 ha0.ne' h2))
  let attMap : attachingRegion → attachingRegion := fun q => ⟨hMap q.1, q.2⟩
  have hatt_emb : Topology.IsEmbedding attMap := by
    have : CompactSpace attachingRegion :=
      isCompact_iff_compactSpace.mp ((isClosed_sphere (x := (0 : Euc2)) (ε := 1)).preimage
        (continuous_subtype_val.comp continuous_fst)).isCompact
    exact ((Continuous.subtype_mk (hhMap_cont.comp continuous_subtype_val) _).isClosedEmbedding
      (fun _ _ h => Subtype.ext (hhMap_inj (congrArg Subtype.val h)))).isEmbedding
  let b' : FramedDiskBoundary M K_obs :=
    { map := b_m.map ∘ attMap
      isEmbedding := b_m.isEmbedding.comp hatt_emb
      disjoint_obstacle := b_m.disjoint_obstacle.mono_left (by
        rintro _ ⟨q, rfl⟩; exact ⟨attMap q, rfl⟩) }
  let L_a : Euc4 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp (euc4FstCLM.prod (a • euc4SndCLM))
  let L_inv : Euc4 →L[ℝ] Euc4 := euc2ProdToEuc4CLM.comp (euc4FstCLM.prod (a⁻¹ • euc4SndCLM))
  have hLa_inv : ∀ z : Euc4, L_inv (L_a z) = z := fun z => by
    change euc2ProdToEuc4 ((euc4ToEuc2Prod (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, a • (euc4ToEuc2Prod z).2))).1,
      a⁻¹ • (euc4ToEuc2Prod (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, a • (euc4ToEuc2Prod z).2))).2) = z
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, inv_mul_cancel₀ ha0.ne', one_smul, euc2ProdToEuc4_euc4ToEuc2Prod]
  have hLa_bij : Function.Bijective L_a := by
    refine ⟨fun z₁ z₂ h => by rw [← hLa_inv z₁, ← hLa_inv z₂, h], fun w => ⟨L_inv w, ?_⟩⟩
    change euc2ProdToEuc4 ((euc4ToEuc2Prod (euc2ProdToEuc4 ((euc4ToEuc2Prod w).1, a⁻¹ • (euc4ToEuc2Prod w).2))).1,
      a • (euc4ToEuc2Prod (euc2ProdToEuc4 ((euc4ToEuc2Prod w).1, a⁻¹ • (euc4ToEuc2Prod w).2))).2) = w
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, mul_inv_cancel₀ ha0.ne', one_smul, euc2ProdToEuc4_euc4ToEuc2Prod]
  have hLa_handle : ∀ p : StandardHandle, L_a (handleToEuc4 p) = handleToEuc4 (hMap p) := fun p => by
    change euc2ProdToEuc4 ((euc4ToEuc2Prod (euc2ProdToEuc4 (p.1.1, p.2.1))).1,
      a • (euc4ToEuc2Prod (euc2ProdToEuc4 (p.1.1, p.2.1))).2) = euc2ProdToEuc4 (p.1.1, a • p.2.1)
    rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  let mkCap : SmoothCap4D b_m → SmoothCap4D b' := fun C =>
    let d : CInfFramedDisc b' :=
      { framing := ⟨fun p => C.disc.framing (hMap p), C.disc.framing.continuous.comp hhMap_cont⟩
        agrees_boundary := fun q => C.disc.agrees_boundary (attMap q)
        disjoint_K := C.disc.disjoint_K.mono_left (by rintro _ ⟨p, rfl⟩; exact ⟨hMap p, rfl⟩)
        locally_injective := fun p => by
          obtain ⟨U, hUp, hUinj⟩ := C.disc.locally_injective (hMap p)
          exact ⟨hMap ⁻¹' U, hhMap_cont.continuousAt.preimage_mem_nhds hUp,
            fun p₁ hp₁ p₂ hp₂ h => hhMap_inj (hUinj hp₁ hp₂ h)⟩
        extMap := C.disc.extMap ∘ L_a
        contMDiff_extMap := C.disc.contMDiff_extMap.comp L_a.contDiff.contMDiff
        extMap_eq := fun p => by
          change C.disc.extMap (L_a (handleToEuc4 p)) = C.disc.framing (hMap p)
          rw [hLa_handle, C.disc.extMap_eq] }
    { disc := d
      bij_fderiv := fun p => by
        have hch_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
            (chartAt Euc4 (C.disc.extMap (handleToEuc4 (hMap p))) ∘ C.disc.extMap) (handleToEuc4 (hMap p)) :=
          ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
            ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source _ _))).comp _ C.disc.contMDiff_extMap.contMDiffAt
        have hdiff : DifferentiableAt ℝ (chartAt Euc4 (C.disc.extMap (handleToEuc4 (hMap p))) ∘ C.disc.extMap)
            (L_a (handleToEuc4 p)) := by
          rw [hLa_handle]; exact (contMDiffAt_iff_contDiffAt.mp hch_at).differentiableAt (by simp)
        have hEqf : (chartAt Euc4 (d.extMap (handleToEuc4 p)) ∘ d.extMap) =
            (chartAt Euc4 (C.disc.extMap (handleToEuc4 (hMap p))) ∘ C.disc.extMap) ∘ L_a := by
          funext z; simp [d, hLa_handle]
        rw [hEqf, fderiv_comp (handleToEuc4 p) hdiff L_a.differentiableAt, L_a.fderiv]
        have h1 := C.bij_fderiv (hMap p)
        rw [← hLa_handle p] at h1
        exact h1.comp hLa_bij
      open_disj_bdy := C.open_disj_bdy.mono
        (by rintro _ ⟨p, hp, rfl⟩; exact ⟨hMap p, hp, rfl⟩)
        (by rintro _ ⟨q, rfl⟩; exact ⟨attMap q, rfl⟩) }
  refine ⟨b', mkCap M0, mkCap Δ0,
    (by rintro _ ⟨q, rfl⟩; exact ⟨attMap q, rfl⟩), ?_,
    (by rintro _ ⟨p, rfl⟩; exact ⟨hMap p, rfl⟩),
    (by rintro _ ⟨p, rfl⟩; exact ⟨hMap p, rfl⟩),
    (by rintro _ ⟨p, hp, rfl⟩; exact ⟨hMap p, hp, rfl⟩),
    (by rintro _ ⟨p, hp, rfl⟩; exact ⟨hMap p, hp, rfl⟩),
    (by rintro _ ⟨p, hp, rfl⟩; exact ⟨hMap p, hp, rfl⟩),
    (fun hInj p₁ p₂ h => hhMap_inj (hInj h)), ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨p, rfl⟩
    change M0.disc.framing (hMap p) ∈ V
    rw [← M0.disc.extMap_eq]
    refine hrv_sub (Metric.mem_thickening_iff.mpr ⟨handleToEuc4 (p.1, ⟨0, mem_closedBall_self zero_le_one⟩),
      ⟨p.1, trivial, rfl⟩, ?_⟩)
    rw [dist_eq_norm]
    have hle := norm_euc2ProdToEuc4_sub_le p.1.1 (a • p.2.1) p.1.1 0
    rw [sub_self, norm_zero, zero_add, sub_zero, norm_smul, Real.norm_of_nonneg ha0.le] at hle
    have h2 : a * ‖p.2.1‖ ≤ a := by nlinarith [mem_closedBall_zero_iff.mp p.2.2]
    exact lt_of_le_of_lt (hle.trans h2) ha_lt
  · funext u; change M0.disc.extMap (L_a (euc2ProdToEuc4 (u, 0))) = M0.disc.extMap (euc2ProdToEuc4 (u, 0))
    congr 1; change euc2ProdToEuc4 ((euc4ToEuc2Prod (euc2ProdToEuc4 (u, 0))).1, a • (euc4ToEuc2Prod (euc2ProdToEuc4 (u, 0))).2) = _
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_zero]
  · funext u; change Δ0.disc.extMap (L_a (euc2ProdToEuc4 (u, 0))) = Δ0.disc.extMap (euc2ProdToEuc4 (u, 0))
    congr 1; change euc2ProdToEuc4 ((euc4ToEuc2Prod (euc2ProdToEuc4 (u, 0))).1, a • (euc4ToEuc2Prod (euc2ProdToEuc4 (u, 0))).2) = _
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_zero]
  · intro u; change M0.disc.framing (u, ⟨a • 0, _⟩) = M0.disc.framing (u, ⟨0, _⟩); simp
  · intro u; change Δ0.disc.framing (u, ⟨a • 0, _⟩) = Δ0.disc.framing (u, ⟨0, _⟩); simp

end Stage3Helpers

/-! ## Section 2 — Step 1: Slide All Stage-3 Hits onto Distinct Planar Points (`C → C_mid`) -/

section SlideAllToPlane

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

set_option maxHeartbeats 1600000 in
/-- Slides all `N` Stage-3 hits of `C` onto `N` distinct planar targets `z_mid : Fin N → ℂ`
in `ball (0 : ℂ) 1 ∩ S3.sites.remainingPlane (closedDisk (3 / 4))`, fixing `T6.Φ '' T6.W`ᶜ,
`K_other ∪ closure O_bdy ∪ OG.obstacleWExt`, and an open neighborhood `O_X ⊇ X_forbid`, while
preserving `P1BStep2GoodSurfaceHits`, exact `collar`, `balanced = 0`, and `dp_fin`. -/
private theorem sub1E_slide_all_to_plane
    {l : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U l)
    (dec : SixLevelTowerDecomp T6.tower)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet)
    {g_C : FramedCircle} {ψ_C : complexTwoSpace → M}
    {D_oC : ambientSelfMap} {U_modC : Set complexTwoSpace}
    (C : SwarmLevel4OutletDisk P.orient OG.obstacleWExt g_C ψ_C D_oC U_modC)
    (hC_hits : P1BStep2GoodSurfaceHits P.orient C.disc (dec.r₃ i₁ i₂).surface T6.Φ)
    {K_other X_forbid : Set M}
    (hK_cl : IsClosed K_other)
    (hK_disj_reg : Disjoint K_other
      (T6.Φ '' ((dec.r₃ i₁ i₂).surface.parametrization '' (dec.r₃ i₁ i₂).surface.sites.regularInterior)))
    (hX_fin : X_forbid.Finite) (hX_sub_K : X_forbid ⊆ K_other) :
    let S3 := (dec.r₃ i₁ i₂).surface
    ∃ (N : ℕ) (u_hit : Fin N → ClosedD2) (z_mid : Fin N → ℂ)
      (Φ_mid : SmoothDiffeo4D M)
      (C_mid : SwarmLevel4OutletDisk P.orient OG.obstacleWExt g_C ψ_C D_oC U_modC)
      (O_bdy O_X : Set M),
      Function.Injective u_hit ∧
      Function.Injective z_mid ∧
      IsOpen O_bdy ∧ IsCompact (closure O_bdy) ∧
      range C_mid.b.map ⊆ O_bdy ∧
      Disjoint (closure O_bdy) (T6.Φ '' S3.image) ∧
      IsOpen O_X ∧ X_forbid ⊆ O_X ∧
      (∀ x ∉ T6.Φ '' T6.W, Φ_mid x = x) ∧
      (∀ x ∈ K_other ∪ closure O_bdy ∪ OG.obstacleWExt, Φ_mid x = x) ∧
      (∀ x ∈ O_X, Φ_mid x = x) ∧
      (∀ u : Euc2, discCoreMap4D C_mid.disc.disc u = Φ_mid (discCoreMap4D C.disc.disc u)) ∧
      (∀ u : ClosedD2, C_mid.disc.disc.core u = Φ_mid (C.disc.disc.core u)) ∧
      (∀ q : Fin N, z_mid q ∈ ball (0 : ℂ) 1 ∩ S3.sites.remainingPlane (closedDisk (3 / 4))) ∧
      (∀ u : ClosedD2, C_mid.disc.disc.core u ∈ T6.Φ '' S3.image ↔ u ∈ range u_hit) ∧
      (∀ q : Fin N,
        (u_hit q : Euc2) ∈ OpenD2 ∧
        (∀ v : ClosedD2, C_mid.disc.disc.core v = C_mid.disc.disc.core (u_hit q) → v = u_hit q) ∧
        C_mid.disc.disc.core (u_hit q) = T6.Φ (S3.parametrization (S3.sites.planeInclusion (z_mid q))) ∧
        p1bStep2_surfaceOrientedSign4D P.orient S3 T6.Φ (discCoreMap4D C_mid.disc.disc)
          (u_hit q).1 (S3.sites.planeInclusion (z_mid q)) ≠ 0) ∧
      P1BStep2GoodSurfaceHits P.orient C_mid.disc S3 T6.Φ := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  let S3 := (dec.r₃ i₁ i₂).surface
  have hS3_W : S3.image ⊆ T6.W := sub1E_r3_image_sub_W T6 dec i₁ i₂
  have hS3_cpt : IsCompact (T6.Φ '' S3.image) :=
    S3.isCompact_image.image_of_continuousOn (T6.smooth.continuousOn.mono hS3_W)
  have hObs_disj_W : Disjoint OG.obstacleWExt (T6.Φ '' T6.W) :=
    Set.disjoint_left.mpr fun _ hO hW => H5.U_sub_ext l (T6.image_sub hW) hO
  -- Compress boundary `range b.map` into open compact-closure `O_bdy` disjoint from `T6.Φ '' S3.image`.
  let B_core : Set M := C.disc.disc.core '' {u : ClosedD2 | ‖(u : Euc2)‖ = 1}
  have hBcore_cpt : IsCompact B_core :=
    (isClosed_eq continuous_subtype_val.norm continuous_const).isCompact.image C.disc.disc.core.continuous
  have hBcore_disj : B_core ⊆ (T6.Φ '' S3.image)ᶜ := by
    rintro _ ⟨u, hu1, rfl⟩ hmem
    have hlt := mem_ball_zero_iff.mp (hC_hits.2 u hmem).1
    have hu1' : ‖(u : Euc2)‖ = 1 := hu1
    linarith
  obtain ⟨O_bdy, hObdy_o, hBcore_O, hObdy_cl_sub, hObdy_cl_cpt⟩ :=
    exists_open_between_and_isCompact_closure hBcore_cpt hS3_cpt.isClosed.isOpen_compl hBcore_disj
  have hObdy_disj : Disjoint (closure O_bdy) (T6.Φ '' S3.image) :=
    Set.disjoint_left.mpr fun _ h1 h2 => hObdy_cl_sub h1 h2
  obtain ⟨C0, _, hC0_bdy, _, _, hC0_cm, hC0_core⟩ :=
    p1bStep3_sub1E_outletDisk_compressNormal_open_and_bdy C isOpen_univ (subset_univ _) hObdy_o hBcore_O
  have hC0_hits : P1BStep2GoodSurfaceHits P.orient C0.disc S3 T6.Φ := by
    refine ⟨?_, ?_⟩
    · convert hC_hits.1 using 1; ext u; simp [S3, hC0_core]
    · intro u hu; rw [hC0_core] at hu
      obtain ⟨ho, hsimp, x, hx_reg, hx_eq, hsg⟩ := hC_hits.2 u hu
      exact ⟨ho, fun v hv => hsimp v (by simpa [hC0_core] using hv),
        x, hx_reg, hx_eq.trans (hC0_core u).symm, by simpa [hC0_cm] using hsg⟩
  -- Enumerate initial hits
  let S_hits : Finset ClosedD2 := hC0_hits.1.toFinset
  let N : ℕ := S_hits.card
  let eH : Fin N ≃ S_hits := S_hits.equivFin.symm
  let u_hit : Fin N → ClosedD2 := fun q => (eH q).1
  have hu_inj : Function.Injective u_hit := fun q₁ q₂ h => eH.injective (Subtype.ext h)
  have hu_iff : ∀ u : ClosedD2, C0.disc.disc.core u ∈ T6.Φ '' S3.image ↔ u ∈ range u_hit := fun u => by
    constructor
    · intro hu; exact ⟨eH.symm ⟨u, hC0_hits.1.mem_toFinset.mpr hu⟩, by simp [u_hit]⟩
    · rintro ⟨q, rfl⟩; exact hC0_hits.1.mem_toFinset.mp (eH q).2
  -- Pick `N` distinct planar target points `z_mid` avoiding all initial hits
  let ψ_pl : ℂ → M := fun z => T6.Φ (S3.parametrization (S3.sites.planeInclusion z))
  let U_pl : Set ℂ := ball (0 : ℂ) 1 ∩ S3.sites.remainingPlane (closedDisk (3 / 4))
  have hψ_inj : InjOn ψ_pl U_pl := fun a ha b hb heq => by
    have ha_r := sub1E_planeInclusion_mem_regInt S3 ha
    have hb_r := sub1E_planeInclusion_mem_regInt S3 hb
    have h1 := T6.injective (hS3_W (mem_image_of_mem _ ha_r.1.1)) (hS3_W (mem_image_of_mem _ hb_r.1.1)) heq
    have h2 := S3.embeddingOn_parametrization.injOn ha_r.1.1 hb_r.1.1 h1
    exact S3.sites.diffeoOn_planeInclusion.injOn
      (sub1E_remPlane_sub_planeChartSource S3 ha.2) (sub1E_remPlane_sub_planeChartSource S3 hb.2) h2
  let Z_init : Set ℂ := U_pl ∩ ψ_pl ⁻¹' (range C0.disc.disc.core ∩ T6.Φ '' S3.image)
  have hInit_fin : (range C0.disc.disc.core ∩ T6.Φ '' S3.image).Finite := by
    apply (hC0_hits.1.image C0.disc.disc.core).subset
    rintro _ ⟨⟨u, rfl⟩, huS⟩; exact ⟨u, huS, rfl⟩
  have hZinit_fin : Z_init.Finite :=
    Set.Finite.of_finite_image (hInit_fin.subset (by rintro _ ⟨z, hz, rfl⟩; exact hz.2))
      (hψ_inj.mono inter_subset_left)
  obtain ⟨z_mid, hz_inj, hz_Upl, hz_nInit⟩ := sub1E_exists_injective_in_Upl S3 N hZinit_fin
  have hz_nCore0 : ∀ q : Fin N, ψ_pl (z_mid q) ∉ range C0.disc.disc.core := fun q hm =>
    hz_nInit q ⟨hz_Upl q, hm, mem_image_of_mem T6.Φ (mem_image_of_mem S3.parametrization
      (sub1E_planeInclusion_mem_regInt S3 (hz_Upl q)).1.1)⟩
  let Z_prot : Set M := K_other ∪ closure O_bdy ∪ OG.obstacleWExt
  have hZ_cl : IsClosed Z_prot := (hK_cl.union isClosed_closure).union OG.isClosed_obstacleWExt
  have hZ_disj_reg : Disjoint (closure Z_prot) (T6.Φ '' (S3.parametrization '' S3.sites.regularInterior)) := by
    rw [hZ_cl.closure_eq]
    refine (hK_disj_reg.union_left (hObdy_disj.mono_right ?_)).union_left (hObs_disj_W.mono_right ?_)
    · exact image_mono (image_mono (by exact fun x hx => hx.1.1))
    · exact image_mono ((image_mono (by exact fun x hx => hx.1.1)).trans hS3_W)
  have hZ_disj_pl : Disjoint (closure Z_prot)
      (T6.Φ '' (S3.parametrization '' (S3.sites.planeInclusion '' U_pl))) :=
    hZ_disj_reg.mono_right (image_mono (image_mono (by rintro _ ⟨z, hz, rfl⟩; exact sub1E_planeInclusion_mem_regInt S3 hz)))
  have hZ_disj_tor : ∀ p ∈ S3.sites.sites, Disjoint (closure Z_prot)
      (T6.Φ '' (S3.parametrization '' (S3.sites.torusInclusion p ''
        (torusParam '' (openUnitSquare \ punctureDisk.parametrize '' closedDisk (1 / 2)))))) := fun p hp =>
    hZ_disj_reg.mono_right (image_mono (image_mono (by
      rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩; exact sub1E_torusInclusion_mem_regInt S3 hp hw)))
  -- Induct `m = 0 .. N` sliding `u_hit 0, ..., u_hit (m - 1)` onto `z_mid 0, ..., z_mid (m - 1)`.
  have hInd : ∀ m : ℕ, m ≤ N →
      ∃ (Φ_m : SmoothDiffeo4D M) (C_m : SmoothCap4D C0.b) (O_Xm : Set M),
        IsOpen O_Xm ∧ X_forbid ⊆ O_Xm ∧
        (∀ x ∉ T6.Φ '' T6.W, Φ_m x = x) ∧
        (∀ x ∈ Z_prot, Φ_m x = x) ∧
        (∀ x ∈ O_Xm, Φ_m x = x) ∧
        (∀ u : Euc2, discCoreMap4D C_m.disc u = Φ_m (discCoreMap4D C0.disc.disc u)) ∧
        (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
          discCoreMap4D C_m.disc u = discCoreMap4D C_m.disc v → ‖u‖ < 1 ∧ ‖v‖ < 1) ∧
        (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
          discCoreMap4D C_m.disc u = discCoreMap4D C_m.disc v →
          IsManifoldTransverseAt 4 (discCoreMap4D C_m.disc) (discCoreMap4D C_m.disc) u v) ∧
        (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
          discCoreMap4D C_m.disc u = discCoreMap4D C_m.disc v →
          discCoreMap4D C_m.disc u = discCoreMap4D C_m.disc w → u = v ∨ u = w ∨ v = w) ∧
        discSelfInterSignSum P.orient C_m.disc = 0 ∧
        ((C_m.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
          (C0.disc.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
        (∀ u : ClosedD2, C_m.disc.core u ∈ T6.Φ '' S3.image ↔ u ∈ range u_hit) ∧
        (∀ q : Fin N, q.1 < m →
          C_m.disc.core (u_hit q) = ψ_pl (z_mid q) ∧
          p1bStep2_surfaceOrientedSign4D P.orient S3 T6.Φ (discCoreMap4D C_m.disc)
            (u_hit q).1 (S3.sites.planeInclusion (z_mid q)) ≠ 0) ∧
        (∀ q : Fin N, m ≤ q.1 →
          C_m.disc.core (u_hit q) = C0.disc.disc.core (u_hit q) ∧
          discCoreMap4D C_m.disc =ᶠ[𝓝 (u_hit q).1] discCoreMap4D C0.disc.disc) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨SmoothDiffeo4D.refl M, C0.disc, univ, isOpen_univ, subset_univ _,
        fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl,
        C0.dp_open, C0.transverse, C0.no_triple, C0.balanced, EventuallyEq.rfl, hu_iff,
        fun q hq => (Nat.not_lt_zero _ hq).elim, fun q _ => ⟨rfl, EventuallyEq.rfl⟩⟩
    | succ m ih =>
      intro hm_le
      have hm_lt : m < N := Nat.lt_of_succ_le hm_le
      obtain ⟨Φ_m, C_m, O_Xm, hOXm_o, hX_OXm, hΦm_out, hΦm_Z, hΦm_OXm, hCm_pt,
        hdp_m, htr_m, hnt_m, hbal_m, hgerm_m, hHit_m, hDone_m, hRem_m⟩ := ih (Nat.le_of_lt hm_lt)
      have hCm_core : ∀ u : ClosedD2, C_m.disc.core u = Φ_m (C0.disc.disc.core u) := fun u => by
        rw [← discCoreMap4D_eq_core C_m.disc u, hCm_pt u.1, discCoreMap4D_eq_core C0.disc.disc u]
      let q : Fin N := ⟨m, hm_lt⟩
      have hq_hit0 : C0.disc.disc.core (u_hit q) ∈ T6.Φ '' S3.image := (hu_iff _).mpr ⟨q, rfl⟩
      obtain ⟨_, _, x₀, hx₀_reg, hx₀_eq, hsg₀⟩ := hC0_hits.2 (u_hit q) hq_hit0
      have hq_cur : C_m.disc.core (u_hit q) = T6.Φ (S3.parametrization x₀) :=
        (hRem_m q le_rfl).1.trans hx₀_eq.symm
      have hq_sign_m : p1bStep2_surfaceOrientedSign4D P.orient S3 T6.Φ (discCoreMap4D C_m.disc)
          (u_hit q).1 x₀ ≠ 0 := by
        rwa [p1bStep2_surfaceOrientedSign4D_congr_nhds_gen P.orient S3 T6.Φ x₀ (hRem_m q le_rfl).2]
      let p_pt : M := T6.Φ (S3.parametrization x₀)
      let q_pt : M := ψ_pl (z_mid q)
      let S_cur : Set M := range C_m.disc.core ∩ T6.Φ '' S3.image
      have hScur_eq : S_cur = (fun q' : Fin N => C_m.disc.core (u_hit q')) '' univ := by
        ext y; constructor
        · rintro ⟨⟨u, rfl⟩, huS⟩; obtain ⟨q', rfl⟩ := (hHit_m u).mp huS; exact ⟨q', trivial, rfl⟩
        · rintro ⟨q', _, rfl⟩; exact ⟨⟨u_hit q', rfl⟩, (hHit_m (u_hit q')).mpr ⟨q', rfl⟩⟩
      have hScur_fin : S_cur.Finite := by rw [hScur_eq]; exact finite_univ.image _
      let X_step : Set M := X_forbid ∪ (S_cur \ {p_pt})
      have hXstep_fin : X_step.Finite := hX_fin.union (hScur_fin.subset sdiff_subset)
      have hp_nX : p_pt ∉ X_step := by
        rintro (h1 | ⟨_, h2⟩)
        · exact Set.disjoint_left.mp hK_disj_reg (hX_sub_K h1) ⟨_, ⟨x₀, hx₀_reg, rfl⟩, rfl⟩
        · exact h2 rfl
      have hq_nScur : q_pt ∉ S_cur := by
        rw [hScur_eq]; rintro ⟨q', _, hEq⟩
        by_cases hlt : q'.1 < m
        · have h1 := (hDone_m q' hlt).1
          have h2 : z_mid q' = z_mid q := hψ_inj (hz_Upl q') (hz_Upl q) (h1.symm.trans hEq)
          have h3 := congrArg Fin.val (hz_inj h2); dsimp [q] at h3; omega
        · have h1 := (hRem_m q' (not_lt.mp hlt)).1
          exact hz_nCore0 q ⟨u_hit q', h1.symm.trans hEq⟩
      have hq_nX : q_pt ∉ X_step := by
        rintro (h1 | ⟨h2, _⟩)
        · exact Set.disjoint_left.mp hK_disj_reg (hX_sub_K h1)
            ⟨_, ⟨_, sub1E_planeInclusion_mem_regInt S3 (hz_Upl q), rfl⟩, rfl⟩
        · exact hq_nScur h2
      obtain ⟨Φ_s, C_next, O_Xs, hOXs_o, hXs_OXs, hΦs_out, hΦs_Z, hΦs_OXs, hΦs_p,
        _, _, _, hCn_pt, hCn_hit, hdp_n, htr_n, hnt_n, hbal_n, hgerm_n, hsign_n⟩ :=
        p1bStep2_slide_surface_to_plane P.orient C_m S3 T6.openW T6.smooth T6.injective T6.regular
          hS3_W hx₀_reg (hz_Upl q).1 (hz_Upl q).2 (fun _ => openUnitSquare)
          (fun _ _ => (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_Ioo.preimage Complex.continuous_im))
          (fun _ _ => fun a ha b hb s t hs ht hst => by
            simp only [openUnitSquare, mem_ofPred_eq, mem_Ioo, Complex.add_re, Complex.add_im,
              Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
              zero_mul, sub_zero, add_zero] at ha hb ⊢
            have h1 := lt_min ha.1.1 hb.1.1
            have h2 := max_lt ha.1.2 hb.1.2
            have h3 := lt_min ha.2.1 hb.2.1
            have h4 := max_lt ha.2.2 hb.2.2
            refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
            · nlinarith [min_le_left a.re b.re, min_le_right a.re b.re]
            · nlinarith [le_max_left a.re b.re, le_max_right a.re b.re]
            · nlinarith [min_le_left a.im b.im, min_le_right a.im b.im]
            · nlinarith [le_max_left a.im b.im, le_max_right a.im b.im])
          (fun _ _ => Subset.rfl)
          (fun _ _ => by rintro _ ⟨θ, hθ, rfl⟩; exact punctureDisk_mem_openUnitSquare ((mem_sphere_zero_iff_norm.mp hθ).le.trans (by norm_num)))
          (fun _ _ _ hw _ => hw.1)
          T6.openV (image_mono hS3_W) hObdy_o hC0_bdy
          (subset_closure.trans (subset_union_right.trans subset_union_left))
          subset_union_right hXstep_fin hZ_disj_pl hZ_disj_tor
          ⟨⟨u_hit q, hq_cur⟩, mem_image_of_mem T6.Φ (mem_image_of_mem S3.parametrization hx₀_reg.1.1)⟩
          subset_union_right hp_nX hq_nX hdp_m htr_m hnt_m
      have hCn_core : ∀ u : ClosedD2, C_next.disc.core u = Φ_s (C_m.disc.core u) := fun u => by
        rw [← discCoreMap4D_eq_core C_next.disc u, hCn_pt u.1, discCoreMap4D_eq_core C_m.disc u]
      have hOther_fix : ∀ q' : Fin N, q' ≠ q →
          C_m.disc.core (u_hit q') ∈ O_Xs := fun q' hne => by
        refine hXs_OXs (Or.inr ⟨⟨⟨u_hit q', rfl⟩, (hHit_m (u_hit q')).mpr ⟨q', rfl⟩⟩, fun hEq => hne ?_⟩)
        have hEq' : C_m.disc.core (u_hit q') = C_m.disc.core (u_hit q) :=
          (mem_singleton_iff.mp hEq).trans hq_cur.symm
        have hEq0 : C0.disc.disc.core (u_hit q') = C0.disc.disc.core (u_hit q) :=
          Φ_m.injective ((hCm_core (u_hit q')).symm.trans (hEq'.trans (hCm_core (u_hit q))))
        exact hu_inj ((hC0_hits.2 (u_hit q) hq_hit0).2.1 (u_hit q') hEq0)
      refine ⟨Φ_m.trans Φ_s, C_next, O_Xm ∩ O_Xs, hOXm_o.inter hOXs_o,
        subset_inter hX_OXm (subset_union_left.trans hXs_OXs),
        fun x hx => by change Φ_s (Φ_m x) = x; rw [hΦm_out x hx, hΦs_out x hx],
        fun x hx => by change Φ_s (Φ_m x) = x; rw [hΦm_Z x hx, hΦs_Z x hx],
        fun x hx => by change Φ_s (Φ_m x) = x; rw [hΦm_OXm x hx.1, hΦs_OXs x hx.2],
        fun u => by change discCoreMap4D C_next.disc u = Φ_s (Φ_m (discCoreMap4D C0.disc.disc u)); rw [hCn_pt u, hCm_pt u],
        hdp_n, htr_n, hnt_n, hbal_n.trans hbal_m, hgerm_n.trans hgerm_m, ?_, ?_, ?_⟩
      · intro u
        constructor
        · intro hu
          have hmem : C_next.disc.core u ∈ (S_cur \ {p_pt}) ∪ {q_pt} := hCn_hit ▸ ⟨⟨u, rfl⟩, hu⟩
          rcases hmem with ⟨hSc, hnp⟩ | hEq
          · have hEq' : Φ_s (C_m.disc.core u) = Φ_s (C_next.disc.core u) := by
              rw [hΦs_OXs _ (hXs_OXs (Or.inr ⟨hSc, hnp⟩)), hCn_core]
            have hcu : C_m.disc.core u = C_next.disc.core u := Φ_s.injective hEq'
            exact (hHit_m u).mp (hcu ▸ hu)
          · have hcu : C_m.disc.core u = p_pt := Φ_s.injective ((hCn_core u).symm.trans (hEq.trans hΦs_p.symm))
            exact (hHit_m u).mp (hcu ▸ mem_image_of_mem T6.Φ (mem_image_of_mem S3.parametrization hx₀_reg.1.1))
        · rintro ⟨q', rfl⟩
          by_cases hEq : q' = q
          · subst hEq; rw [hCn_core, hq_cur, hΦs_p]
            exact mem_image_of_mem T6.Φ (mem_image_of_mem S3.parametrization
              (sub1E_planeInclusion_mem_regInt S3 (hz_Upl q)).1.1)
          · rw [hCn_core, hΦs_OXs _ (hOther_fix q' hEq)]
            exact (hHit_m (u_hit q')).mpr ⟨q', rfl⟩
      · intro q' hq'
        by_cases hEq : q' = q
        · subst hEq
          refine ⟨(hCn_core (u_hit q)).trans ((congrArg Φ_s hq_cur).trans hΦs_p), ?_⟩
          have hEq_cm : discCoreMap4D C_m.disc (u_hit q).1 = p_pt :=
            (discCoreMap4D_eq_core C_m.disc (u_hit q)).trans hq_cur
          rw [hsign_n (u_hit q).1 (u_hit q).2 hEq_cm]
          exact hq_sign_m
        · have hlt : q'.1 < m := by
            have : q'.1 ≠ m := fun h => hEq (Fin.ext h)
            omega
          have hO := hOther_fix q' hEq
          have hev : discCoreMap4D C_next.disc =ᶠ[𝓝 (u_hit q').1] discCoreMap4D C_m.disc :=
            (Filter.EventuallyEq.of_eq (funext hCn_pt)).trans
              (p1bStep2_diffeo_ev_eq_at C_m Φ_s hOXs_o hΦs_OXs hO)
          refine ⟨(hCn_core (u_hit q')).trans ((hΦs_OXs _ hO).trans (hDone_m q' hlt).1), ?_⟩
          rw [p1bStep2_surfaceOrientedSign4D_congr_nhds_gen P.orient S3 T6.Φ _ hev]
          exact (hDone_m q' hlt).2
      · intro q' hq'
        have hne : q' ≠ q := fun h => by have := congrArg Fin.val h; dsimp [q] at this; omega
        have hO := hOther_fix q' hne
        have hev : discCoreMap4D C_next.disc =ᶠ[𝓝 (u_hit q').1] discCoreMap4D C_m.disc :=
          (Filter.EventuallyEq.of_eq (funext hCn_pt)).trans
            (p1bStep2_diffeo_ev_eq_at C_m Φ_s hOXs_o hΦs_OXs hO)
        exact ⟨(hCn_core (u_hit q')).trans ((hΦs_OXs _ hO).trans (hRem_m q' (Nat.le_of_succ_le hq')).1),
          hev.trans (hRem_m q' (Nat.le_of_succ_le hq')).2⟩
  obtain ⟨Φ_mid, C_N, O_X, hOX_o, hX_OX, hΦ_out, hΦ_Z, hΦ_OX, hCN_pt,
    hdp_N, htr_N, hnt_N, hbal_N, hgerm_N, hHit_N, hDone_N, _⟩ := hInd N le_rfl
  let C_mid : SwarmLevel4OutletDisk P.orient OG.obstacleWExt g_C ψ_C D_oC U_modC :=
    { b := C0.b
      disc := C_N
      dp_open := hdp_N
      transverse := htr_N
      no_triple := hnt_N
      balanced := hbal_N
      collar := C0.collar.trans hgerm_N.symm
      D_diffeo := C0.D_diffeo
      D_germ := C0.D_germ
      model_open := C0.model_open
      model_disk := C0.model_disk }
  have hCmid_cm : ∀ u : Euc2, discCoreMap4D C_mid.disc.disc u = Φ_mid (discCoreMap4D C.disc.disc u) := fun u => by
    change discCoreMap4D C_N.disc u = _; rw [hCN_pt u, hC0_cm]
  have hCmid_core : ∀ u : ClosedD2, C_mid.disc.disc.core u = Φ_mid (C.disc.disc.core u) := fun u => by
    rw [← discCoreMap4D_eq_core C_mid.disc.disc u, hCmid_cm u.1, discCoreMap4D_eq_core C.disc.disc u]
  have hDone_full : ∀ q : Fin N,
      (u_hit q : Euc2) ∈ OpenD2 ∧
      (∀ v : ClosedD2, C_mid.disc.disc.core v = C_mid.disc.disc.core (u_hit q) → v = u_hit q) ∧
      C_mid.disc.disc.core (u_hit q) = ψ_pl (z_mid q) ∧
      p1bStep2_surfaceOrientedSign4D P.orient S3 T6.Φ (discCoreMap4D C_mid.disc.disc)
        (u_hit q).1 (S3.sites.planeInclusion (z_mid q)) ≠ 0 := fun q => by
    have h0 := hC0_hits.2 (u_hit q) ((hu_iff _).mpr ⟨q, rfl⟩)
    refine ⟨h0.1, fun v hv => h0.2.1 v ?_, (hDone_N q q.2).1, (hDone_N q q.2).2⟩
    have hv' : C.disc.disc.core v = C.disc.disc.core (u_hit q) :=
      Φ_mid.injective ((hCmid_core v).symm.trans (hv.trans (hCmid_core (u_hit q))))
    rw [hC0_core, hC0_core]; exact hv'
  have hGood_mid : P1BStep2GoodSurfaceHits P.orient C_mid.disc S3 T6.Φ := by
    refine ⟨?_, ?_⟩
    · have hEq : {u : ClosedD2 | C_mid.disc.disc.core u ∈ T6.Φ '' S3.image} = range u_hit := by
        ext u; exact hHit_N u
      rw [hEq]; exact finite_range u_hit
    · intro u hu
      obtain ⟨q, rfl⟩ := (hHit_N u).mp hu
      obtain ⟨ho, hsimp, heq, hsg⟩ := hDone_full q
      exact ⟨ho, hsimp, S3.sites.planeInclusion (z_mid q),
        sub1E_planeInclusion_mem_regInt S3 (hz_Upl q), heq.symm, hsg⟩
  exact ⟨N, u_hit, z_mid, Φ_mid, C_mid, O_bdy, O_X, hu_inj, hz_inj, hObdy_o, hObdy_cl_cpt,
    hC0_bdy, hObdy_disj, hOX_o, hX_OX, hΦ_out, hΦ_Z, hΦ_OX, hCmid_cm, hCmid_core,
    hz_Upl, hHit_N, hDone_full, hGood_mid⟩

end SlideAllToPlane

/-! ## Section 3 — Step 2: Slide Planar Hits into Flat Patch `F_patch` Avoiding Dual-Sphere Balls -/

section SlidePlaneToPatch

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

/-- Single-step planar slide avoiding site disks and `N` round guard balls `closedBall (z_c q) r_z`,
fixing `T6.Φ '' T6.W`ᶜ, closed `Z_prot2`, and an open neighborhood of finite `X_step`. -/
private theorem sub1E_slide_plane_one
    {l : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U l)
    (dec : SixLevelTowerDecomp T6.tower)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet)
    {b : FramedDiskBoundary M OG.obstacleWExt} (C_cur : SmoothCap4D b)
    {O_bdy Z_prot2 : Set M}
    (hObdy_o : IsOpen O_bdy) (hObdy_bdy : range b.map ⊆ O_bdy)
    (hO_Z : O_bdy ⊆ Z_prot2) (hK_Z : OG.obstacleWExt ⊆ Z_prot2)
    {N : ℕ} (z_c : Fin N → ℂ) {r_z : ℝ} (hrz_pos : 0 < r_z)
    (hB_sub : ∀ q : Fin N, closedBall (z_c q) r_z ⊆
      ball (0 : ℂ) 1 ∩ (dec.r₃ i₁ i₂).surface.sites.remainingPlane (closedDisk (3 / 4)))
    (hB_pw : Pairwise fun q₁ q₂ : Fin N => Disjoint (closedBall (z_c q₁) r_z) (closedBall (z_c q₂) r_z))
    (hZ2_disj_arc : ∀ z ∈ ball (0 : ℂ) 1 ∩ (dec.r₃ i₁ i₂).surface.sites.remainingPlane (closedDisk (3 / 4)),
      (∀ q : Fin N, z ∉ closedBall (z_c q) r_z) →
      T6.Φ ((dec.r₃ i₁ i₂).surface.parametrization ((dec.r₃ i₁ i₂).surface.sites.planeInclusion z)) ∉ closure Z_prot2)
    {z₀ z₁ : ℂ} (hne : z₀ ≠ z₁)
    (hz₀ : z₀ ∈ ball (0 : ℂ) 1 ∩ (dec.r₃ i₁ i₂).surface.sites.remainingPlane (closedDisk (3 / 4)))
    (hz₁ : z₁ ∈ ball (0 : ℂ) 1 ∩ (dec.r₃ i₁ i₂).surface.sites.remainingPlane (closedDisk (3 / 4)))
    (hz₀_nB : ∀ q : Fin N, z₀ ∉ closedBall (z_c q) r_z)
    (hz₁_nB : ∀ q : Fin N, z₁ ∉ closedBall (z_c q) r_z)
    {X_step : Set M} (hXs_fin : X_step.Finite)
    (hp_mem : T6.Φ ((dec.r₃ i₁ i₂).surface.parametrization ((dec.r₃ i₁ i₂).surface.sites.planeInclusion z₀)) ∈
      range C_cur.disc.core ∩ T6.Φ '' (dec.r₃ i₁ i₂).surface.image)
    (hOther_X : (range C_cur.disc.core ∩ T6.Φ '' (dec.r₃ i₁ i₂).surface.image) \
      {T6.Φ ((dec.r₃ i₁ i₂).surface.parametrization ((dec.r₃ i₁ i₂).surface.sites.planeInclusion z₀))} ⊆ X_step)
    (hp_nX : T6.Φ ((dec.r₃ i₁ i₂).surface.parametrization ((dec.r₃ i₁ i₂).surface.sites.planeInclusion z₀)) ∉ X_step)
    (hq_nX : T6.Φ ((dec.r₃ i₁ i₂).surface.parametrization ((dec.r₃ i₁ i₂).surface.sites.planeInclusion z₁)) ∉ X_step)
    (hdp : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D C_cur.disc u = discCoreMap4D C_cur.disc v → ‖u‖ < 1 ∧ ‖v‖ < 1)
    (htr : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D C_cur.disc u = discCoreMap4D C_cur.disc v →
      IsManifoldTransverseAt 4 (discCoreMap4D C_cur.disc) (discCoreMap4D C_cur.disc) u v)
    (hnt : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
      discCoreMap4D C_cur.disc u = discCoreMap4D C_cur.disc v →
      discCoreMap4D C_cur.disc u = discCoreMap4D C_cur.disc w → u = v ∨ u = w ∨ v = w) :
    let S3 := (dec.r₃ i₁ i₂).surface
    let ψ_pl : ℂ → M := fun z => T6.Φ (S3.parametrization (S3.sites.planeInclusion z))
    ∃ (Φ : SmoothDiffeo4D M) (C' : SmoothCap4D b) (O_X : Set M),
      IsOpen O_X ∧ X_step ⊆ O_X ∧
      (∀ x ∉ T6.Φ '' T6.W, Φ x = x) ∧
      (∀ x ∈ Z_prot2, Φ x = x) ∧
      (∀ x ∈ O_X, Φ x = x) ∧
      Φ (ψ_pl z₀) = ψ_pl z₁ ∧
      (∀ u : Euc2, discCoreMap4D C'.disc u = Φ (discCoreMap4D C_cur.disc u)) ∧
      range C'.disc.core ∩ T6.Φ '' S3.image = ((range C_cur.disc.core ∩ T6.Φ '' S3.image) \ {ψ_pl z₀}) ∪ {ψ_pl z₁} ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
        discCoreMap4D C'.disc u = discCoreMap4D C'.disc v → ‖u‖ < 1 ∧ ‖v‖ < 1) ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
        discCoreMap4D C'.disc u = discCoreMap4D C'.disc v →
        IsManifoldTransverseAt 4 (discCoreMap4D C'.disc) (discCoreMap4D C'.disc) u v) ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
        discCoreMap4D C'.disc u = discCoreMap4D C'.disc v →
        discCoreMap4D C'.disc u = discCoreMap4D C'.disc w → u = v ∨ u = w ∨ v = w) ∧
      discSelfInterSignSum P.orient C'.disc = discSelfInterSignSum P.orient C_cur.disc ∧
      ((C'.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
        (C_cur.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
      (∀ u₀ ∈ ClosedD2, discCoreMap4D C_cur.disc u₀ = ψ_pl z₀ →
        p1bStep2_surfaceOrientedSign4D P.orient S3 T6.Φ (discCoreMap4D C'.disc) u₀ (S3.sites.planeInclusion z₁) =
          p1bStep2_surfaceOrientedSign4D P.orient S3 T6.Φ (discCoreMap4D C_cur.disc) u₀ (S3.sites.planeInclusion z₀)) := by
  intro S3 ψ_pl
  have hS3_W : S3.image ⊆ T6.W := sub1E_r3_image_sub_W T6 dec i₁ i₂
  let U_pl : Set ℂ := ball (0 : ℂ) 1 ∩ S3.sites.remainingPlane (closedDisk (3 / 4))
  have hUpl_o : IsOpen U_pl := sub1E_Upl_open S3
  have hψ_inj : InjOn ψ_pl U_pl := fun a ha b hb heq => by
    have ha_r := sub1E_planeInclusion_mem_regInt S3 ha
    have hb_r := sub1E_planeInclusion_mem_regInt S3 hb
    have h1 := T6.injective (hS3_W (mem_image_of_mem _ ha_r.1.1)) (hS3_W (mem_image_of_mem _ hb_r.1.1)) heq
    have h2 := S3.embeddingOn_parametrization.injOn ha_r.1.1 hb_r.1.1 h1
    exact S3.sites.diffeoOn_planeInclusion.injOn
      (sub1E_remPlane_sub_planeChartSource S3 ha.2) (sub1E_remPlane_sub_planeChartSource S3 hb.2) h2
  let Z_C : Set ℂ := U_pl ∩ ψ_pl ⁻¹' X_step
  have hZC_fin : Z_C.Finite :=
    Set.Finite.of_finite_image (hXs_fin.subset (by rintro _ ⟨z, hz, rfl⟩; exact hz.2))
      (hψ_inj.mono inter_subset_left)
  obtain ⟨γ, hγ_cd, hγ_inj, hγ_imm, hγ0, hγ1, hγ_in⟩ :=
    p1bStep3_sub1E_planarArc_avoiding_sites_and_balls S3.sites z_c hrz_pos hB_sub hB_pw
      hne hz₀.1 hz₁.1 hz₀.2 hz₁.2 hz₀_nB hz₁_nB hZC_fin (fun h => hp_nX h.2) (fun h => hq_nX h.2)
  let Γ : Set Euc2 := γ '' Icc (0 : ℝ) 1
  have hΓ_cpt : IsCompact Γ := isCompact_Icc.image hγ_cd.continuous
  let U_pl_E : Set Euc2 := complexToEuc2CLE_A8.symm ⁻¹' U_pl
  have hUplE_o : IsOpen U_pl_E := hUpl_o.preimage complexToEuc2CLE_A8.symm.continuous
  have hΓ_UplE : Γ ⊆ U_pl_E := by rintro _ ⟨t, ht, rfl⟩; exact ⟨(hγ_in t ht).1, (hγ_in t ht).2.1⟩
  obtain ⟨ε_k, hεk_pos, hεk_sub⟩ := hΓ_cpt.exists_cthickening_subset_open hUplE_o hΓ_UplE
  let K_pl : Set Euc2 := Metric.cthickening ε_k Γ
  have hKpl_cpt : IsCompact K_pl :=
    isCompact_iff_isClosed_bounded.mpr ⟨isClosed_cthickening, hΓ_cpt.isBounded.cthickening⟩
  obtain ⟨W, inv, r_norm, hr_pos, hW_o, hFW_o, hF_cd, hinv_cd, hleft, hright, _, hF_zero, hBox⟩ :=
    p1bStep2_framedSurface_planeChart S3 T6.openW T6.smooth T6.injective T6.regular hS3_W hKpl_cpt
      (fun u hu => sub1E_remPlane_sub_planeChartSource S3 (hεk_sub hu).2)
      (fun u hu => by
        have hlt := mem_ball_zero_iff.mp (hεk_sub hu).1
        rw [complexToEuc2CLE_A8_symm_norm] at hlt; exact hlt.le)
  let U_dom : Set Euc2 := Metric.thickening ε_k Γ
  have hUdom_sub : U_dom ⊆ K_pl := Metric.thickening_subset_cthickening ε_k Γ
  have hF0_eq : ∀ u : Euc2, p1bStep2_planeChartMap S3 T6.Φ (euc2ProdToEuc4 (u, 0)) =
      ψ_pl (complexToEuc2CLE_A8.symm u) := fun u => by
    simp [p1bStep2_planeChartMap, ψ_pl, FramedSurface.parametrization, HandleSites.thickenedBase]
  have hp_eq : p1bStep2_planeChartMap S3 T6.Φ (euc2ProdToEuc4 (γ 0, 0)) = ψ_pl z₀ := by
    rw [hF0_eq, hγ0, complexToEuc2CLE_A8.symm_apply_apply]
  have hq_eq : p1bStep2_planeChartMap S3 T6.Φ (euc2ProdToEuc4 (γ 1, 0)) = ψ_pl z₁ := by
    rw [hF0_eq, hγ1, complexToEuc2CLE_A8.symm_apply_apply]
  obtain ⟨Φ, C', O_X, hOX_o, hX_OX, hΦ_out, hΦ_Z, hΦ_OX, hΦp, _, _, _, hCo_pt, hHit,
      hdp', htr', hnt', hsi', hgerm', hsign'⟩ :=
    p1bStep2_slide_cap_along_arc_in_flatChart P.orient C_cur hr_pos hW_o hFW_o hF_cd hinv_cd hleft hright
      hγ_cd hγ_inj hγ_imm Metric.isOpen_thickening (Metric.self_subset_thickening hεk_pos Γ)
      (fun u hu w hw => hBox u (hUdom_sub hu) w hw)
      T6.openV hObdy_o hObdy_bdy hO_Z hK_Z hXs_fin (hp_eq.symm ▸ hOther_X)
      (fun u hu => by
        rw [hF0_eq]
        exact mem_image_of_mem T6.Φ (mem_image_of_mem S3.parametrization
          (sub1E_planeInclusion_mem_regInt S3 (hεk_sub (hUdom_sub hu))).1.1))
      (fun z hz hm => (hF_zero z hz hm).1)
      (fun t ht => image_mono hS3_W (by
        rw [hF0_eq]
        exact mem_image_of_mem T6.Φ (mem_image_of_mem S3.parametrization
          (sub1E_planeInclusion_mem_regInt S3 ⟨(hγ_in t ht).1, (hγ_in t ht).2.1⟩).1.1)))
      (fun t ht => by
        rw [hF0_eq]; exact hZ2_disj_arc _ ⟨(hγ_in t ht).1, (hγ_in t ht).2.1⟩ (hγ_in t ht).2.2.1)
      (fun t ht hx => (hγ_in t ht).2.2.2 ⟨⟨(hγ_in t ht).1, (hγ_in t ht).2.1⟩,
        show ψ_pl (complexToEuc2CLE_A8.symm (γ t)) ∈ X_step by rwa [← hF0_eq]⟩)
      (hp_eq.symm ▸ hp_mem) hdp htr hnt
  refine ⟨Φ, C', O_X, hOX_o, hX_OX, hΦ_out, hΦ_Z, hΦ_OX, hp_eq ▸ hq_eq ▸ hΦp, hCo_pt,
    hp_eq ▸ hq_eq ▸ hHit, hdp', htr', hnt', hsi', hgerm', fun u₀ hu₀ hCu₀ => ?_⟩
  rw [p1bStep2_surfaceOrientedSign4D_plane P.orient S3 T6.Φ _ u₀ (sub1E_remPlane_sub_planeChartSource S3 hz₁.2),
    p1bStep2_surfaceOrientedSign4D_plane P.orient S3 T6.Φ _ u₀ (sub1E_remPlane_sub_planeChartSource S3 hz₀.2),
    ← hγ1, ← hγ0]
  exact hsign' u₀ hu₀ (hCu₀.trans hp_eq.symm)

set_option maxHeartbeats 1600000 in
/-- Given `C_mid` with planar hits at `z_mid q` and `DS : P1BStep3Stage3DualSpheres`, shrinks
`DS.V_seam q` to compact-closure open `V_seam' q`, chooses `N` distinct targets `x_start q` near
`DS.x_safe`, and slides all `N` hits `z_mid q → DS.z_patch (x_start q)` while fixing
`K_other ∪ closure O_bdy ∪ OG.obstacleWExt ∪ ⋃ q, (Δ0 q ∪ M0 q ∪ closure (V_seam' q))` and
an open neighborhood of `X_forbid`. -/
private theorem sub1E_slide_plane_to_patch
    {l : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U l)
    (dec : SixLevelTowerDecomp T6.tower)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet)
    {g_C : FramedCircle} {ψ_C : complexTwoSpace → M}
    {D_oC : ambientSelfMap} {U_modC : Set complexTwoSpace}
    (C_mid : SwarmLevel4OutletDisk P.orient OG.obstacleWExt g_C ψ_C D_oC U_modC)
    {K_other X_forbid O_bdy : Set M}
    (hK_cl : IsClosed K_other)
    (hK_disj_reg : Disjoint K_other
      (T6.Φ '' ((dec.r₃ i₁ i₂).surface.parametrization '' (dec.r₃ i₁ i₂).surface.sites.regularInterior)))
    (hX_fin : X_forbid.Finite) (hX_sub_K : X_forbid ⊆ K_other)
    (hObdy_o : IsOpen O_bdy) (hObdy_bdy : range C_mid.b.map ⊆ O_bdy)
    (hObdy_disj : Disjoint (closure O_bdy) (T6.Φ '' (dec.r₃ i₁ i₂).surface.image))
    {N : ℕ} (u_hit : Fin N → ClosedD2) (z_mid : Fin N → ℂ)
    (hu_inj : Function.Injective u_hit) (_hz_inj : Function.Injective z_mid)
    (hz_Upl : ∀ q : Fin N, z_mid q ∈ ball (0 : ℂ) 1 ∩ (dec.r₃ i₁ i₂).surface.sites.remainingPlane (closedDisk (3 / 4)))
    (hHit_mid : ∀ u : ClosedD2, C_mid.disc.disc.core u ∈ T6.Φ '' (dec.r₃ i₁ i₂).surface.image ↔ u ∈ range u_hit)
    (hDone_mid : ∀ q : Fin N,
      (u_hit q : Euc2) ∈ OpenD2 ∧
      (∀ v : ClosedD2, C_mid.disc.disc.core v = C_mid.disc.disc.core (u_hit q) → v = u_hit q) ∧
      C_mid.disc.disc.core (u_hit q) =
        T6.Φ ((dec.r₃ i₁ i₂).surface.parametrization ((dec.r₃ i₁ i₂).surface.sites.planeInclusion (z_mid q))) ∧
      p1bStep2_surfaceOrientedSign4D P.orient (dec.r₃ i₁ i₂).surface T6.Φ (discCoreMap4D C_mid.disc.disc)
        (u_hit q).1 ((dec.r₃ i₁ i₂).surface.sites.planeInclusion (z_mid q)) ≠ 0)
    (DS : P1BStep3Stage3DualSpheres T6 dec i₁ i₂ K_other (range C_mid.disc.disc.core) N) :
    let S3 := (dec.r₃ i₁ i₂).surface
    ∃ (V_seam' : Fin N → Set M) (x_start : Fin N → Euc2)
      (Φ_sl : SmoothDiffeo4D M)
      (C_slid : SwarmLevel4OutletDisk P.orient OG.obstacleWExt g_C ψ_C D_oC U_modC)
      (O_X2 : Set M),
      (∀ q : Fin N, IsOpen (V_seam' q) ∧ IsCompact (closure (V_seam' q)) ∧
        range (DS.b_m q).map ⊆ V_seam' q ∧ closure (V_seam' q) ⊆ DS.V_seam q) ∧
      Function.Injective x_start ∧
      (∀ q : Fin N, x_start q ∈ OpenD2) ∧
      (∀ q₁ q₂ : Fin N, x_start q₁ ≠ DS.x_end q₂) ∧
      IsOpen O_X2 ∧ X_forbid ⊆ O_X2 ∧
      (∀ x ∉ T6.Φ '' T6.W, Φ_sl x = x) ∧
      (∀ x ∈ K_other ∪ closure O_bdy ∪ OG.obstacleWExt ∪
          ⋃ q : Fin N, (range (DS.Δ0 q).disc.framing ∪ range (DS.M0 q).disc.framing ∪ closure (V_seam' q)),
        Φ_sl x = x) ∧
      (∀ x ∈ O_X2, Φ_sl x = x) ∧
      (∀ u : Euc2, discCoreMap4D C_slid.disc.disc u = Φ_sl (discCoreMap4D C_mid.disc.disc u)) ∧
      (∀ u : ClosedD2, C_slid.disc.disc.core u = Φ_sl (C_mid.disc.disc.core u)) ∧
      (∀ u : ClosedD2, C_slid.disc.disc.core u ∈ T6.Φ '' S3.image ↔ u ∈ range u_hit) ∧
      (∀ q : Fin N,
        C_slid.disc.disc.core (u_hit q) = discCoreMap4D DS.F_patch (x_start q) ∧
        (∀ v : ClosedD2, C_slid.disc.disc.core v = C_slid.disc.disc.core (u_hit q) → v = u_hit q) ∧
        manifoldTransverseSign4D P.orient (discCoreMap4D C_slid.disc.disc)
          (discCoreMap4D DS.F_patch) (u_hit q).1 (x_start q) ≠ 0) ∧
      (∀ q : Fin N, Disjoint (range C_slid.disc.disc.core)
        (range (DS.Δ0 q).disc.framing ∪ range (DS.M0 q).disc.framing ∪ closure (V_seam' q))) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  have : CompactSpace attachingRegion :=
    isCompact_iff_compactSpace.mp ((isClosed_sphere (x := (0 : Euc2)) (ε := 1)).preimage
      (continuous_subtype_val.comp continuous_fst)).isCompact
  let S3 := (dec.r₃ i₁ i₂).surface
  have hS3_W : S3.image ⊆ T6.W := sub1E_r3_image_sub_W T6 dec i₁ i₂
  let U_pl : Set ℂ := ball (0 : ℂ) 1 ∩ S3.sites.remainingPlane (closedDisk (3 / 4))
  have hUpl_o : IsOpen U_pl := sub1E_Upl_open S3
  let ψ_pl : ℂ → M := fun z => T6.Φ (S3.parametrization (S3.sites.planeInclusion z))
  have hψ_inj : InjOn ψ_pl U_pl := fun a ha b hb heq => by
    have ha_r := sub1E_planeInclusion_mem_regInt S3 ha
    have hb_r := sub1E_planeInclusion_mem_regInt S3 hb
    have h1 := T6.injective (hS3_W (mem_image_of_mem _ ha_r.1.1)) (hS3_W (mem_image_of_mem _ hb_r.1.1)) heq
    have h2 := S3.embeddingOn_parametrization.injOn ha_r.1.1 hb_r.1.1 h1
    exact S3.sites.diffeoOn_planeInclusion.injOn
      (sub1E_remPlane_sub_planeChartSource S3 ha.2) (sub1E_remPlane_sub_planeChartSource S3 hb.2) h2
  -- Shrink each `DS.V_seam q` to compact-closure open `V_seam' q`.
  have hVs_ex : ∀ q : Fin N, ∃ V' : Set M,
      IsOpen V' ∧ IsCompact (closure V') ∧ range (DS.b_m q).map ⊆ V' ∧ closure V' ⊆ DS.V_seam q := fun q => by
    obtain ⟨V', hV'o, hbm_V', hcl_sub, hcl_cpt⟩ :=
      exists_open_between_and_isCompact_closure
        (isCompact_range (DS.b_m q).isEmbedding.continuous) (DS.V_seam_props q).1 (DS.V_seam_props q).2.1
    exact ⟨V', hV'o, hcl_cpt, hbm_V', hcl_sub⟩
  choose V_seam' hVs'_o hVs'_cpt hVs'_bdy hVs'_sub using hVs_ex
  -- Choose `N` distinct `x_start q ∈ OpenD2` near `DS.x_safe` avoiding all `z_ball` and `range z_mid`.
  let z_c : Fin N → ℂ := fun q => DS.z_patch ⟨DS.x_end q, ball_subset_closedBall (DS.x_end_open q).1⟩
  let B_union : Set ℂ := ⋃ q : Fin N, closedBall (z_c q) DS.r_z
  have hB_cl : IsClosed B_union := isClosed_iUnion_of_finite fun _ => isClosed_closedBall
  let U_safe_sub : Set ClosedD2 :=
    {u : ClosedD2 | (u : Euc2) ∈ OpenD2} ∩ DS.z_patch ⁻¹' B_unionᶜ
  have hUsafe_o : IsOpen U_safe_sub :=
    (isOpen_ball.preimage continuous_subtype_val).inter (hB_cl.isOpen_compl.preimage DS.z_cont)
  have hxsafe_mem : (⟨DS.x_safe, ball_subset_closedBall DS.hx_safe_open⟩ : ClosedD2) ∈ U_safe_sub :=
    ⟨DS.hx_safe_open, by
      intro hm; rcases mem_iUnion.mp hm with ⟨q, hq⟩; exact DS.hx_safe_out q hq⟩
  obtain ⟨ε_s, hεs_pos, hεs_sub⟩ := Metric.isOpen_iff.mp hUsafe_o _ hxsafe_mem
  have hxsafe_ball_open : ∃ ε₁ : ℝ, 0 < ε₁ ∧ ε₁ ≤ ε_s ∧ ball DS.x_safe ε₁ ⊆ OpenD2 := by
    obtain ⟨ε₂, hε₂_pos, hε₂_sub⟩ := Metric.isOpen_iff.mp isOpen_ball DS.x_safe DS.hx_safe_open
    exact ⟨min ε_s ε₂, lt_min hεs_pos hε₂_pos, min_le_left _ _,
      (ball_subset_ball (min_le_right _ _)).trans hε₂_sub⟩
  obtain ⟨ε₁, hε₁_pos, hε₁_le, hε₁_open⟩ := hxsafe_ball_open
  let e0 : Euc2 := WithLp.toLp 2 ![(1 : ℝ), 0]
  have he0_norm : ‖e0‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp [e0]
  let seg : ℝ → Euc2 := fun t => DS.x_safe + t • e0
  have hseg_inj : Function.Injective seg := fun t₁ t₂ h => by
    have h1 : (t₁ • e0 : Euc2) = t₂ • e0 := add_left_cancel h
    have h2 := congrArg (fun v : Euc2 => v 0) h1
    simpa [e0] using h2
  have hseg_in : ∀ t ∈ Ioo (0 : ℝ) ε₁, seg t ∈ OpenD2 := fun t ht =>
    hε₁_open (by
      rw [mem_ball, dist_eq_norm]; dsimp [seg]
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le, he0_norm, mul_one]; exact ht.2)
  let T_forb : Set ℝ :=
    {t : ℝ | ∃ ht : t ∈ Ioo (0 : ℝ) ε₁, DS.z_patch ⟨seg t, ball_subset_closedBall (hseg_in t ht)⟩ ∈ range z_mid}
  have hTforb_fin : T_forb.Finite := by
    let g : T_forb → ℂ := fun t => DS.z_patch ⟨seg t.1, ball_subset_closedBall (hseg_in t.1 t.2.1)⟩
    have hg_inj : Function.Injective g := fun a b h =>
      Subtype.ext (hseg_inj (congrArg Subtype.val (DS.z_inj h)))
    have hg_rng : range g ⊆ range z_mid := by rintro _ ⟨t, rfl⟩; exact t.2.2
    have hfin_sub : (Set.univ : Set T_forb).Finite :=
      Set.Finite.of_finite_image ((finite_range z_mid).subset (by simpa using hg_rng)) hg_inj.injOn
    simpa using hfin_sub.image Subtype.val
  obtain ⟨x_start, hxs_inj, hxs_open, hxs_out_B, hztgt_ne_zmid⟩ :
      ∃ (x_start : Fin N → Euc2),
        Function.Injective x_start ∧
        ∃ hopen : (∀ q : Fin N, x_start q ∈ OpenD2),
          (∀ q₁ q₂ : Fin N,
            DS.z_patch ⟨x_start q₁, ball_subset_closedBall (hopen q₁)⟩ ∉ closedBall (z_c q₂) DS.r_z) ∧
          (∀ q₁ q₂ : Fin N,
            DS.z_patch ⟨x_start q₁, ball_subset_closedBall (hopen q₁)⟩ ≠ z_mid q₂) := by
    obtain ⟨s_t, hst_sub, hst_card⟩ := ((Ioo_infinite hε₁_pos).sdiff hTforb_fin).exists_subset_card_eq N
    let eT : Fin N ≃ s_t := (s_t.equivFin.trans (finCongr hst_card)).symm
    let xs : Fin N → Euc2 := fun q => seg (eT q).1
    have hopen : ∀ q : Fin N, xs q ∈ OpenD2 := fun q => hseg_in _ (hst_sub (eT q).2).1
    refine ⟨xs, fun q₁ q₂ h => eT.injective (Subtype.ext (hseg_inj h)), hopen, ?_, ?_⟩
    · intro q₁ q₂ hm
      have hdist : dist (⟨xs q₁, ball_subset_closedBall (hopen q₁)⟩ : ClosedD2)
          ⟨DS.x_safe, ball_subset_closedBall DS.hx_safe_open⟩ < ε_s := by
        change dist (xs q₁) DS.x_safe < ε_s
        rw [dist_eq_norm]; dsimp [xs, seg]
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hst_sub (eT q₁).2).1.1.le, he0_norm, mul_one]
        exact lt_of_lt_of_le (hst_sub (eT q₁).2).1.2 hε₁_le
      exact (hεs_sub hdist).2 (mem_iUnion.mpr ⟨q₂, hm⟩)
    · intro q₁ q₂ hEq
      exact (hst_sub (eT q₁).2).2 ⟨(hst_sub (eT q₁).2).1, ⟨q₂, hEq.symm⟩⟩
  have hxs_ne_xe : ∀ q₁ q₂ : Fin N, x_start q₁ ≠ DS.x_end q₂ := fun q₁ q₂ hEq =>
    hxs_out_B q₁ q₂ (by
      have hsub : (⟨x_start q₁, ball_subset_closedBall (hxs_open q₁)⟩ : ClosedD2) =
          ⟨DS.x_end q₂, ball_subset_closedBall (DS.x_end_open q₂).1⟩ := Subtype.ext hEq
      rw [hsub]; exact mem_closedBall_self DS.hr_z.le)
  let z_tgt : Fin N → ℂ := fun q => DS.z_patch ⟨x_start q, ball_subset_closedBall (hxs_open q)⟩
  have hztgt_inj : Function.Injective z_tgt := fun q₁ q₂ h =>
    hxs_inj (congrArg Subtype.val (DS.z_inj h))
  have hztgt_Upl : ∀ q : Fin N, z_tgt q ∈ U_pl := fun q => (DS.z_props _).1
  have hzmid_out_B : ∀ q₁ q₂ : Fin N, z_mid q₁ ∉ closedBall (z_c q₂) DS.r_z := fun q₁ q₂ hm =>
    Set.disjoint_left.mp (DS.z_ball_disj_Kself q₂)
      (mem_image_of_mem T6.Φ (mem_image_of_mem S3.parametrization (mem_image_of_mem S3.sites.planeInclusion hm)))
      ⟨u_hit q₁, (hDone_mid q₁).2.2.1⟩
  -- Build `Z_prot₂` and show it is closed & disjoint from `ψ_pl '' (U_pl \ B_union)`!
  let Sp_all : Set M := ⋃ q : Fin N, (range (DS.Δ0 q).disc.framing ∪ range (DS.M0 q).disc.framing ∪ closure (V_seam' q))
  have hSp_cl : IsClosed Sp_all := isClosed_iUnion_of_finite fun q =>
    ((isCompact_range (DS.Δ0 q).disc.framing.continuous).isClosed.union
      (isCompact_range (DS.M0 q).disc.framing.continuous).isClosed).union isClosed_closure
  let Z_prot2 : Set M := K_other ∪ closure O_bdy ∪ OG.obstacleWExt ∪ Sp_all
  have hZ2_cl : IsClosed Z_prot2 :=
    ((hK_cl.union isClosed_closure).union OG.isClosed_obstacleWExt).union hSp_cl
  have hObs_disj_W : Disjoint OG.obstacleWExt (T6.Φ '' T6.W) :=
    Set.disjoint_left.mpr fun _ hO hW => H5.U_sub_ext l (T6.image_sub hW) hO
  have hZ2_disj_arc : ∀ z ∈ U_pl, (∀ q : Fin N, z ∉ closedBall (z_c q) DS.r_z) →
      ψ_pl z ∉ closure Z_prot2 := by
    intro z hz hnB hmem
    rw [hZ2_cl.closure_eq] at hmem
    have hreg := sub1E_planeInclusion_mem_regInt S3 hz
    have hS3mem : ψ_pl z ∈ T6.Φ '' S3.image :=
      mem_image_of_mem T6.Φ (mem_image_of_mem S3.parametrization hreg.1.1)
    rcases hmem with ((hK | hO) | hObs) | hSp
    · exact Set.disjoint_left.mp hK_disj_reg hK ⟨_, ⟨_, hreg, rfl⟩, rfl⟩
    · exact Set.disjoint_left.mp hObdy_disj hO hS3mem
    · exact Set.disjoint_left.mp hObs_disj_W hObs (image_mono hS3_W hS3mem)
    · rcases mem_iUnion.mp hSp with ⟨q, (hΔ | hM) | hV⟩
      · exact Set.disjoint_left.mp (DS.Δ_V_disj_r3 q) (Or.inl hΔ) hS3mem
      · rcases hM with ⟨p, hpEq⟩
        obtain ⟨u, hu_ball, hu_eq⟩ := DS.M_r3_loc q p (hpEq.symm ▸ hS3mem)
        have hEq_z : z = DS.z_patch u :=
          hψ_inj hz (DS.z_props u).1 ((hpEq.symm.trans hu_eq.symm).trans (DS.z_props u).2)
        have hmemB : z ∈ ball (z_c q) DS.r_z := hEq_z ▸ DS.z_ball_cover q ⟨u, hu_ball, rfl⟩
        exact hnB q (ball_subset_closedBall hmemB)
      · exact Set.disjoint_left.mp (DS.Δ_V_disj_r3 q) (Or.inr (hVs'_sub q hV)) hS3mem
  -- Induct `m = 0 .. N` sliding `z_mid q → z_tgt q` using `sub1E_slide_plane_one`.
  have hInd : ∀ m : ℕ, m ≤ N →
      ∃ (Φ_m : SmoothDiffeo4D M) (C_m : SmoothCap4D C_mid.b) (O_Xm : Set M),
        IsOpen O_Xm ∧ X_forbid ⊆ O_Xm ∧
        (∀ x ∉ T6.Φ '' T6.W, Φ_m x = x) ∧
        (∀ x ∈ Z_prot2, Φ_m x = x) ∧
        (∀ x ∈ O_Xm, Φ_m x = x) ∧
        (∀ u : Euc2, discCoreMap4D C_m.disc u = Φ_m (discCoreMap4D C_mid.disc.disc u)) ∧
        (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
          discCoreMap4D C_m.disc u = discCoreMap4D C_m.disc v → ‖u‖ < 1 ∧ ‖v‖ < 1) ∧
        (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
          discCoreMap4D C_m.disc u = discCoreMap4D C_m.disc v →
          IsManifoldTransverseAt 4 (discCoreMap4D C_m.disc) (discCoreMap4D C_m.disc) u v) ∧
        (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
          discCoreMap4D C_m.disc u = discCoreMap4D C_m.disc v →
          discCoreMap4D C_m.disc u = discCoreMap4D C_m.disc w → u = v ∨ u = w ∨ v = w) ∧
        discSelfInterSignSum P.orient C_m.disc = 0 ∧
        ((C_m.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
          (C_mid.disc.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
        (∀ u : ClosedD2, C_m.disc.core u ∈ T6.Φ '' S3.image ↔ u ∈ range u_hit) ∧
        (∀ q : Fin N, q.1 < m →
          C_m.disc.core (u_hit q) = ψ_pl (z_tgt q) ∧
          p1bStep2_surfaceOrientedSign4D P.orient S3 T6.Φ (discCoreMap4D C_m.disc)
            (u_hit q).1 (S3.sites.planeInclusion (z_tgt q)) ≠ 0) ∧
        (∀ q : Fin N, m ≤ q.1 →
          C_m.disc.core (u_hit q) = ψ_pl (z_mid q) ∧
          p1bStep2_surfaceOrientedSign4D P.orient S3 T6.Φ (discCoreMap4D C_m.disc)
            (u_hit q).1 (S3.sites.planeInclusion (z_mid q)) ≠ 0) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨SmoothDiffeo4D.refl M, C_mid.disc, univ, isOpen_univ, subset_univ _,
        fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl,
        C_mid.dp_open, C_mid.transverse, C_mid.no_triple, C_mid.balanced, EventuallyEq.rfl, hHit_mid,
        fun q hq => (Nat.not_lt_zero _ hq).elim,
        fun q _ => ⟨(hDone_mid q).2.2.1, (hDone_mid q).2.2.2⟩⟩
    | succ m ih =>
      intro hm_le
      have hm_lt : m < N := Nat.lt_of_succ_le hm_le
      obtain ⟨Φ_m, C_m, O_Xm, hOXm_o, hX_OXm, hΦm_out, hΦm_Z, hΦm_OXm, hCm_pt,
        hdp_m, htr_m, hnt_m, hbal_m, hgerm_m, hHit_m, hDone_m, hRem_m⟩ := ih (Nat.le_of_lt hm_lt)
      have hCm_core : ∀ u : ClosedD2, C_m.disc.core u = Φ_m (C_mid.disc.disc.core u) := fun u => by
        rw [← discCoreMap4D_eq_core C_m.disc u, hCm_pt u.1, discCoreMap4D_eq_core C_mid.disc.disc u]
      let q : Fin N := ⟨m, hm_lt⟩
      let S_cur : Set M := range C_m.disc.core ∩ T6.Φ '' S3.image
      have hScur_eq : S_cur = (fun q' : Fin N => C_m.disc.core (u_hit q')) '' univ := by
        ext y; constructor
        · rintro ⟨⟨u, rfl⟩, huS⟩; obtain ⟨q', rfl⟩ := (hHit_m u).mp huS; exact ⟨q', trivial, rfl⟩
        · rintro ⟨q', _, rfl⟩; exact ⟨⟨u_hit q', rfl⟩, (hHit_m (u_hit q')).mpr ⟨q', rfl⟩⟩
      let X_step : Set M := X_forbid ∪ (S_cur \ {ψ_pl (z_mid q)})
      have hXstep_fin : X_step.Finite :=
        hX_fin.union ((by rw [hScur_eq]; exact finite_univ.image _ : S_cur.Finite).subset sdiff_subset)
      have hp_nX : ψ_pl (z_mid q) ∉ X_step := by
        rintro (h1 | ⟨_, h2⟩)
        · exact Set.disjoint_left.mp hK_disj_reg (hX_sub_K h1)
            ⟨_, ⟨_, sub1E_planeInclusion_mem_regInt S3 (hz_Upl q), rfl⟩, rfl⟩
        · exact h2 rfl
      have hq_nScur : ψ_pl (z_tgt q) ∉ S_cur := by
        rw [hScur_eq]; rintro ⟨q', _, hEq⟩
        by_cases hlt : q'.1 < m
        · have h1 := (hDone_m q' hlt).1
          have h2 : z_tgt q' = z_tgt q := hψ_inj (hztgt_Upl q') (hztgt_Upl q) (h1.symm.trans hEq)
          have h3 := congrArg Fin.val (hztgt_inj h2); dsimp [q] at h3; omega
        · have h1 := (hRem_m q' (not_lt.mp hlt)).1
          exact hztgt_ne_zmid q q' (hψ_inj (hztgt_Upl q) (hz_Upl q') (hEq.symm.trans h1))
      have hq_nX : ψ_pl (z_tgt q) ∉ X_step := by
        rintro (h1 | ⟨h2, _⟩)
        · exact Set.disjoint_left.mp hK_disj_reg (hX_sub_K h1)
            ⟨_, ⟨_, sub1E_planeInclusion_mem_regInt S3 (hztgt_Upl q), rfl⟩, rfl⟩
        · exact hq_nScur h2
      obtain ⟨Φ_s, C_next, O_Xs, hOXs_o, hXs_OXs, hΦs_out, hΦs_Z, hΦs_OXs, hΦs_p, hCn_pt, hCn_hit,
        hdp_n, htr_n, hnt_n, hbal_n, hgerm_n, hsign_n⟩ :=
        sub1E_slide_plane_one T6 dec i₁ i₂ C_m hObdy_o hObdy_bdy
          (subset_closure.trans (subset_union_right.trans (subset_union_left.trans subset_union_left)))
          (subset_union_right.trans subset_union_left)
          z_c DS.hr_z DS.z_ball_sub DS.z_ball_pw hZ2_disj_arc
          (Ne.symm (hztgt_ne_zmid q q)) (hz_Upl q) (hztgt_Upl q)
          (hzmid_out_B q) (hxs_out_B q) hXstep_fin
          ⟨⟨u_hit q, (hRem_m q le_rfl).1⟩, mem_image_of_mem T6.Φ (mem_image_of_mem S3.parametrization
            (sub1E_planeInclusion_mem_regInt S3 (hz_Upl q)).1.1)⟩
          subset_union_right hp_nX hq_nX hdp_m htr_m hnt_m
      have hCn_core : ∀ u : ClosedD2, C_next.disc.core u = Φ_s (C_m.disc.core u) := fun u => by
        rw [← discCoreMap4D_eq_core C_next.disc u, hCn_pt u.1, discCoreMap4D_eq_core C_m.disc u]
      have hOther_fix : ∀ q' : Fin N, q' ≠ q → C_m.disc.core (u_hit q') ∈ O_Xs := fun q' hne => by
        refine hXs_OXs (Or.inr ⟨⟨⟨u_hit q', rfl⟩, (hHit_m (u_hit q')).mpr ⟨q', rfl⟩⟩, fun hEq => hne ?_⟩)
        have hEq0 : C_mid.disc.disc.core (u_hit q') = C_mid.disc.disc.core (u_hit q) :=
          Φ_m.injective (by rw [← hCm_core, ← hCm_core, hEq, ← (hRem_m q le_rfl).1])
        exact hu_inj ((hDone_mid q).2.1 (u_hit q') hEq0)
      refine ⟨Φ_m.trans Φ_s, C_next, O_Xm ∩ O_Xs, hOXm_o.inter hOXs_o,
        subset_inter hX_OXm (subset_union_left.trans hXs_OXs),
        fun x hx => by change Φ_s (Φ_m x) = x; rw [hΦm_out x hx, hΦs_out x hx],
        fun x hx => by change Φ_s (Φ_m x) = x; rw [hΦm_Z x hx, hΦs_Z x hx],
        fun x hx => by change Φ_s (Φ_m x) = x; rw [hΦm_OXm x hx.1, hΦs_OXs x hx.2],
        fun u => by change discCoreMap4D C_next.disc u = Φ_s (Φ_m (discCoreMap4D C_mid.disc.disc u)); rw [hCn_pt u, hCm_pt u],
        hdp_n, htr_n, hnt_n, hbal_n.trans hbal_m, hgerm_n.trans hgerm_m, ?_, ?_, ?_⟩
      · intro u
        constructor
        · intro hu
          have hmem : C_next.disc.core u ∈ (S_cur \ {ψ_pl (z_mid q)}) ∪ {ψ_pl (z_tgt q)} :=
            hCn_hit ▸ ⟨⟨u, rfl⟩, hu⟩
          rcases hmem with ⟨hSc, hnp⟩ | hEq
          · have hEq' : Φ_s (C_m.disc.core u) = Φ_s (C_next.disc.core u) := by
              rw [hΦs_OXs _ (hXs_OXs (Or.inr ⟨hSc, hnp⟩)), hCn_core]
            exact (hHit_m u).mp ((Φ_s.injective hEq') ▸ hu)
          · have hcu : C_m.disc.core u = ψ_pl (z_mid q) :=
              Φ_s.injective ((hCn_core u).symm.trans (hEq.trans hΦs_p.symm))
            exact (hHit_m u).mp (hcu ▸ mem_image_of_mem T6.Φ (mem_image_of_mem S3.parametrization
              (sub1E_planeInclusion_mem_regInt S3 (hz_Upl q)).1.1))
        · rintro ⟨q', rfl⟩
          by_cases hEq : q' = q
          · subst hEq; rw [hCn_core, (hRem_m q le_rfl).1, hΦs_p]
            exact mem_image_of_mem T6.Φ (mem_image_of_mem S3.parametrization
              (sub1E_planeInclusion_mem_regInt S3 (hztgt_Upl q)).1.1)
          · rw [hCn_core, hΦs_OXs _ (hOther_fix q' hEq)]
            exact (hHit_m (u_hit q')).mpr ⟨q', rfl⟩
      · intro q' hq'
        by_cases hEq : q' = q
        · subst hEq
          refine ⟨(hCn_core (u_hit q)).trans ((congrArg Φ_s (hRem_m q le_rfl).1).trans hΦs_p), ?_⟩
          rw [hsign_n (u_hit q).1 (u_hit q).2 ((discCoreMap4D_eq_core C_m.disc (u_hit q)).trans (hRem_m q le_rfl).1)]
          exact (hRem_m q le_rfl).2
        · have hlt : q'.1 < m := by
            have : q'.1 ≠ m := fun h => hEq (Fin.ext h)
            omega
          have hO := hOther_fix q' hEq
          have hev : discCoreMap4D C_next.disc =ᶠ[𝓝 (u_hit q').1] discCoreMap4D C_m.disc :=
            (Filter.EventuallyEq.of_eq (funext hCn_pt)).trans
              (p1bStep2_diffeo_ev_eq_at C_m Φ_s hOXs_o hΦs_OXs hO)
          refine ⟨(hCn_core (u_hit q')).trans ((hΦs_OXs _ hO).trans (hDone_m q' hlt).1), ?_⟩
          rw [p1bStep2_surfaceOrientedSign4D_congr_nhds_gen P.orient S3 T6.Φ _ hev]
          exact (hDone_m q' hlt).2
      · intro q' hq'
        have hne : q' ≠ q := fun h => by have := congrArg Fin.val h; dsimp [q] at this; omega
        have hO := hOther_fix q' hne
        have hev : discCoreMap4D C_next.disc =ᶠ[𝓝 (u_hit q').1] discCoreMap4D C_m.disc :=
          (Filter.EventuallyEq.of_eq (funext hCn_pt)).trans
            (p1bStep2_diffeo_ev_eq_at C_m Φ_s hOXs_o hΦs_OXs hO)
        refine ⟨(hCn_core (u_hit q')).trans ((hΦs_OXs _ hO).trans (hRem_m q' (Nat.le_of_succ_le hq')).1), ?_⟩
        rw [p1bStep2_surfaceOrientedSign4D_congr_nhds_gen P.orient S3 T6.Φ _ hev]
        exact (hRem_m q' (Nat.le_of_succ_le hq')).2
  obtain ⟨Φ_sl, C_N, O_X2, hOX2_o, hX_OX2, hΦsl_out, hΦsl_Z, hΦsl_OX2, hCN_pt,
    hdp_N, htr_N, hnt_N, hbal_N, hgerm_N, hHit_N, hDone_N, _⟩ := hInd N le_rfl
  let C_slid : SwarmLevel4OutletDisk P.orient OG.obstacleWExt g_C ψ_C D_oC U_modC :=
    { b := C_mid.b
      disc := C_N
      dp_open := hdp_N
      transverse := htr_N
      no_triple := hnt_N
      balanced := hbal_N
      collar := C_mid.collar.trans hgerm_N.symm
      D_diffeo := C_mid.D_diffeo
      D_germ := C_mid.D_germ
      model_open := C_mid.model_open
      model_disk := C_mid.model_disk }
  have hCsl_core : ∀ u : ClosedD2, C_slid.disc.disc.core u = Φ_sl (C_mid.disc.disc.core u) := fun u => by
    rw [← discCoreMap4D_eq_core C_slid.disc.disc u, hCN_pt u.1, discCoreMap4D_eq_core C_mid.disc.disc u]
  refine ⟨V_seam', x_start, Φ_sl, C_slid, O_X2,
    fun q => ⟨hVs'_o q, hVs'_cpt q, hVs'_bdy q, hVs'_sub q⟩,
    hxs_inj, hxs_open, hxs_ne_xe, hOX2_o, hX_OX2, hΦsl_out, hΦsl_Z, hΦsl_OX2, hCN_pt,
    hCsl_core, hHit_N, ?_, ?_⟩
  · intro q
    have hEqF : C_slid.disc.disc.core (u_hit q) = discCoreMap4D DS.F_patch (x_start q) := by
      have h1 := (hDone_N q q.2).1
      have h2 := (DS.z_props ⟨x_start q, ball_subset_closedBall (hxs_open q)⟩).2
      rw [discCoreMap4D_eq_core DS.F_patch ⟨x_start q, ball_subset_closedBall (hxs_open q)⟩, h2]
      exact h1
    refine ⟨hEqF, fun v hv => (hDone_mid q).2.1 v (Φ_sl.injective ((hCsl_core v).symm.trans (hv.trans (hCsl_core (u_hit q))))), ?_⟩
    exact sub1E_surfSign_to_patchSign T6 dec i₁ i₂ DS
      (α := discCoreMap4D C_slid.disc.disc) (y_D := (u_hit q).1)
      (x := ⟨x_start q, ball_subset_closedBall (hxs_open q)⟩) (hxs_open q)
      ((discCoreMap4D_eq_core C_slid.disc.disc (u_hit q)).trans hEqF) (hDone_N q q.2).2
  · intro q
    rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩ hySp
    set y : M := C_slid.disc.disc.core u
    have hfix : Φ_sl y = y := hΦsl_Z y (Or.inr (mem_iUnion.mpr ⟨q, hySp⟩))
    have hEq : C_mid.disc.disc.core u = y := Φ_sl.injective ((hCsl_core u).symm.trans hfix.symm)
    have hKself : y ∈ range C_mid.disc.disc.core := ⟨u, hEq⟩
    have hyDS : y ∈ range (DS.Δ0 q).disc.framing ∪ range (DS.M0 q).disc.framing ∪ DS.V_seam q := by
      rcases hySp with (h1 | h2) | h3
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr h2)
      · exact Or.inr (hVs'_sub q h3)
    exact (DS.sp_sub q hyDS).2 (Or.inr hKself)

end SlidePlaneToPatch

/-! ## Section 4 — Step 3: Eliminate All `N` Hits on `F_patch` & Restore Collar Germ -/

section ElimHitsOnPatch

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

set_option maxHeartbeats 1600000 in
/-- Eliminates all `N` hits of `C_slid` on `DS.F_patch` one by one using
`sub1E_pair_linearNormalCompress` + `p1bStep3_sub1E_eliminate_crossing_coreLoc`, then restores
the exact `𝓝ˢ attachingCircle` collar germ of `C_slid` via `p1bStep3_sub1E_restore_collar_germ`. -/
private theorem sub1E_elim_N_hits_on_patch
    {l : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U l)
    (dec : SixLevelTowerDecomp T6.tower)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet)
    {g_C : FramedCircle} {ψ_C : complexTwoSpace → M}
    {D_oC : ambientSelfMap} {U_modC : Set complexTwoSpace}
    (C_slid : SwarmLevel4OutletDisk P.orient OG.obstacleWExt g_C ψ_C D_oC U_modC)
    (hCsl_dp_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C_slid.disc.disc.core p.1 = C_slid.disc.disc.core p.2}.Finite)
    {K_other K_self X_forbid : Set M}
    (hK_cl : IsClosed K_other) (hX_sub_K : X_forbid ⊆ K_other)
    {N : ℕ} (DS : P1BStep3Stage3DualSpheres T6 dec i₁ i₂ K_other K_self N)
    (V_seam' : Fin N → Set M)
    (hVs' : ∀ q : Fin N, IsOpen (V_seam' q) ∧ IsCompact (closure (V_seam' q)) ∧
      range (DS.b_m q).map ⊆ V_seam' q ∧ closure (V_seam' q) ⊆ DS.V_seam q)
    (u_hit : Fin N → ClosedD2) (x_start : Fin N → Euc2)
    (hu_inj : Function.Injective u_hit) (hxs_inj : Function.Injective x_start)
    (hxs_open : ∀ q : Fin N, x_start q ∈ OpenD2)
    (hxs_ne_xe : ∀ q₁ q₂ : Fin N, x_start q₁ ≠ DS.x_end q₂)
    (hu_open : ∀ q : Fin N, (u_hit q : Euc2) ∈ OpenD2)
    (hHit_sl : ∀ u : ClosedD2, C_slid.disc.disc.core u ∈ T6.Φ '' (dec.r₃ i₁ i₂).surface.image ↔ u ∈ range u_hit)
    (hDone_sl : ∀ q : Fin N,
      C_slid.disc.disc.core (u_hit q) = discCoreMap4D DS.F_patch (x_start q) ∧
      (∀ v : ClosedD2, C_slid.disc.disc.core v = C_slid.disc.disc.core (u_hit q) → v = u_hit q) ∧
      manifoldTransverseSign4D P.orient (discCoreMap4D C_slid.disc.disc)
        (discCoreMap4D DS.F_patch) (u_hit q).1 (x_start q) ≠ 0)
    (hCsl_disj_sp : ∀ q : Fin N, Disjoint (range C_slid.disc.disc.core)
      (range (DS.Δ0 q).disc.framing ∪ range (DS.M0 q).disc.framing ∪ closure (V_seam' q))) :
    let S3 := (dec.r₃ i₁ i₂).surface
    ∃ (C' : SwarmLevel4OutletDisk P.orient OG.obstacleWExt g_C ψ_C D_oC U_modC)
      (O_X3 : Set M),
      Disjoint (range C'.disc.disc.core) (T6.Φ '' S3.image) ∧
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C'.disc.disc.core p.1 = C'.disc.disc.core p.2}.Finite ∧
      Disjoint (range C'.disc.disc.core) OG.obstacleWExt ∧
      range C'.disc.disc.core ⊆
        range C_slid.disc.disc.core ∪ (T6.Φ '' T6.W \ (K_other ∪ T6.Φ '' S3.image)) ∧
      (∀ u : ClosedD2, (C_slid.disc.disc.core u ∈ K_other ∨ C'.disc.disc.core u ∈ K_other) →
        C'.disc.disc.core u = C_slid.disc.disc.core u) ∧
      IsOpen O_X3 ∧ X_forbid ⊆ O_X3 ∧
      (∀ u : ClosedD2, (C_slid.disc.disc.core u ∈ O_X3 ∨ C'.disc.disc.core u ∈ O_X3) →
        C'.disc.disc.core u = C_slid.disc.disc.core u) ∧
      (∀ u : ClosedD2, C_slid.disc.disc.core u ∈ O_X3 →
        discCoreMap4D C'.disc.disc =ᶠ[𝓝 u.1] discCoreMap4D C_slid.disc.disc) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let S3 := (dec.r₃ i₁ i₂).surface
  let Sp : Fin N → Set M := fun q =>
    range (DS.Δ0 q).disc.framing ∪ range (DS.M0 q).disc.framing ∪ closure (V_seam' q)
  have hSp_cpt : ∀ q : Fin N, IsCompact (Sp q) := fun q =>
    ((isCompact_range (DS.Δ0 q).disc.framing.continuous).union
      (isCompact_range (DS.M0 q).disc.framing.continuous)).union (hVs' q).2.1
  let Sp_all : Set M := ⋃ q : Fin N, Sp q
  have hSp_all_cpt : IsCompact Sp_all := isCompact_iUnion hSp_cpt
  have hF_cpt : IsCompact (range DS.F_patch.core) := isCompact_range DS.F_patch.core.continuous
  have hFfr_cpt : IsCompact (range DS.F_patch.framing) := isCompact_range DS.F_patch.framing.continuous
  -- Compress `C_slid` so `range framing` misses `Sp_all` and `range b.map` misses `Sp_all ∪ range F_patch.core`.
  have hV_sub : range C_slid.disc.disc.core ⊆ Sp_allᶜ := fun y hy hSp => by
    rcases mem_iUnion.mp hSp with ⟨q, hq⟩
    exact Set.disjoint_left.mp (hCsl_disj_sp q) hy hq
  have hVbdy_sub : C_slid.disc.disc.core '' {u : ClosedD2 | ‖(u : Euc2)‖ = 1} ⊆
      (Sp_all ∪ range DS.F_patch.core)ᶜ := by
    rintro _ ⟨u, hu1, rfl⟩ (h1 | h2)
    · exact hV_sub ⟨u, rfl⟩ h1
    · rcases h2 with ⟨x, hxEq⟩
      have huS : C_slid.disc.disc.core u ∈ T6.Φ '' S3.image := by
        rw [← hxEq, (DS.z_props x).2]
        exact mem_image_of_mem T6.Φ (mem_image_of_mem S3.parametrization
          (sub1E_planeInclusion_mem_regInt S3 (DS.z_props x).1).1.1)
      obtain ⟨q, rfl⟩ := (hHit_sl u).mp huS
      have hu1' : ‖(u_hit q : Euc2)‖ = 1 := hu1
      linarith [mem_ball_zero_iff.mp (hu_open q)]
  obtain ⟨C0, hC0_V, hC0_bdy, _, _, hC0_cm, hC0_core⟩ :=
    p1bStep3_sub1E_outletDisk_compressNormal_open_and_bdy C_slid
      hSp_all_cpt.isClosed.isOpen_compl hV_sub
      (hSp_all_cpt.union hF_cpt).isClosed.isOpen_compl hVbdy_sub
  -- Compact `R3_out`
  let R3_out : Set M := T6.Φ '' S3.image \ DS.F_patch.core '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2}
  have hR3out_cpt : IsCompact R3_out := sub1E_R3_out_compact T6 dec i₁ i₂ DS
  -- Choose a uniform small radius `ρ_step > 0` separating all `u_hit q` and keeping `closedBall (u_hit q) ρ_step` off `K_other`.
  have hρ_ex : ∃ ρ_step : ℝ, 0 < ρ_step ∧
      (∀ q₁ q₂ : Fin N, q₁ ≠ q₂ → Disjoint (closedBall (u_hit q₁).1 ρ_step) (closedBall (u_hit q₂).1 ρ_step)) ∧
      (∀ q : Fin N, ∀ x : ClosedD2, ‖(x : Euc2) - (u_hit q).1‖ ≤ ρ_step → C0.disc.disc.core x ∉ K_other) := by
    have hpair : ∀ q : Fin N, ∃ r_q : ℝ, 0 < r_q ∧
        (∀ q' : Fin N, q' ≠ q → 2 * r_q < ‖(u_hit q').1 - (u_hit q).1‖) ∧
        (∀ x : ClosedD2, ‖(x : Euc2) - (u_hit q).1‖ ≤ r_q → C0.disc.disc.core x ∉ K_other) := fun q => by
      have hq_nK : C0.disc.disc.core (u_hit q) ∉ K_other := by
        rw [hC0_core, (hDone_sl q).1, discCoreMap4D_eq_core DS.F_patch ⟨x_start q, ball_subset_closedBall (hxs_open q)⟩]
        exact (DS.F_range_sub (DS.F_patch.range_core_subset ⟨_, rfl⟩)).2
      obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp
        (hK_cl.isOpen_compl.preimage C0.disc.disc.core.continuous) (u_hit q) hq_nK
      let S_oth : Set Euc2 := (fun q' : Fin N => (u_hit q').1) '' {q' : Fin N | q' ≠ q}
      have hSoth_cl : IsClosed S_oth := (finite_univ.subset (subset_univ _)).image _ |>.isClosed
      have hq_nSoth : (u_hit q).1 ∉ S_oth := by
        rintro ⟨q', hne, hEq⟩; exact hne (hu_inj (Subtype.ext hEq))
      obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ := Metric.isOpen_iff.mp hSoth_cl.isOpen_compl (u_hit q).1 hq_nSoth
      refine ⟨min (r₁ / 2) (r₂ / 3), lt_min (half_pos hr₁_pos) (by positivity), fun q' hne => ?_, fun x hx => ?_⟩
      · have hge : r₂ ≤ ‖(u_hit q').1 - (u_hit q).1‖ := by
          by_contra hlt; push Not at hlt
          exact hr₂_sub (by rwa [mem_ball, dist_eq_norm]) ⟨q', hne, rfl⟩
        have hle : min (r₁ / 2) (r₂ / 3) ≤ r₂ / 3 := min_le_right _ _
        linarith
      · exact hr₁_sub (by
          change dist x.1 (u_hit q).1 < r₁
          rw [dist_eq_norm]
          exact lt_of_le_of_lt (hx.trans (min_le_left _ _)) (half_lt_self hr₁_pos))
    choose r_q hrq_pos hrq_sep hrq_nK using hpair
    by_cases hN : N = 0
    · subst hN; exact ⟨1, zero_lt_one, fun q => Fin.elim0 q, fun q => Fin.elim0 q⟩
    · let rads : Finset ℝ := Finset.univ.image r_q
      have hrads_ne : rads.Nonempty := by
        let _ : Nonempty (Fin N) := ⟨⟨0, Nat.pos_of_ne_zero hN⟩⟩
        exact Finset.univ_nonempty.image _
      let ρ_s : ℝ := rads.min' hrads_ne
      have hρs_pos : 0 < ρ_s := by
        rw [Finset.lt_min'_iff]; rintro _ hmem
        rcases Finset.mem_image.mp hmem with ⟨q, _, rfl⟩; exact hrq_pos q
      have hρs_le : ∀ q : Fin N, ρ_s ≤ r_q q := fun q =>
        Finset.min'_le rads _ (Finset.mem_image_of_mem r_q (Finset.mem_univ q))
      refine ⟨ρ_s, hρs_pos, fun q₁ q₂ hne => Set.disjoint_left.mpr fun x h1 h2 => ?_,
        fun q x hx => hrq_nK q x (hx.trans (hρs_le q))⟩
      have h1' : ‖x - (u_hit q₁).1‖ ≤ ρ_s := by rwa [mem_closedBall, dist_eq_norm] at h1
      have h2' : ‖x - (u_hit q₂).1‖ ≤ ρ_s := by rwa [mem_closedBall, dist_eq_norm] at h2
      have htri : ‖(u_hit q₂).1 - (u_hit q₁).1‖ ≤ ‖x - (u_hit q₁).1‖ + ‖x - (u_hit q₂).1‖ := by
        calc ‖(u_hit q₂).1 - (u_hit q₁).1‖ = ‖(x - (u_hit q₁).1) - (x - (u_hit q₂).1)‖ := by congr 1; abel
          _ ≤ ‖x - (u_hit q₁).1‖ + ‖x - (u_hit q₂).1‖ := norm_sub_le _ _
      have hgt := hrq_sep q₁ q₂ hne.symm
      linarith [hρs_le q₁]
  obtain ⟨ρ_step, hρs_pos, hρs_pw, hρs_nK⟩ := hρ_ex
  -- Define the 5-piece Zone 2+3 target set for index `q` and verify its properties once!
  let Zone : Fin N → Set M := fun q =>
    range (DS.Δ0 q).disc.core ∪ V_seam' q ∪
      ((DS.M0 q).disc.framing '' {p : StandardHandle | 2 / 3 ≤ ‖(p.1 : Euc2)‖}) ∪
      ((DS.M0 q).disc.core '' {w : ClosedD2 | (w : Euc2) ≠ 0}) ∪
      (range DS.F_patch.framing \ range DS.F_patch.core)
  have hZone_sub_WK : ∀ q : Fin N, Zone q ⊆ T6.Φ '' T6.W \ K_other := fun q y hy => by
    rcases hy with (((hΔ | hV) | hMc) | hMw) | hF
    · have h1 := DS.sp_sub q (Or.inl (Or.inl ((DS.Δ0 q).disc.range_core_subset hΔ)))
      exact ⟨h1.1, fun hK => h1.2 (Or.inl hK)⟩
    · have h1 := DS.sp_sub q (Or.inr ((hVs' q).2.2.2 (subset_closure hV)))
      exact ⟨h1.1, fun hK => h1.2 (Or.inl hK)⟩
    · have h1 := DS.sp_sub q (Or.inl (Or.inr (image_subset_range _ _ hMc)))
      exact ⟨h1.1, fun hK => h1.2 (Or.inl hK)⟩
    · have h1 := DS.sp_sub q (Or.inl (Or.inr ((DS.M0 q).disc.range_core_subset (image_subset_range _ _ hMw))))
      exact ⟨h1.1, fun hK => h1.2 (Or.inl hK)⟩
    · exact DS.F_range_sub hF.1
  -- Induct `m = 0 .. N` eliminating hits `0, ..., m - 1` on `C0.b`!
  let U_room : Set M := OG.obstacleWExtᶜ
  have hU_open : IsOpen U_room := OG.isClosed_obstacleWExt.isOpen_compl
  have hW_U : T6.Φ '' T6.W ⊆ U_room := fun _ hw => H5.U_sub_ext l (T6.image_sub hw)
  have hF_core_sub_S3 : range DS.F_patch.core ⊆ T6.Φ '' S3.image := by
    rintro _ ⟨x, rfl⟩; rw [(DS.z_props x).2]
    exact mem_image_of_mem T6.Φ (mem_image_of_mem S3.parametrization
      (sub1E_planeInclusion_mem_regInt S3 (DS.z_props x).1).1.1)
  have hInd : ∀ m : ℕ, m ≤ N →
      ∃ D_m : SmoothCap4D C0.b,
        D_m.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_room ∧
        (∃ R_col : ℝ, R_col < 1 ∧ ∀ p : StandardHandle, R_col ≤ ‖(p.1 : Euc2)‖ →
          D_m.disc.framing p = C0.disc.disc.framing p) ∧
        (∀ x y : ClosedD2, x ≠ y → D_m.disc.core x = D_m.disc.core y →
          manifoldTransverseSign4D P.orient (discCoreMap4D D_m.disc) (discCoreMap4D D_m.disc) x.1 y.1 ≠ 0) ∧
        {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D_m.disc.core p.1 = D_m.disc.core p.2}.Finite ∧
        (∀ x y z : ClosedD2, x ≠ y → x ≠ z → y ≠ z →
          D_m.disc.core x = D_m.disc.core y → D_m.disc.core x ≠ D_m.disc.core z) ∧
        discSelfInterSignSum P.orient D_m.disc = 0 ∧
        (∀ x : ClosedD2, (∀ q : Fin N, q.1 < m → ρ_step ≤ ‖(x : Euc2) - (u_hit q).1‖) →
          D_m.disc.core x = C0.disc.disc.core x) ∧
        (∀ x : ClosedD2, (x : Euc2) ∈ OpenD2 →
          (∀ q : Fin N, q.1 < m → ρ_step < ‖(x : Euc2) - (u_hit q).1‖) →
          discCoreMap4D D_m.disc =ᶠ[𝓝 x.1] discCoreMap4D C0.disc.disc) ∧
        (∀ x : ClosedD2, ∀ q : Fin N, q.1 < m → ‖(x : Euc2) - (u_hit q).1‖ < ρ_step →
          D_m.disc.core x = C0.disc.disc.core x ∨
          (D_m.disc.core x ∈ Zone q ∧ D_m.disc.core x ∉ T6.Φ '' S3.image)) ∧
        (∀ x : ClosedD2, D_m.disc.core x ∈ T6.Φ '' S3.image →
          ∃ q : Fin N, m ≤ q.1 ∧ x = u_hit q) ∧
        (∀ q : Fin N, m ≤ q.1 → Disjoint (range D_m.disc.core)
          (range (DS.Δ0 q).disc.framing ∪ range (DS.M0 q).disc.core ∪ closure (V_seam' q))) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨C0.disc, fun _ ⟨p, _, hp⟩ => Set.disjoint_left.mp C0.disc.disc.disjoint_K ⟨p, hp⟩,
        ⟨0, zero_lt_one, fun _ _ => rfl⟩, ?_, ?_, ?_, C0.balanced,
        fun _ _ => rfl, fun _ _ _ => EventuallyEq.rfl,
        fun _ q hq => (Nat.not_lt_zero _ hq).elim, ?_, ?_⟩
      · intro x y hne hEq
        have hEq' : discCoreMap4D C0.disc.disc x.1 = discCoreMap4D C0.disc.disc y.1 := by
          rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hEq
        exact (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hEq').mpr
          (C0.transverse x.1 x.2 y.1 y.2 (fun h => hne (Subtype.ext h)) hEq')
      · convert hCsl_dp_fin using 1; ext p; simp [hC0_core]
      · intro x y z hxy hxz hyz h1 h2
        have h1' : discCoreMap4D C0.disc.disc x.1 = discCoreMap4D C0.disc.disc y.1 := by
          rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact h1
        have h2' : discCoreMap4D C0.disc.disc x.1 = discCoreMap4D C0.disc.disc z.1 := by
          rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact h2
        rcases C0.no_triple x.1 x.2 y.1 y.2 z.1 z.2 h1' h2' with h | h | h
        · exact hxy (Subtype.ext h)
        · exact hxz (Subtype.ext h)
        · exact hyz (Subtype.ext h)
      · intro x hx
        obtain ⟨q, rfl⟩ := (hHit_sl x).mp (hC0_core x ▸ hx)
        exact ⟨q, Nat.zero_le _, rfl⟩
      · intro q _
        rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩ hq
        have hsub : range (DS.Δ0 q).disc.framing ∪ range (DS.M0 q).disc.core ∪ closure (V_seam' q) ⊆ Sp q :=
          union_subset_union_left _ (union_subset_union_right _ (DS.M0 q).disc.range_core_subset)
        exact Set.disjoint_left.mp (hCsl_disj_sp q) ⟨u, (hC0_core u).symm⟩ (hsub hq)
    | succ m ih =>
      intro hm_le
      have hm_lt : m < N := Nat.lt_of_succ_le hm_le
      obtain ⟨D_m, hDm_U, ⟨R_m, hRm_lt, hRm_eq⟩, hDm_sign, hDm_fin, hDm_nt, hDm_bal,
        hDm_out, hDm_nhds, hDm_in, hDm_hits, hDm_disj⟩ := ih (Nat.le_of_lt hm_lt)
      let q : Fin N := ⟨m, hm_lt⟩
      -- Compress `(DS.M0 q, DS.Δ0 q)` linearly so `range M0'_q.framing` avoids `range D_m.core ∪ range C0.b.map`!
      have hDm_core_cpt : IsCompact (range D_m.disc.core) := isCompact_range D_m.disc.core.continuous
      have hCb_cpt : IsCompact (range C0.b.map) := by
        have : CompactSpace attachingRegion :=
          isCompact_iff_compactSpace.mp ((isClosed_sphere (x := (0 : Euc2)) (ε := 1)).preimage
            (continuous_subtype_val.comp continuous_fst)).isCompact
        exact isCompact_range C0.b.isEmbedding.continuous
      have hMq_sub_V : range (DS.M0 q).disc.core ⊆ (range D_m.disc.core ∪ range C0.b.map)ᶜ := by
        rintro y hy (h1 | h2)
        · exact Set.disjoint_left.mp (hDm_disj q le_rfl) h1 (Or.inl (Or.inr hy))
        · have hSp := hC0_bdy h2
          exact hSp (Or.inl (mem_iUnion.mpr ⟨q, Or.inl (Or.inr ((DS.M0 q).disc.range_core_subset hy))⟩))
      obtain ⟨b_mq, M_q, Δ_q, hbmq_sub, hMq_V, hMq_sub, hΔq_sub, hMq_open_sub, hΔq_open_sub,
        hMq_col_sub, hMq_inj_imp, hMq_cm, hΔq_cm, hMq_core, hΔq_core⟩ :=
        sub1E_pair_linearNormalCompress (DS.M0 q) (DS.Δ0 q)
          (hDm_core_cpt.union hCb_cpt).isClosed.isOpen_compl hMq_sub_V
      have hMq_range_core : range M_q.disc.core = range (DS.M0 q).disc.core := by
        ext y; simp [hMq_core]
      have hΔq_range_core : range Δ_q.disc.core = range (DS.Δ0 q).disc.core := by
        ext y; simp [hΔq_core]
      -- Build `Z_q` and compact `C_avoid_q` avoiding `R3_out` and all future `q' > q` dual-sphere targets!
      let Z_q : Set Euc2 :=
        ((Finset.univ.image x_start ∪ Finset.univ.image DS.x_end : Finset Euc2) : Set Euc2) \
          {x_start q, DS.x_end q}
      have hZq_fin : Z_q.Finite := (Finset.finite_toSet _).subset sdiff_subset
      have hFarc_sub_S3 : discCoreMap4D DS.F_patch '' (OpenD2 \ Z_q) ⊆ T6.Φ '' S3.image := by
        rintro _ ⟨x, ⟨hxO, _⟩, rfl⟩
        rw [discCoreMap4D_eq_core DS.F_patch ⟨x, ball_subset_closedBall hxO⟩]
        exact hF_core_sub_S3 ⟨_, rfl⟩
      let C_avoid_q : Set M :=
        R3_out ∪ ⋃ q' ∈ {q' : Fin N | q' ≠ q},
          (range (DS.Δ0 q').disc.framing ∪ range (DS.M0 q').disc.core ∪ closure (V_seam' q'))
      have hCav_cpt : IsCompact C_avoid_q :=
        hR3out_cpt.union ((finite_univ.subset (subset_univ _)).isCompact_biUnion fun q' _ =>
          ((isCompact_range (DS.Δ0 q').disc.framing.continuous).union
            (isCompact_range (DS.M0 q').disc.core.continuous)).union (hVs' q').2.1)
      have hCav_disj : Disjoint (discCoreMap4D DS.F_patch '' (OpenD2 \ Z_q)) C_avoid_q := by
        rw [Set.disjoint_left]; rintro _ ⟨u, ⟨huO, huZ⟩, rfl⟩ (hR | hU)
        · exact hR.2 ⟨⟨u, ball_subset_closedBall huO⟩, huO,
            (discCoreMap4D_eq_core DS.F_patch ⟨u, ball_subset_closedBall huO⟩).symm⟩
        · rcases mem_iUnion₂.mp hU with ⟨q', hq'ne, (hΔ | hM) | hV⟩
          · exact Set.disjoint_left.mp (DS.Δ_V_disj_r3 q') (Or.inl hΔ)
              (hFarc_sub_S3 ⟨u, ⟨huO, huZ⟩, rfl⟩)
          · rcases hM with ⟨w, hwEq⟩
            have hEq := hwEq.trans (discCoreMap4D_eq_core DS.F_patch ⟨u, ball_subset_closedBall huO⟩)
            have hu_eq : u = DS.x_end q' := (DS.M_hit_uniq q' w ⟨u, ball_subset_closedBall huO⟩ hEq).2
            apply huZ
            refine ⟨Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨q', Finset.mem_univ _, hu_eq.symm⟩)), ?_⟩
            rintro (h1 | h2)
            · exact hxs_ne_xe q q' (h1.symm.trans hu_eq)
            · exact hq'ne (DS.x_end_inj (hu_eq.symm.trans h2))
          · exact Set.disjoint_left.mp (DS.Δ_V_disj_r3 q') (Or.inr ((hVs' q').2.2.2 hV))
              (hFarc_sub_S3 ⟨u, ⟨huO, huZ⟩, rfl⟩)
      have hBdy_avoid_Cav : Disjoint (range b_mq.map) C_avoid_q := by
        rw [Set.disjoint_left]; rintro y hy (hR | hU)
        · exact Set.disjoint_left.mp (DS.Δ_V_disj_r3 q)
            (Or.inr ((DS.V_seam_props q).2.1 (hbmq_sub hy))) hR.1
        · rcases mem_iUnion₂.mp hU with ⟨q', hq'ne, hmem⟩
          have hy_q : y ∈ range (DS.Δ0 q).disc.framing ∪ range (DS.M0 q).disc.framing ∪ DS.V_seam q :=
            Or.inr ((DS.V_seam_props q).2.1 (hbmq_sub hy))
          have hy_q' : y ∈ range (DS.Δ0 q').disc.framing ∪ range (DS.M0 q').disc.framing ∪ DS.V_seam q' := by
            rcases hmem with (h1 | h2) | h3
            · exact Or.inl (Or.inl h1)
            · exact Or.inl (Or.inr ((DS.M0 q').disc.range_core_subset h2))
            · exact Or.inr ((hVs' q').2.2.2 h3)
          exact Set.disjoint_left.mp (DS.sp_pw hq'ne.symm) hy_q hy_q'
      have huq_out_prev : ∀ q' : Fin N, q'.1 < m → ρ_step < ‖(u_hit q).1 - (u_hit q').1‖ := fun q' hq' => by
        by_contra hle; push Not at hle
        have hne : q' ≠ q := fun h => by have := congrArg Fin.val h; dsimp [q] at this; omega
        exact Set.disjoint_left.mp (hρs_pw q' q hne) (mem_closedBall_self hρs_pos.le)
          (mem_closedBall.mpr (by rw [dist_eq_norm, norm_sub_rev]; exact hle))
      have hDm_at_q : D_m.disc.core (u_hit q) = discCoreMap4D DS.F_patch (x_start q) := by
        rw [hDm_out (u_hit q) (fun q' hq' => (huq_out_prev q' hq').le), hC0_core, (hDone_sl q).1]
      have hDm_nhds_q : discCoreMap4D D_m.disc =ᶠ[𝓝 (u_hit q).1] discCoreMap4D C0.disc.disc :=
        hDm_nhds (u_hit q) (hu_open q) huq_out_prev
      -- Execute `p1bStep3_sub1E_eliminate_crossing_coreLoc` at step `q`!
      obtain ⟨D_next, ρ₀, hρ₀_pos, hρ₀_le, hDn_U, ⟨R_n, hRn_lt, hRn_eq⟩, hDn_sign, hDn_fin, hDn_nt,
        hDn_bal, hDn_out, hDn_nhds, hDn_in⟩ :=
        p1bStep3_sub1E_eliminate_crossing_coreLoc P.orient DS.F_patch DS.F_bij D_m hDm_sign hDm_fin hDm_nt
          M_q (hMq_inj_imp (DS.M0_inj q)) Δ_q
          ((DS.Δ_open_disj_M q).mono hΔq_open_sub hMq_open_sub)
          (by simpa [hΔq_core, hΔq_cm] using DS.Δ_sign q)
          (by convert DS.Δ_fin q using 1; ext p; simp [hΔq_core])
          (by simpa [hΔq_core] using DS.Δ_nt q)
          (by
            have hEqBal : discSelfInterSignSum P.orient Δ_q.disc = discSelfInterSignSum P.orient (DS.Δ0 q).disc := by
              unfold discSelfInterSignSum selfInterSignSum4D
              dsimp only
              change (if h : (orderedDPSet4D (discCoreMap4D Δ_q.disc)).Finite then
                  (∑ p ∈ h.toFinset, manifoldTransverseSign4D P.orient (discCoreMap4D Δ_q.disc) (discCoreMap4D Δ_q.disc) p.1 p.2) / 2
                else 0) =
                (if h : (orderedDPSet4D (discCoreMap4D (DS.Δ0 q).disc)).Finite then
                  (∑ p ∈ h.toFinset, manifoldTransverseSign4D P.orient (discCoreMap4D (DS.Δ0 q).disc) (discCoreMap4D (DS.Δ0 q).disc) p.1 p.2) / 2
                else 0)
              rw [hΔq_cm]
            exact hEqBal.trans (DS.Δ_bal q))
          (hxs_open q) (DS.x_end_open q).1 (hxs_ne_xe q q) hZq_fin (fun h => h.2 (Or.inl rfl))
          (fun h => h.2 (Or.inr rfl)) (hu_open q)
          ((discCoreMap4D_eq_core D_m.disc (u_hit q)).trans hDm_at_q)
          (by
            rw [manifoldTransverseSign4D_congr_nhds P.orient hDm_nhds_q EventuallyEq.rfl, hC0_cm]
            exact (hDone_sl q).2.2)
          (by rw [hMq_cm]; exact DS.M_hit_eq q)
          (by rw [hMq_cm]; exact DS.M_hit_transv q)
          (fun x₁ x₂ hx₁ hx₂ hEq => by
            have h1 := DS.F_inj (by
              have hc1 := discCoreMap4D_eq_core DS.F_patch ⟨x₁, ball_subset_closedBall hx₁.1⟩
              have hc2 := discCoreMap4D_eq_core DS.F_patch ⟨x₂, ball_subset_closedBall hx₂.1⟩
              exact hc1.symm.trans (hEq.trans hc2))
            exact congrArg (fun p : StandardHandle => (p.1 : Euc2)) h1)
          (fun x₁ hx₁ x₂ hEq => by
            have h1 := DS.F_inj (hEq.trans (discCoreMap4D_eq_core DS.F_patch ⟨x₁, ball_subset_closedBall hx₁.1⟩))
            exact congrArg (fun p : StandardHandle => (p.1 : Euc2)) h1)
          (fun x hx => by
            obtain ⟨q', hq'ge, rfl⟩ := hDm_hits x (hFarc_sub_S3 hx)
            rcases hx with ⟨u, ⟨huO, huZ⟩, huEq⟩
            have hEq_q' : D_m.disc.core (u_hit q') = discCoreMap4D DS.F_patch (x_start q') := by
              rw [hDm_out (u_hit q') (fun q'' hq'' => by
                by_contra hlt; push Not at hlt
                have hne : q'' ≠ q' := fun h => by have := congrArg Fin.val h; omega
                exact Set.disjoint_left.mp (hρs_pw q'' q' hne) (mem_closedBall_self hρs_pos.le)
                  (mem_closedBall.mpr (by rw [dist_eq_norm, norm_sub_rev]; exact hlt.le))),
                hC0_core, (hDone_sl q').1]
            have hu_eq : u = x_start q' := by
              have h1 := DS.F_inj (by
                have hc1 := discCoreMap4D_eq_core DS.F_patch ⟨u, ball_subset_closedBall huO⟩
                have hc2 := discCoreMap4D_eq_core DS.F_patch ⟨x_start q', ball_subset_closedBall (hxs_open q')⟩
                exact hc1.symm.trans ((huEq.trans hEq_q').trans hc2))
              exact congrArg (fun p : StandardHandle => (p.1 : Euc2)) h1
            by_contra hne
            have hq'ne : q' ≠ q := fun h => hne (by subst h; rfl)
            apply huZ
            refine ⟨Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨q', Finset.mem_univ _, hu_eq.symm⟩)), ?_⟩
            rintro (h1 | h2)
            · exact hq'ne (hxs_inj (hu_eq.symm.trans h1))
            · exact hxs_ne_xe q' q (hu_eq.symm.trans h2))
          (fun x hne hEq => by
            have hEq' : D_m.disc.core x ∈ T6.Φ '' S3.image := by
              rw [hEq, hDm_at_q, discCoreMap4D_eq_core DS.F_patch ⟨x_start q, ball_subset_closedBall (hxs_open q)⟩]
              exact hF_core_sub_S3 ⟨_, rfl⟩
            obtain ⟨q', hq'ge, rfl⟩ := hDm_hits x hEq'
            have hEq0 : C0.disc.disc.core (u_hit q') = C0.disc.disc.core (u_hit q) := by
              rw [← hDm_out (u_hit q') (fun q'' hq'' => by
                    by_contra hlt; push Not at hlt
                    have hne'' : q'' ≠ q' := fun h => by have := congrArg Fin.val h; omega
                    exact Set.disjoint_left.mp (hρs_pw q'' q' hne'') (mem_closedBall_self hρs_pos.le)
                      (mem_closedBall.mpr (by rw [dist_eq_norm, norm_sub_rev]; exact hlt.le))),
                  ← hDm_out (u_hit q) (fun q'' hq'' => (huq_out_prev q'' hq'').le)]
              exact hEq
            have hsub := (hDone_sl q).2.1 (u_hit q') (by simpa [hC0_core] using hEq0)
            exact hne (congrArg Subtype.val hsub))
          (fun w hw => by
            rcases hw with ⟨u, ⟨huO, _⟩, huEq⟩
            have h1 : (DS.M0 q).disc.core w = DS.F_patch.core ⟨u, ball_subset_closedBall huO⟩ :=
              (hMq_core w).symm.trans (huEq.symm.trans (discCoreMap4D_eq_core DS.F_patch ⟨u, ball_subset_closedBall huO⟩))
            exact (DS.M_hit_uniq q w _ h1).1)
          ((DS.M_col_disj_r3 q).mono hMq_col_sub hFarc_sub_S3)
          ((DS.Δ_V_disj_r3 q).mono (by rw [hΔq_range_core]; exact (DS.Δ0 q).disc.range_core_subset.trans subset_union_left)
            hFarc_sub_S3)
          (V_seam' q) (hVs' q).1 (hbmq_sub.trans (hVs' q).2.2.1)
          ((DS.V_seam_props q).2.2.mono_left (subset_closure.trans (hVs' q).2.2.2))
          ((DS.Δ_V_disj_r3 q).mono (hbmq_sub.trans ((DS.V_seam_props q).2.1.trans subset_union_right)) hFarc_sub_S3)
          ((hDm_disj q le_rfl).mono_right (by rw [hΔq_range_core]; exact (DS.Δ0 q).disc.range_core_subset.trans (subset_union_left.trans subset_union_left)))
          (Set.disjoint_left.mpr fun y h1 h2 => hMq_V h2 (Or.inl h1))
          ((hDm_disj q le_rfl).mono_right (subset_closure.trans subset_union_right))
          (Set.disjoint_left.mpr fun y h1 h2 => hC0_bdy h1 (Or.inl (mem_iUnion.mpr ⟨q, Or.inl (Or.inl (hΔq_sub h2))⟩)))
          (Set.disjoint_left.mpr fun y h1 h2 => hMq_V h2 (Or.inr h1))
          (Set.disjoint_left.mpr fun y h1 h2 => hC0_bdy h1 (Or.inl (mem_iUnion.mpr ⟨q, Or.inr (subset_closure h2)⟩)))
          (Set.disjoint_left.mpr fun y h1 h2 => by
            rcases h2 with ⟨u, ⟨huO, _⟩, rfl⟩
            exact hC0_bdy h1 (Or.inr ⟨⟨u, ball_subset_closedBall huO⟩,
              (discCoreMap4D_eq_core DS.F_patch _).symm⟩))
          hCav_cpt hCav_disj hBdy_avoid_Cav hU_open hDm_U
          (hΔq_sub.trans ((subset_union_left.trans subset_union_left).trans ((DS.sp_sub q).trans (sdiff_subset.trans hW_U))))
          (hMq_sub.trans ((subset_union_right.trans subset_union_left).trans ((DS.sp_sub q).trans (sdiff_subset.trans hW_U))))
          ((subset_closure.trans (hVs' q).2.2.2).trans (subset_union_right.trans ((DS.sp_sub q).trans (sdiff_subset.trans hW_U))))
          (hFarc_sub_S3.trans ((image_mono (sub1E_r3_image_sub_W T6 dec i₁ i₂)).trans hW_U))
          hρs_pos
      -- Classify any new point in `‖x.1 - (u_hit q).1‖ < ρ₀`: in `Zone q`, off `T6.Φ '' S3.image`, and off `C_avoid_q`!
      have hNew_prop : ∀ x : ClosedD2, ‖(x : Euc2) - (u_hit q).1‖ < ρ₀ →
          D_next.disc.core x ∈ Zone q ∧ D_next.disc.core x ∉ T6.Φ '' S3.image ∧
          (∀ q' : Fin N, q' ≠ q → D_next.disc.core x ∉
            range (DS.Δ0 q').disc.framing ∪ range (DS.M0 q').disc.core ∪ closure (V_seam' q')) := by
        intro x hx
        have hloc := hDn_in x hx
        have hZ : D_next.disc.core x ∈ Zone q := by
          rcases hloc with (((h1 | h2) | h3) | h4) | h5
          · left; left; left; left; rwa [← hΔq_range_core]
          · left; left; left; right; exact h2
          · left; left; right; exact hMq_col_sub h3
          · left; right; rcases h4 with ⟨w, hw, hEq⟩; exact ⟨w, hw, (hMq_core w).symm.trans hEq⟩
          · right; exact h5.1
        have hnS3 : D_next.disc.core x ∉ T6.Φ '' S3.image := fun hS3 => by
          rcases hloc with (((h1 | h2) | h3) | h4) | h5
          · rw [hΔq_range_core] at h1
            exact Set.disjoint_left.mp (DS.Δ_V_disj_r3 q) (Or.inl ((DS.Δ0 q).disc.range_core_subset h1)) hS3
          · exact Set.disjoint_left.mp (DS.Δ_V_disj_r3 q) (Or.inr ((hVs' q).2.2.2 (subset_closure h2))) hS3
          · exact Set.disjoint_left.mp (DS.M_col_disj_r3 q) (hMq_col_sub h3) hS3
          · rcases h4 with ⟨w, hwne, hwEq⟩
            have hM : (DS.M0 q).disc.core w ∈ T6.Φ '' S3.image := (hMq_core w).symm.trans hwEq ▸ hS3
            obtain ⟨u, _, huEq⟩ := DS.M_r3_loc q (w, ⟨0, mem_closedBall_self zero_le_one⟩) hM
            exact hwne (DS.M_hit_uniq q w u huEq.symm).1
          · have hnR3 : D_next.disc.core x ∉ R3_out := fun hR => h5.2.2 (Or.inl hR)
            have hinO : D_next.disc.core x ∈ DS.F_patch.core '' {u : ClosedD2 | (u : Euc2) ∈ OpenD2} := by
              by_contra hno; exact hnR3 ⟨hS3, hno⟩
            exact h5.1.2 (image_subset_range _ _ hinO)
        have hnOther : ∀ q' : Fin N, q' ≠ q → D_next.disc.core x ∉
            range (DS.Δ0 q').disc.framing ∪ range (DS.M0 q').disc.core ∪ closure (V_seam' q') := by
          intro q' hq'ne hmem
          have hmem' : D_next.disc.core x ∈ range (DS.Δ0 q').disc.framing ∪ range (DS.M0 q').disc.framing ∪ DS.V_seam q' := by
            rcases hmem with (h1 | h2) | h3
            · exact Or.inl (Or.inl h1)
            · exact Or.inl (Or.inr ((DS.M0 q').disc.range_core_subset h2))
            · exact Or.inr ((hVs' q').2.2.2 h3)
          rcases hloc with (((h1 | h2) | h3) | h4) | h5
          · rw [hΔq_range_core] at h1
            exact Set.disjoint_left.mp (DS.sp_pw hq'ne.symm)
              (Or.inl (Or.inl ((DS.Δ0 q).disc.range_core_subset h1))) hmem'
          · exact Set.disjoint_left.mp (DS.sp_pw hq'ne.symm)
              (Or.inr ((hVs' q).2.2.2 (subset_closure h2))) hmem'
          · exact Set.disjoint_left.mp (DS.sp_pw hq'ne.symm)
              (Or.inl (Or.inr (image_subset_range _ _ (hMq_col_sub h3)))) hmem'
          · rcases h4 with ⟨w, _, hwEq⟩
            exact Set.disjoint_left.mp (DS.sp_pw hq'ne.symm)
              (Or.inl (Or.inr ((DS.M0 q).disc.range_core_subset ⟨w, (hMq_core w).symm.trans hwEq⟩))) hmem'
          · exact h5.2.2 (Or.inr (mem_iUnion₂.mpr ⟨q', hq'ne, hmem⟩))
        exact ⟨hZ, hnS3, hnOther⟩
      refine ⟨D_next, hDn_U, ⟨max R_m R_n, max_lt hRm_lt hRn_lt, fun p hp =>
          (hRn_eq p ((le_max_right R_m R_n).trans hp)).trans (hRm_eq p ((le_max_left R_m R_n).trans hp))⟩,
        hDn_sign, hDn_fin, hDn_nt, hDn_bal.trans hDm_bal, ?_, ?_, ?_, ?_, ?_⟩
      · intro x hx
        rw [hDn_out x (hρ₀_le.trans (hx q (Nat.lt_succ_self m)))]
        exact hDm_out x (fun q' hq' => hx q' (Nat.lt_succ_of_lt hq'))
      · intro x hxo hx
        exact (hDn_nhds x hxo (lt_of_le_of_lt hρ₀_le (hx q (Nat.lt_succ_self m)))).trans
          (hDm_nhds x hxo (fun q' hq' => hx q' (Nat.lt_succ_of_lt hq')))
      · intro x q' hq' hx
        by_cases hEq : q' = q
        · subst hEq
          by_cases hlt : ‖(x : Euc2) - (u_hit q).1‖ < ρ₀
          · exact Or.inr ⟨(hNew_prop x hlt).1, (hNew_prop x hlt).2.1⟩
          · left; rw [hDn_out x (not_lt.mp hlt)]
            exact hDm_out x (fun q'' hq'' => by
              by_contra hlt2; push Not at hlt2
              have hne : q'' ≠ q := fun h => by have := congrArg Fin.val h; dsimp [q] at this; omega
              exact Set.disjoint_left.mp (hρs_pw q'' q hne)
                (mem_closedBall.mpr (by rw [dist_eq_norm]; exact hlt2.le))
                (mem_closedBall.mpr (by rw [dist_eq_norm]; exact hx.le)))
        · have hlt : q'.1 < m := by have : q'.1 ≠ m := fun h => hEq (Fin.ext h); omega
          have hge_q : ρ_step ≤ ‖(x : Euc2) - (u_hit q).1‖ := by
            by_contra hlt2; push Not at hlt2
            exact Set.disjoint_left.mp (hρs_pw q' q hEq)
              (mem_closedBall.mpr (by rw [dist_eq_norm]; exact hx.le))
              (mem_closedBall.mpr (by rw [dist_eq_norm]; exact hlt2.le))
          rw [hDn_out x (hρ₀_le.trans hge_q)]
          exact hDm_in x q' hlt hx
      · intro x hx
        by_cases hlt : ‖(x : Euc2) - (u_hit q).1‖ < ρ₀
        · exact ((hNew_prop x hlt).2.1 hx).elim
        · have hge := not_lt.mp hlt
          rw [hDn_out x hge] at hx
          obtain ⟨q', hq'ge, rfl⟩ := hDm_hits x hx
          have hq'ne : q' ≠ q := fun h => by
            subst h; simp only [sub_self, norm_zero] at hge; linarith
          exact ⟨q', by have : q'.1 ≠ m := fun h => hq'ne (Fin.ext h); omega, rfl⟩
      · intro q' hq'
        have hq'ne : q' ≠ q := fun h => by have := congrArg Fin.val h; dsimp [q] at this; omega
        rw [Set.disjoint_left]; rintro _ ⟨x, rfl⟩ hmem
        by_cases hlt : ‖(x : Euc2) - (u_hit q).1‖ < ρ₀
        · exact (hNew_prop x hlt).2.2 q' hq'ne hmem
        · rw [hDn_out x (not_lt.mp hlt)] at hmem
          exact Set.disjoint_left.mp (hDm_disj q' (Nat.le_of_succ_le hq')) ⟨x, rfl⟩ hmem
  obtain ⟨D_N, _, ⟨R_col, hRcol_lt, hRcol_eq⟩, hDN_sign, hDN_fin, hDN_nt, hDN_bal,
    hDN_out, hDN_nhds, hDN_in, hDN_hits, _⟩ := hInd N le_rfl
  -- Restore exact `𝓝ˢ attachingCircle` collar germ of `C0`!
  obtain ⟨b_G, D_fixed, _, _, hDF_core, hDF_cm_open, hDF_bal, hDF_germ⟩ :=
    p1bStep3_sub1E_restore_collar_germ C0.disc D_N hRcol_lt hRcol_eq
  have hDF_dp_open : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D D_fixed.disc u = discCoreMap4D D_fixed.disc v → ‖u‖ < 1 ∧ ‖v‖ < 1 := by
    intro u hu v hv huv hEq
    have hEq' : D_fixed.disc.core ⟨u, hu⟩ = D_fixed.disc.core ⟨v, hv⟩ := by
      rw [← discCoreMap4D_eq_core D_fixed.disc ⟨u, hu⟩, ← discCoreMap4D_eq_core D_fixed.disc ⟨v, hv⟩]; exact hEq
    have h1 : ∀ a c : ClosedD2, a ≠ c → D_fixed.disc.core a = D_fixed.disc.core c → ‖(a : Euc2)‖ < 1 := by
      intro a c hac he; by_contra hge
      have ha1 : ‖(a : Euc2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp a.2) (le_of_not_gt hge)
      exact hac (Subtype.ext (D_fixed.zeroSheetPush_boundary_unique ha1 c.2
        ((D_fixed.zeroSheetPush_eq_core a).trans (he.trans (D_fixed.zeroSheetPush_eq_core c).symm))).symm)
    exact ⟨h1 ⟨u, hu⟩ ⟨v, hv⟩ (fun h => huv (congrArg Subtype.val h)) hEq',
           h1 ⟨v, hv⟩ ⟨u, hu⟩ (fun h => huv (congrArg Subtype.val h).symm) hEq'.symm⟩
  have hDF_tr : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D D_fixed.disc u = discCoreMap4D D_fixed.disc v →
      IsManifoldTransverseAt 4 (discCoreMap4D D_fixed.disc) (discCoreMap4D D_fixed.disc) u v := by
    intro u hu v hv huv hEq
    obtain ⟨ho1, ho2⟩ := hDF_dp_open u hu v hv huv hEq
    have hEqN : D_N.disc.core ⟨u, hu⟩ = D_N.disc.core ⟨v, hv⟩ := by
      rw [← hDF_core, ← hDF_core, ← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core]; exact hEq
    have hsgn := hDN_sign ⟨u, hu⟩ ⟨v, hv⟩ (fun h => huv (congrArg Subtype.val h)) hEqN
    rw [← manifoldTransverseSign4D_congr_nhds P.orient (hDF_cm_open u (mem_ball_zero_iff.mpr ho1))
      (hDF_cm_open v (mem_ball_zero_iff.mpr ho2))] at hsgn
    exact (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hEq).mp hsgn
  have hDF_nt : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
      discCoreMap4D D_fixed.disc u = discCoreMap4D D_fixed.disc v →
      discCoreMap4D D_fixed.disc u = discCoreMap4D D_fixed.disc w → u = v ∨ u = w ∨ v = w := by
    intro u hu v hv w hw h1 h2
    by_contra hno; push Not at hno
    have h1' : D_N.disc.core ⟨u, hu⟩ = D_N.disc.core ⟨v, hv⟩ := by
      rw [← hDF_core, ← hDF_core, ← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core]; exact h1
    have h2' : D_N.disc.core ⟨u, hu⟩ = D_N.disc.core ⟨w, hw⟩ := by
      rw [← hDF_core, ← hDF_core, ← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core]; exact h2
    exact hDN_nt ⟨u, hu⟩ ⟨v, hv⟩ ⟨w, hw⟩ (fun h => hno.1 (congrArg Subtype.val h))
      (fun h => hno.2.1 (congrArg Subtype.val h)) (fun h => hno.2.2 (congrArg Subtype.val h)) h1' h2'
  let C' : SwarmLevel4OutletDisk P.orient OG.obstacleWExt g_C ψ_C D_oC U_modC :=
    { b := b_G
      disc := D_fixed
      dp_open := hDF_dp_open
      transverse := hDF_tr
      no_triple := hDF_nt
      balanced := (hDF_bal P.orient).trans hDN_bal
      collar := C0.collar.trans hDF_germ.symm
      D_diffeo := C0.D_diffeo
      D_germ := C0.D_germ
      model_open := C0.model_open
      model_disk := C0.model_disk }
  -- Build open `O_X3 ⊇ X_forbid` disjoint from `Sp_all ∪ range DS.F_patch.framing ∪ ⋃ q, C0.core '' closedBall (u_hit q) ρ_step`!
  let K_bad : Set M :=
    Sp_all ∪ range DS.F_patch.framing ∪
      ⋃ q : Fin N, C0.disc.disc.core '' {x : ClosedD2 | ‖(x : Euc2) - (u_hit q).1‖ ≤ ρ_step}
  have hKbad_cpt : IsCompact K_bad :=
    (hSp_all_cpt.union hFfr_cpt).union (isCompact_iUnion fun q =>
      (isClosed_le (continuous_subtype_val.sub continuous_const).norm continuous_const).isCompact.image
        C0.disc.disc.core.continuous)
  let O_X3 : Set M := K_badᶜ
  have hX_OX3 : X_forbid ⊆ O_X3 := fun x hx hbad => by
    have hK : x ∈ K_other := hX_sub_K hx
    rcases hbad with (hSp | hFr) | hB
    · rcases mem_iUnion.mp hSp with ⟨q, (h1 | h2) | h3⟩
      · exact (DS.sp_sub q (Or.inl (Or.inl h1))).2 (Or.inl hK)
      · exact (DS.sp_sub q (Or.inl (Or.inr h2))).2 (Or.inl hK)
      · exact (DS.sp_sub q (Or.inr ((hVs' q).2.2.2 h3))).2 (Or.inl hK)
    · exact (DS.F_range_sub hFr).2 hK
    · rcases mem_iUnion.mp hB with ⟨q, u, hu, rfl⟩
      exact hρs_nK q u hu hK
  have hZone_sub_Kbad : ∀ q : Fin N, Zone q ⊆ K_bad := fun q y hy => by
    rcases hy with (((h1 | h2) | h3) | h4) | h5
    · exact Or.inl (Or.inl (mem_iUnion.mpr ⟨q, Or.inl (Or.inl ((DS.Δ0 q).disc.range_core_subset h1))⟩))
    · exact Or.inl (Or.inl (mem_iUnion.mpr ⟨q, Or.inr (subset_closure h2)⟩))
    · exact Or.inl (Or.inl (mem_iUnion.mpr ⟨q, Or.inl (Or.inr (image_subset_range _ _ h3))⟩))
    · exact Or.inl (Or.inl (mem_iUnion.mpr ⟨q, Or.inl (Or.inr ((DS.M0 q).disc.range_core_subset (image_subset_range _ _ h4)))⟩))
    · exact Or.inl (Or.inr h5.1)
  have hDisj_S3 : Disjoint (range C'.disc.disc.core) (T6.Φ '' S3.image) := by
    rw [Set.disjoint_left]; rintro _ ⟨x, rfl⟩ hx
    change D_fixed.disc.core x ∈ T6.Φ '' S3.image at hx
    rw [hDF_core x] at hx
    obtain ⟨q, hq, _⟩ := hDN_hits x hx
    exact absurd hq (not_le.mpr q.2)
  refine ⟨C', O_X3, hDisj_S3, ?_, C'.disc.disc.disjoint_K.mono_left C'.disc.disc.range_core_subset,
    ?_, ?_, hKbad_cpt.isClosed.isOpen_compl, hX_OX3, ?_, ?_⟩
  · convert hDN_fin using 1; ext p; change (p.1 ≠ p.2 ∧ D_fixed.disc.core p.1 = D_fixed.disc.core p.2) ↔ _; simp [hDF_core]
  · rintro _ ⟨x, rfl⟩
    change D_fixed.disc.core x ∈ _
    rw [hDF_core x]
    by_cases hall : ∀ q : Fin N, ρ_step ≤ ‖(x : Euc2) - (u_hit q).1‖
    · left; rw [hDN_out x (fun q _ => hall q), hC0_core x]; exact ⟨x, rfl⟩
    · push Not at hall; obtain ⟨q, hq⟩ := hall
      rcases hDN_in x q q.2 hq with hEq | ⟨hZ, hnS3⟩
      · left; rw [hEq, hC0_core x]; exact ⟨x, rfl⟩
      · right; have hWK := hZone_sub_WK q hZ; exact ⟨hWK.1, fun h => h.elim hWK.2 hnS3⟩
  · intro u hu
    change D_fixed.disc.core u = C_slid.disc.disc.core u
    rw [hDF_core u, ← hC0_core u]
    by_cases hall : ∀ q : Fin N, ρ_step ≤ ‖(u : Euc2) - (u_hit q).1‖
    · exact hDN_out u (fun q _ => hall q)
    · push Not at hall; obtain ⟨q, hq⟩ := hall
      rcases hDN_in u q q.2 hq with hEq | ⟨hZ, _⟩
      · exact hEq
      · exfalso
        rcases hu with h1 | h2
        · exact hρs_nK q u hq.le (hC0_core u ▸ h1)
        · exact (hZone_sub_WK q hZ).2 (hDF_core u ▸ h2)
  · intro u hu
    change D_fixed.disc.core u = C_slid.disc.disc.core u
    rw [hDF_core u, ← hC0_core u]
    by_cases hall : ∀ q : Fin N, ρ_step ≤ ‖(u : Euc2) - (u_hit q).1‖
    · exact hDN_out u (fun q _ => hall q)
    · push Not at hall; obtain ⟨q, hq⟩ := hall
      exfalso
      rcases hu with h1 | h2
      · exact h1 (Or.inr (mem_iUnion.mpr ⟨q, u, hq.le, hC0_core u⟩))
      · rcases hDN_in u q q.2 hq with hEq | ⟨hZ, _⟩
        · exact h2 (Or.inr (mem_iUnion.mpr ⟨q, u, hq.le, ((hDF_core u).trans hEq).symm⟩))
        · exact h2 (hZone_sub_Kbad q (hDF_core u ▸ hZ))
  · intro u hu
    by_cases huo : (u : Euc2) ∈ OpenD2
    · have hgt : ∀ q : Fin N, q.1 < N → ρ_step < ‖(u : Euc2) - (u_hit q).1‖ := fun q _ => by
        by_contra hle; push Not at hle
        exact hu (Or.inr (mem_iUnion.mpr ⟨q, u, hle, hC0_core u⟩))
      exact (hDF_cm_open u.1 huo).trans ((hDN_nhds u huo hgt).trans (Filter.EventuallyEq.of_eq hC0_cm))
    · have hu1 : ‖(u : Euc2)‖ = 1 :=
        le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp (by simpa [OpenD2, mem_ball_zero_iff] using huo))
      exact (sub1E_collar_nhds_of_bdy D_fixed.disc C0.disc.disc hDF_germ hu1).trans
        (Filter.EventuallyEq.of_eq hC0_cm)

end ElimHitsOnPatch

/-! ## Section 5 — Main Balanced Stage-3 Hit-Clearing Theorem -/

section Stage3ClearMain

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

/-- **Balanced Stage-3 Hit-Clearing Engine (`p1bStep3_sub1E_stage3_clear_hits_balanced`)**:
Given ANY balanced `SwarmLevel4OutletDisk` `C` with `P1BStep2GoodSurfaceHits` on Stage-3 surface
`S3 := (dec.r₃ i₁ i₂).surface`, closed `K_other` disjoint from `T6.Φ '' (S3.parametrization '' S3.sites.regularInterior)`,
finite `X_forbid ⊆ K_other`, and a dual-sphere factory producing `P1BStep3Stage3DualSpheres`,
eliminates ALL Stage-3 intersections of `C` with zero change to `discSelfInterSignSum`, exact
`collar` preservation, `T6.Φ '' T6.W \ (K_other ∪ T6.Φ '' S3.image)` support localization,
`K_other` pointwise invariance, and open `O_X ⊇ X_forbid` pointwise + `=ᶠ[𝓝 u.1]` invariance! -/
theorem p1bStep3_sub1E_stage3_clear_hits_balanced
    {l : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U l)
    (dec : SixLevelTowerDecomp T6.tower)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet)
    {g_C : FramedCircle} {ψ_C : complexTwoSpace → M}
    {D_oC : ambientSelfMap} {U_modC : Set complexTwoSpace}
    (C : SwarmLevel4OutletDisk P.orient OG.obstacleWExt g_C ψ_C D_oC U_modC)
    (hC_dp_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C.disc.disc.core p.1 = C.disc.disc.core p.2}.Finite)
    (hC_hits : P1BStep2GoodSurfaceHits P.orient C.disc (dec.r₃ i₁ i₂).surface T6.Φ)
    {K_other X_forbid : Set M}
    (hK_cl : IsClosed K_other)
    (hK_disj_reg : Disjoint K_other
      (T6.Φ '' ((dec.r₃ i₁ i₂).surface.parametrization '' (dec.r₃ i₁ i₂).surface.sites.regularInterior)))
    (hX_fin : X_forbid.Finite) (hX_sub_K : X_forbid ⊆ K_other)
    (hDS_factory : ∀ (C_mid : SwarmLevel4OutletDisk P.orient OG.obstacleWExt g_C ψ_C D_oC U_modC)
        (N : ℕ),
      (∃ Φ_mid : SmoothDiffeo4D M,
        (∀ x ∉ T6.Φ '' T6.W, Φ_mid x = x) ∧
        (∀ x ∈ K_other, Φ_mid x = x) ∧
        (∀ u : ClosedD2, C_mid.disc.disc.core u = Φ_mid (C.disc.disc.core u))) →
      P1BStep2GoodSurfaceHits P.orient C_mid.disc (dec.r₃ i₁ i₂).surface T6.Φ →
      Nonempty (P1BStep3Stage3DualSpheres T6 dec i₁ i₂ K_other (range C_mid.disc.disc.core) N)) :
    let S3 := (dec.r₃ i₁ i₂).surface
    ∃ (C' : SwarmLevel4OutletDisk P.orient OG.obstacleWExt g_C ψ_C D_oC U_modC)
      (O_X : Set M),
      Disjoint (range C'.disc.disc.core) (T6.Φ '' S3.image) ∧
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C'.disc.disc.core p.1 = C'.disc.disc.core p.2}.Finite ∧
      Disjoint (range C'.disc.disc.core) OG.obstacleWExt ∧
      range C'.disc.disc.core ⊆
        range C.disc.disc.core ∪ (T6.Φ '' T6.W \ (K_other ∪ T6.Φ '' S3.image)) ∧
      range C'.disc.disc.core ∩ K_other = range C.disc.disc.core ∩ K_other ∧
      (∀ u : ClosedD2, (C.disc.disc.core u ∈ K_other ∨ C'.disc.disc.core u ∈ K_other) →
        C'.disc.disc.core u = C.disc.disc.core u) ∧
      IsOpen O_X ∧ X_forbid ⊆ O_X ∧
      (∀ u : ClosedD2, (C.disc.disc.core u ∈ O_X ∨ C'.disc.disc.core u ∈ O_X) →
        C'.disc.disc.core u = C.disc.disc.core u) ∧
      (∀ u : ClosedD2, C.disc.disc.core u ∈ O_X →
        discCoreMap4D C'.disc.disc =ᶠ[𝓝 u.1] discCoreMap4D C.disc.disc) := by
  classical
  let S3 := (dec.r₃ i₁ i₂).surface
  -- Step 1: Slide all `N` hits onto distinct planar points `z_mid` in `U_pl`.
  obtain ⟨N, u_hit, z_mid, Φ_mid, C_mid, O_bdy, O_X1, hu_inj, hz_inj, hObdy_o, _, hObdy_bdy,
    hObdy_disj, hOX1_o, hX_OX1, hΦm_out, hΦm_Z, hΦm_OX1, hCmid_cm, hCmid_core,
    hz_Upl, hHit_mid, hDone_mid, hGood_mid⟩ :=
    sub1E_slide_all_to_plane T6 dec i₁ i₂ C hC_hits hK_cl hK_disj_reg hX_fin hX_sub_K
  -- Step 2: Invoke the dual-sphere factory on `(C_mid, N)`.
  obtain ⟨DS⟩ := hDS_factory C_mid N
    ⟨Φ_mid, hΦm_out, fun x hx => hΦm_Z x (Or.inl (Or.inl hx)), hCmid_core⟩ hGood_mid
  -- Step 3: Slide `z_mid q → DS.z_patch (x_start q)` avoiding `DS.z_ball` and all dual spheres.
  obtain ⟨V_seam', x_start, Φ_sl, C_slid, O_X2, hVs', hxs_inj, hxs_open, hxs_ne_xe,
    hOX2_o, hX_OX2, hΦsl_out, hΦsl_Z, hΦsl_OX2, hCsl_cm, hCsl_core,
    hHit_sl, hDone_sl, hCsl_disj_sp⟩ :=
    sub1E_slide_plane_to_patch T6 dec i₁ i₂ C_mid hK_cl hK_disj_reg hX_fin hX_sub_K
      hObdy_o hObdy_bdy hObdy_disj u_hit z_mid hu_inj hz_inj hz_Upl hHit_mid hDone_mid DS
  -- Step 4: Eliminate all `N` hits on `F_patch` and restore exact collar germ.
  have hCsl_dp_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧
      C_slid.disc.disc.core p.1 = C_slid.disc.disc.core p.2}.Finite := by
    convert hC_dp_fin using 1
    ext p; refine and_congr_right fun _ => ?_
    rw [hCsl_core p.1, hCsl_core p.2, hCmid_core p.1, hCmid_core p.2]
    exact ⟨fun h => Φ_mid.injective (Φ_sl.injective h), fun h => by rw [h]⟩
  obtain ⟨C', O_X3, hDisj_S3, hC'_dp_fin, hC'_obs, hC'_rng, hC'_K, hOX3_o, hX_OX3, hC'_OX3, hC'_germ3⟩ :=
    sub1E_elim_N_hits_on_patch T6 dec i₁ i₂ C_slid hCsl_dp_fin hK_cl hX_sub_K DS V_seam' hVs'
      u_hit x_start hu_inj hxs_inj hxs_open hxs_ne_xe (fun q => (hDone_mid q).1) hHit_sl hDone_sl hCsl_disj_sp
  -- Combine `Φ_slide := Φ_mid.trans Φ_sl` and `O_X := O_X1 ∩ O_X2 ∩ O_X3`!
  let Φ_all : SmoothDiffeo4D M := Φ_mid.trans Φ_sl
  let O_X : Set M := O_X1 ∩ O_X2 ∩ O_X3
  have hΦall_out : ∀ x ∉ T6.Φ '' T6.W, Φ_all x = x := fun x hx => by
    change Φ_sl (Φ_mid x) = x; rw [hΦm_out x hx, hΦsl_out x hx]
  have hΦall_K : ∀ x ∈ K_other, Φ_all x = x := fun x hx => by
    change Φ_sl (Φ_mid x) = x
    rw [hΦm_Z x (Or.inl (Or.inl hx)), hΦsl_Z x (Or.inl (Or.inl (Or.inl hx)))]
  have hΦall_OX : ∀ x ∈ O_X, Φ_all x = x := fun x hx => by
    change Φ_sl (Φ_mid x) = x; rw [hΦm_OX1 x hx.1.1, hΦsl_OX2 x hx.1.2]
  have hCsl_all_cm : ∀ u : Euc2, discCoreMap4D C_slid.disc.disc u = Φ_all (discCoreMap4D C.disc.disc u) := fun u => by
    change discCoreMap4D C_slid.disc.disc u = Φ_sl (Φ_mid _); rw [hCsl_cm u, hCmid_cm u]
  have hCsl_all_core : ∀ u : ClosedD2, C_slid.disc.disc.core u = Φ_all (C.disc.disc.core u) := fun u => by
    change C_slid.disc.disc.core u = Φ_sl (Φ_mid _); rw [hCsl_core u, hCmid_core u]
  have hK_pt : ∀ u : ClosedD2, (C.disc.disc.core u ∈ K_other ∨ C'.disc.disc.core u ∈ K_other) →
      C'.disc.disc.core u = C.disc.disc.core u := by
    intro u hu
    rcases hu with h1 | h2
    · have hsl : C_slid.disc.disc.core u = C.disc.disc.core u :=
        (hCsl_all_core u).trans (hΦall_K _ h1)
      exact (hC'_K u (Or.inl (hsl.symm ▸ h1))).trans hsl
    · have h1 := hC'_K u (Or.inr h2)
      have hslK : C_slid.disc.disc.core u ∈ K_other := h1 ▸ h2
      have hEq : C.disc.disc.core u = C_slid.disc.disc.core u :=
        Φ_all.injective ((hCsl_all_core u).symm.trans (hΦall_K _ hslK).symm)
      exact h1.trans hEq.symm
  have hK_inter : range C'.disc.disc.core ∩ K_other = range C.disc.disc.core ∩ K_other := by
    ext y; constructor
    · rintro ⟨⟨u, rfl⟩, hyK⟩; exact ⟨⟨u, (hK_pt u (Or.inr hyK)).symm⟩, hyK⟩
    · rintro ⟨⟨u, rfl⟩, hyK⟩; exact ⟨⟨u, hK_pt u (Or.inl hyK)⟩, hyK⟩
  have hOX_pt : ∀ u : ClosedD2, (C.disc.disc.core u ∈ O_X ∨ C'.disc.disc.core u ∈ O_X) →
      C'.disc.disc.core u = C.disc.disc.core u := by
    intro u hu
    rcases hu with h1 | h2
    · have hsl : C_slid.disc.disc.core u = C.disc.disc.core u :=
        (hCsl_all_core u).trans (hΦall_OX _ h1)
      exact (hC'_OX3 u (Or.inl (hsl.symm ▸ h1.2))).trans hsl
    · have h1 := hC'_OX3 u (Or.inr h2.2)
      have hslOX : C_slid.disc.disc.core u ∈ O_X := h1 ▸ h2
      have hEq : C.disc.disc.core u = C_slid.disc.disc.core u :=
        Φ_all.injective ((hCsl_all_core u).symm.trans (hΦall_OX _ hslOX).symm)
      exact h1.trans hEq.symm
  refine ⟨C', O_X, hDisj_S3, hC'_dp_fin, hC'_obs, ?_, hK_inter, hK_pt,
    (hOX1_o.inter hOX2_o).inter hOX3_o, subset_inter (subset_inter hX_OX1 hX_OX2) hX_OX3, hOX_pt, ?_⟩
  · intro y hy
    have hnS3 : y ∉ T6.Φ '' S3.image := fun hS => Set.disjoint_left.mp hDisj_S3 hy hS
    rcases hC'_rng hy with h1 | h2
    · rcases h1 with ⟨u, rfl⟩
      rw [hCsl_all_core u] at hy hnS3 ⊢
      by_cases hW : C.disc.disc.core u ∈ T6.Φ '' T6.W
      · by_cases hK : Φ_all (C.disc.disc.core u) ∈ K_other
        · left; exact ⟨u, (Φ_all.injective (hΦall_K _ hK)).symm⟩
        · right
          have hW' : Φ_all (C.disc.disc.core u) ∈ T6.Φ '' T6.W := by
            by_contra hno
            have hEq : Φ_all (C.disc.disc.core u) = C.disc.disc.core u :=
              Φ_all.injective (hΦall_out _ hno)
            exact hno (hEq.symm ▸ hW)
          exact ⟨hW', fun h => h.elim hK hnS3⟩
      · left; rw [hΦall_out _ hW]; exact ⟨u, rfl⟩
    · exact Or.inr h2
  · intro u hu
    have hsl : C_slid.disc.disc.core u = C.disc.disc.core u := (hCsl_all_core u).trans (hΦall_OX _ hu)
    have h1 : discCoreMap4D C'.disc.disc =ᶠ[𝓝 u.1] discCoreMap4D C_slid.disc.disc :=
      hC'_germ3 u (hsl.symm ▸ hu.2)
    have h2 : discCoreMap4D C_slid.disc.disc =ᶠ[𝓝 u.1] discCoreMap4D C.disc.disc :=
      (Filter.EventuallyEq.of_eq (funext hCsl_all_cm)).trans
        (p1bStep2_diffeo_ev_eq_at C.disc Φ_all ((hOX1_o.inter hOX2_o).inter hOX3_o) hΦall_OX hu)
    exact h1.trans h2

end Stage3ClearMain

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_sub1E_stage3_clear_hits_balanced
