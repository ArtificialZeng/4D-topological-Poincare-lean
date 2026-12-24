import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FillTwist_03B1_SingleTubeSignSum4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FillTwist_03B2a_PrecleanDual4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_FillTwist_02C1_CollarAndFinalize4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3A — Fill & Twist 03B2b:
# Paired Sign-Preserving Stage-2 Immersed Dual Clearing
(`OAI_SwarmP1BDirect_Step3_FillTwist_03B2b_PairedStage2DualClear4D`)

Proves sign-preserving elimination of opposite-sign transverse crossing pairs on `(dec.r₂ i₁).surface`
using just **ONE** single balanced immersed Stage-2 dual 2-sphere
`S : P1BStep3Stage2DualSphere T6 dec i₁` (even when `C` intersects BOTH `S.M0` and `S.Δ0`!):

1. **`p1bStep3_stage2Dual_tube_one_opposite_pair`**: pre-cleans `C` (`03B2a`), spawns a parallel
   normal-shifted pair `(M₁, Δ₁), (M₂, Δ₂)` (`UniDrv_02A2`) with `C · M₁ = C · M₂`,
   `C · Δ₁ = C · Δ₂`, `Δ₁ · Δ₂ = 0`, and identical `F_patch`-sign, tubes `y₁` into `(M₁, Δ₁)`
   (`+ε`), updates `(M₂, Δ₂)` via `p1bStep3_singleTube_partner_update` (`03B1`), tubes `y₂` into
   `(M₂, Δ₂)` (`-ε`), and restores the exact `𝓝ˢ attachingCircle` collar germ (`02C1`), achieving
   exact `discSelfInterSignSum D_out = discSelfInterSignSum C`!
2. **`p1bStep3_stage2Dual_clear_r2_pairs_preserving_signSum`**: slides every hit of a disjoint
   opposite-sign pair list `ps : List (ClosedD2 × ClosedD2)` (the exact output of
   `p1bStep2_pushDown_tower_to_root`) onto the shrunk flat patch `F_sub`, translates opposite
   `p1bStep2_surfaceOrientedSign4D` to opposite `manifoldTransverseSign4D` via
   `p1bStep3_uniDrv_stage2Dual_F_patch_sign` (`UniDrv_02A1`), and iterates
   `p1bStep3_stage2Dual_tube_one_opposite_pair` to clear 100% of `r₂`-hits while preserving
   `P1BStep2GenericCap`, exact `discSelfInterSignSum`, exact `b`, exact `𝓝ˢ attachingCircle`
   collar germ, `U_room`, and `K_keep`-avoidance!

Zero `sorry`, zero `admit`, zero custom axioms.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

section PairedDualHelpers

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

private lemma ft03b2b_rem34_sub_chart (C : HandleSites) :
    C.remainingPlane (closedDisk (3 / 4)) ⊆ C.planeChartSource := by
  intro z hz
  rw [HandleSites.planeChartSource, C.remainingPlane_iff]
  intro p hp hmem
  exact C.remainingPlane_iff.mp hz p hp (closedDisk_mem.mpr ((closedDisk_mem.mp hmem).trans (by norm_num)))

private lemma ft03b2b_plane_mem_regInt (S : FramedSurface) {z : ℂ}
    (hz_b : z ∈ ball (0 : ℂ) 1) (hz_r : z ∈ S.sites.remainingPlane (closedDisk (3 / 4))) :
    S.sites.planeInclusion z ∈ S.sites.regularInterior :=
  (S.sites.planeInclusion_regularInterior (ft03b2b_rem34_sub_chart S.sites hz_r)).mpr
    (mem_ball_zero_iff.mp hz_b)

/-- Scaling the left disc radially by `r_sub > 0` preserves `manifoldTransverseSign4D`. -/
private lemma ft03b2b_sign_scale_left (orient : SmoothOrientation4D M)
    {K : Set M} {b₁ b₂ : FramedDiskBoundary M K}
    (F₁ : CInfFramedDisc b₁) (F₂ : CInfFramedDisc b₂)
    {r_sub : ℝ} (hr_pos : 0 < r_sub)
    (hScale : ∀ u : Euc2, discCoreMap4D F₁ u = discCoreMap4D F₂ (r_sub • u))
    (β : Euc2 → M) (x y : Euc2) :
    manifoldTransverseSign4D orient (discCoreMap4D F₁) β x y =
      manifoldTransverseSign4D orient (discCoreMap4D F₂) β (r_sub • x) y := by
  have heq : discCoreMap4D F₁ = discCoreMap4D F₂ ∘ (fun u : Euc2 => r_sub • u) := funext hScale
  have hfd : HasFDerivAt (fun u : Euc2 => r_sub • u) (r_sub • ContinuousLinearMap.id ℝ Euc2) x :=
    (r_sub • ContinuousLinearMap.id ℝ Euc2).hasFDerivAt
  have hdet_pos : 0 < LinearMap.det (fderiv ℝ (fun u : Euc2 => r_sub • u) x).toLinearMap := by
    rw [hfd.fderiv]; exact p1bStep3_det_smul_euc2_pos hr_pos
  rw [heq, manifoldTransverseSign4D_comp_diffeo_left orient
    (p1bStep3_discCoreMap4D_diffAt F₂ (mem_chart_source Euc4 _)) hfd.differentiableAt hdet_pos.ne',
    ite_eq_left_iff.mpr fun h => False.elim (h hdet_pos), one_mul]

/-- Scaling the right disc radially by `r_sub > 0` preserves `manifoldTransverseSign4D`. -/
private lemma ft03b2b_sign_scale_right (orient : SmoothOrientation4D M)
    {K : Set M} {b₁ b₂ : FramedDiskBoundary M K}
    (F₁ : CInfFramedDisc b₁) (F₂ : CInfFramedDisc b₂)
    {r_sub : ℝ} (hr_pos : 0 < r_sub)
    (hScale : ∀ u : Euc2, discCoreMap4D F₁ u = discCoreMap4D F₂ (r_sub • u))
    (α : Euc2 → M) (y x : Euc2) (hEq : α y = discCoreMap4D F₁ x) :
    manifoldTransverseSign4D orient α (discCoreMap4D F₁) y x =
      manifoldTransverseSign4D orient α (discCoreMap4D F₂) y (r_sub • x) := by
  have heq : discCoreMap4D F₁ = discCoreMap4D F₂ ∘ (fun u : Euc2 => r_sub • u) := funext hScale
  have hfd : HasFDerivAt (fun u : Euc2 => r_sub • u) (r_sub • ContinuousLinearMap.id ℝ Euc2) x :=
    (r_sub • ContinuousLinearMap.id ℝ Euc2).hasFDerivAt
  have hdet_pos : 0 < LinearMap.det (fderiv ℝ (fun u : Euc2 => r_sub • u) x).toLinearMap := by
    rw [hfd.fderiv]; exact p1bStep3_det_smul_euc2_pos hr_pos
  have hsrc : discCoreMap4D F₂ (r_sub • x) ∈ (chartAt Euc4 (α y)).source := by
    rw [hEq, hScale]; exact mem_chart_source Euc4 _
  rw [heq, manifoldTransverseSign4D_comp_diffeo_right orient
    (p1bStep3_discCoreMap4D_diffAt F₂ hsrc) hfd.differentiableAt hdet_pos.ne',
    ite_eq_left_iff.mpr fun h => False.elim (h hdet_pos), one_mul]

/-- `uniDrvDiscDiscSum4D` vanishes for core-disjoint discs. -/
private lemma ft03b2b_discDiscSum_eq_zero_of_disjoint (orient : SmoothOrientation4D M)
    {K₁ K₂ : Set M} {b₁ : FramedDiskBoundary M K₁} {b₂ : FramedDiskBoundary M K₂}
    (D₁ : CInfFramedDisc b₁) (D₂ : CInfFramedDisc b₂)
    (hdisj : Disjoint (range D₁.core) (range D₂.core)) :
    uniDrvDiscDiscSum4D orient D₁ D₂ = 0 := by
  classical
  unfold uniDrvDiscDiscSum4D
  have hempty : {p : ClosedD2 × ClosedD2 | D₁.core p.1 = D₂.core p.2} = ∅ := by
    ext ⟨u, v⟩; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    intro h; exact disjoint_left.mp hdisj (mem_range_self u) ⟨v, h.symm⟩
  split_ifs with hf
  · refine Finset.sum_eq_zero fun p hp => ?_
    have := hf.mem_toFinset.mp hp; rw [hempty] at this; exact this.elim
  · rfl

/-- `P1BStep2GenericCap` transfers across `p1bStep3_restore_collar_germ`. -/
private lemma ft03b2b_genericCap_of_core_eq (orient : SmoothOrientation4D M)
    {K : Set M} {b : FramedDiskBoundary M K}
    {D₁ D₂ : SmoothCap4D b} (hGen : P1BStep2GenericCap orient D₁)
    (hCore : ∀ u : ClosedD2, D₂.disc.core u = D₁.disc.core u)
    (hOpen : ∀ u : Euc2, u ∈ OpenD2 → discCoreMap4D D₂.disc u = discCoreMap4D D₁.disc u) :
    P1BStep2GenericCap orient D₂ := by
  have hcm (u : Euc2) (hu : u ∈ ClosedD2) : discCoreMap4D D₂.disc u = discCoreMap4D D₁.disc u := by
    rw [discCoreMap4D_eq_core D₂.disc ⟨u, hu⟩, hCore ⟨u, hu⟩, ← discCoreMap4D_eq_core D₁.disc ⟨u, hu⟩]
  have hev (u : Euc2) (hu : ‖u‖ < 1) : discCoreMap4D D₂.disc =ᶠ[𝓝 u] discCoreMap4D D₁.disc :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hu)) hOpen
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u hu v hv hne hEq
    exact hGen.dp_open u hu v hv hne ((hcm u hu).symm.trans (hEq.trans (hcm v hv)))
  · intro u hu v hv hne hEq
    have hEq₁ : discCoreMap4D D₁.disc u = discCoreMap4D D₁.disc v :=
      (hcm u hu).symm.trans (hEq.trans (hcm v hv))
    have ho := hGen.dp_open u hu v hv hne hEq₁
    have hs₁ := (manifoldTransverseSign4D_ne_zero_iff_transverse orient hEq₁).mpr
      (hGen.transverse u hu v hv hne hEq₁)
    refine (manifoldTransverseSign4D_ne_zero_iff_transverse orient hEq).mp ?_
    rw [p1bStep3_sign_congr_nhds_left orient (hev u ho.1),
        p1bStep3_sign_congr_nhds_right orient (hev v ho.2)]
    exact hs₁
  · intro u hu v hv w hw h12 h13
    exact hGen.no_triple u hu v hv w hw
      ((hcm u hu).symm.trans (h12.trans (hcm v hv)))
      ((hcm u hu).symm.trans (h13.trans (hcm w hw)))
  · refine hGen.dp_fin.subset fun p ⟨hne, hEq⟩ =>
      ⟨hne, (hCore p.1).symm.trans (hEq.trans (hCore p.2))⟩

/-- Local germ congruence for `p1bStep2_surfaceOrientedSign4D`. -/
private lemma ft03b2b_surfSign_congr_nhds (orient : SmoothOrientation4D M)
    (surf : FramedSurface) (Φ : complexTwoSpace → M) {α₁ α₂ : Euc2 → M}
    {u : Euc2} {xi : surf.sites.ambientSurface} (hev : α₁ =ᶠ[𝓝 u] α₂) :
    p1bStep2_surfaceOrientedSign4D orient surf Φ α₁ u xi =
      p1bStep2_surfaceOrientedSign4D orient surf Φ α₂ u xi := by
  unfold p1bStep2_surfaceOrientedSign4D
  split_ifs
  · exact p1bStep3_sign_congr_nhds_left orient hev
  · exact congrArg Neg.neg (p1bStep3_sign_congr_nhds_left orient hev)
  · rfl

/-- `P1BStep2GoodSurfaceHits` transfers across `p1bStep3_restore_collar_germ`. -/
private lemma ft03b2b_goodHits_of_core_eq (orient : SmoothOrientation4D M)
    {K : Set M} {b : FramedDiskBoundary M K}
    {D₁ D₂ : SmoothCap4D b} {surf : FramedSurface} {Φ : complexTwoSpace → M}
    (hGood : P1BStep2GoodSurfaceHits orient D₁ surf Φ)
    (hCore : ∀ u : ClosedD2, D₂.disc.core u = D₁.disc.core u)
    (hOpen : ∀ u : Euc2, u ∈ OpenD2 → discCoreMap4D D₂.disc u = discCoreMap4D D₁.disc u) :
    P1BStep2GoodSurfaceHits orient D₂ surf Φ := by
  have heq_set : {u : ClosedD2 | D₂.disc.core u ∈ Φ '' surf.image} =
      {u : ClosedD2 | D₁.disc.core u ∈ Φ '' surf.image} := by
    ext u; simp only [mem_ofPred_eq, hCore]
  refine ⟨heq_set ▸ hGood.1, fun u hu => ?_⟩
  obtain ⟨hu_open, hu_uniq, xi, hxi_reg, hxi_eq, hxi_sign⟩ := hGood.2 u (by rwa [← hCore u])
  refine ⟨hu_open, fun v hv => hu_uniq v ((hCore v).symm.trans (hv.trans (hCore u))),
    xi, hxi_reg, hxi_eq.trans (hCore u).symm, ?_⟩
  have hev : discCoreMap4D D₂.disc =ᶠ[𝓝 u.1] discCoreMap4D D₁.disc :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hu_open) hOpen
  rwa [ft03b2b_surfSign_congr_nhds orient surf Φ hev]

/-- Positive strict lower bound below all positive values in a finite `Finset ℝ`. -/
private lemma ft03b2b_exists_pos_lt_finset (S : Finset ℝ) (hpos : ∀ r ∈ S, 0 < r) :
    ∃ ρ > 0, ∀ r ∈ S, ρ < r := by
  by_cases hne : S.Nonempty
  · have hm : 0 < S.min' hne := (Finset.lt_min'_iff S hne).mpr hpos
    exact ⟨S.min' hne / 2, half_pos hm, fun r hr => by linarith [Finset.min'_le S r hr]⟩
  · exact ⟨1, zero_lt_one, fun r hr => (hne ⟨r, hr⟩).elim⟩

end PairedDualHelpers

/-! ## Section 1 — Eliminating a Single Opposite-Sign Pair on `F_sub` -/

section SinglePairClear

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

set_option maxHeartbeats 6000000 in
/-- **Eliminate One Opposite-Sign Pair on `F_sub` with Exact `Δ discSelfInterSignSum = 0`
(`p1bStep3_stage2Dual_tube_one_opposite_pair`)**:
Uses a SINGLE balanced immersed dual sphere `S : P1BStep3Stage2DualSphere T6 dec i₁` via
`03B2a` (pre-clean) + `UniDrv_02A2` (parallel normal-shifted pair) + `03B1` (single-hit tubing +
partner update) + `02C1` (collar germ restoration). -/
theorem p1bStep3_stage2Dual_tube_one_opposite_pair
    {l : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U l)
    (dec : SixLevelTowerDecomp T6.tower) (i₁ : dec.r₁.Outlet)
    (S : P1BStep3Stage2DualSphere T6 dec i₁)
    {r_sub ρ_n : ℝ} (hrsub_pos : 0 < r_sub) (hrsub_lt1 : r_sub < 1)
    {b_Fsub : FramedDiskBoundary M OG.obstacleWExt}
    (F_sub : CInfFramedDisc b_Fsub) (x_end_sub : Euc2)
    (hFsub_ext : ∀ z : Euc4, F_sub.extMap z = S.F_patch.extMap
      (euc2ProdToEuc4 (r_sub • (euc4ToEuc2Prod z).1, ρ_n • (euc4ToEuc2Prod z).2)))
    (hF_inj : Function.Injective F_sub.framing)
    (hF_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (F_sub.extMap (handleToEuc4 p)) ∘ F_sub.extMap) (handleToEuc4 p)))
    (hF_rng : range F_sub.framing ⊆ range S.F_patch.framing)
    (hF_core_sub_S : range F_sub.core ⊆ T6.Φ '' (dec.r₂ i₁).surface.image)
    (hF_off_disj : Disjoint (range F_sub.framing \ range F_sub.core) (T6.Φ '' (dec.r₂ i₁).surface.image))
    (hBall_sub_Fsub : S.F_patch.core '' {u : ClosedD2 | (u : Euc2) ∈ ball S.x_end S.r_hit} ⊆ range F_sub.core)
    (hxend_eq : x_end_sub = r_sub⁻¹ • S.x_end)
    {b : FramedDiskBoundary M OG.obstacleWExt} (C : SmoothCap4D b)
    (hGen : P1BStep2GenericCap P.orient C)
    (hGood : P1BStep2GoodSurfaceHits P.orient C (dec.r₂ i₁).surface T6.Φ)
    {U_room K_keep : Set M}
    (hUroom_o : IsOpen U_room) (hUroom_obs : Disjoint U_room OG.obstacleWExt)
    (hC_open_U : C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_room)
    (hS_U : S.closedCarrier ⊆ U_room)
    (hKkeep_cpt : IsCompact K_keep)
    (hC_disj_Kkeep : Disjoint (range C.disc.core) K_keep)
    (hCbdy_disj_S : Disjoint (range b.map) S.closedCarrier)
    (hS_disj_Kkeep : Disjoint (range S.Δ0.disc.framing ∪ range S.M0.disc.framing ∪ closure S.V_seam)
      (K_keep ∪ range b.map))
    (hFsub_disj_Kb : Disjoint (range F_sub.framing) (K_keep ∪ range b.map))
    {y₁ y₂ x₁ x₂ : ClosedD2} (hy_ne : y₁ ≠ y₂) (hx_ne : x₁ ≠ x₂)
    (hy₁_o : y₁.1 ∈ OpenD2) (hy₂_o : y₂.1 ∈ OpenD2)
    (hx₁_o : x₁.1 ∈ OpenD2) (hx₂_o : x₂.1 ∈ OpenD2)
    (hEq₁ : C.disc.core y₁ = F_sub.core x₁) (hEq₂ : C.disc.core y₂ = F_sub.core x₂)
    (hsgn₁_ne : manifoldTransverseSign4D P.orient (discCoreMap4D F_sub) (discCoreMap4D C.disc) x₁.1 y₁.1 ≠ 0)
    (hsgn_opp : manifoldTransverseSign4D P.orient (discCoreMap4D F_sub) (discCoreMap4D C.disc) x₂.1 y₂.1 =
      - manifoldTransverseSign4D P.orient (discCoreMap4D F_sub) (discCoreMap4D C.disc) x₁.1 y₁.1)
    (hC_no_xend : ∀ u : ClosedD2, C.disc.core u ≠ discCoreMap4D F_sub x_end_sub) :
    ∃ D_out : SmoothCap4D b,
      D_out.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_room ∧
      ((D_out.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
        (C.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
      P1BStep2GenericCap P.orient D_out ∧
      discSelfInterSignSum P.orient D_out.disc = discSelfInterSignSum P.orient C.disc ∧
      Disjoint (range D_out.disc.core) K_keep ∧
      P1BStep2GoodSurfaceHits P.orient D_out (dec.r₂ i₁).surface T6.Φ ∧
      {u : ClosedD2 | D_out.disc.core u ∈ T6.Φ '' (dec.r₂ i₁).surface.image} =
        {u : ClosedD2 | C.disc.core u ∈ T6.Φ '' (dec.r₂ i₁).surface.image} \ {y₁, y₂} ∧
      (∀ u : ClosedD2, C.disc.core u ∈ T6.Φ '' (dec.r₂ i₁).surface.image → u ≠ y₁ → u ≠ y₂ →
        D_out.disc.core u = C.disc.core u ∧
        discCoreMap4D D_out.disc =ᶠ[𝓝 u.1] discCoreMap4D C.disc) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have : CompactSpace StandardHandle := inferInstance
  have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    ((isClosed_sphere (x := (0 : Euc2)) (ε := 1)).preimage
      (continuous_subtype_val.comp continuous_fst)).isCompact
  let surf := (dec.r₂ i₁).surface
  have hSurf_sub_base : T6.Φ '' surf.image ⊆ T6.baseCarrier := by
    rintro _ ⟨x, hx, rfl⟩; refine Or.inl ⟨x, Or.inl ?_, rfl⟩
    exact (congrArg Tower.support dec.eq₁).symm.subset
      (Tower.child_subset dec.h₁ i₁ ((p1bStep3_h1_support_eq_r2_union_h2 dec i₁).symm.subset (Or.inl hx)))
  have hF_core_sub_base : range F_sub.core ⊆ T6.baseCarrier := hF_core_sub_S.trans hSurf_sub_base
  have hF_core_inj : Injective F_sub.core := fun a b hEq => (Prod.mk.inj (hF_inj hEq)).1
  have hFp_core_inj : Injective S.F_patch.core := fun a b hEq => (Prod.mk.inj (S.F_inj hEq)).1
  have hScale : ∀ u : Euc2, discCoreMap4D F_sub u = discCoreMap4D S.F_patch (r_sub • u) := fun u => by
    change F_sub.extMap (euc2ProdToEuc4 (u, 0)) = S.F_patch.extMap (euc2ProdToEuc4 (r_sub • u, 0))
    rw [hFsub_ext]; simp [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hFsub_sub_U : range F_sub.framing ⊆ U_room := hF_rng.trans (subset_union_right.trans hS_U)
  have hC_no_M0 : S.M0.disc.core ⟨0, mem_closedBall_self zero_le_one⟩ ∉ range C.disc.core := by
    rintro ⟨u, hu⟩
    apply hC_no_xend u
    rw [hu, ← discCoreMap4D_eq_core S.M0.disc _, S.M_hit_eq, hScale, hxend_eq,
      smul_inv_smul₀ hrsub_pos.ne']
  -- Step 1: Pre-clean `C` inside `U_room \ (obs ∪ T6.baseCarrier ∪ K_keep ∪ range b.map)`!
  obtain ⟨K_pc, Φ_pc, C_pc, δ₀, r_col, hKpc_cpt, hKpc_sub, hΦpc_fix, hFr_pc, _, hCo_pc, hCo_pc_pt,
      hGen_pc, hsi_pc, hgm_pc, hCpc_Kkeep, hδ₀_pos, hrcol_lo, hrcol_hi,
      hCpc_col, hCpc_M_tr, hCpc_Δ_tr, hnt_CCM, hnt_CCΔ, hnt_CΔΔ⟩ :=
    p1bStep3_stage2Dual_preclean_cap_for_normalShift S C hGen hUroom_o hUroom_obs hS_U
      hKkeep_cpt hC_disj_Kkeep hS_disj_Kkeep hC_no_M0
  have hCpc_open_U : C_pc.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_room := by
    rintro _ ⟨p, hp, rfl⟩
    have hpt : C_pc.disc.framing p ∈ Φ_pc '' range C.disc.framing := hFr_pc ▸ mem_range_self p
    by_cases hK : C_pc.disc.framing p ∈ K_pc
    · exact (hKpc_sub hK).1
    · rcases hpt with ⟨y, ⟨q, rfl⟩, hq⟩
      have hq_eq : C_pc.disc.framing p = C.disc.framing q :=
        (Φ_pc.injective (hq.trans (hΦpc_fix _ hK).symm)).symm
      -- Directly: `C_pc.disc.framing p = Φ_pc (C.disc.framing p)`:
      by_cases hqo : (q.1 : Euc2) ∈ OpenD2
      · rw [hq_eq]; exact hC_open_U ⟨q, hqo, rfl⟩
      · exfalso
        have hq1 : ‖(q.1 : Euc2)‖ = 1 :=
          le_antisymm (mem_closedBall_zero_iff.mp q.1.2) (not_lt.mp fun h => hqo (mem_ball_zero_iff.mpr h))
        exact disjoint_left.mp C_pc.open_disj_bdy ⟨p, hp, rfl⟩
          (hq_eq.symm ▸ ⟨⟨q, mem_sphere_zero_iff_norm.mpr hq1⟩, (C.disc.agrees_boundary _).symm⟩)
  have hCpc_pt (u : ClosedD2) : C_pc.disc.core u = Φ_pc (C.disc.core u) := by
    rw [← discCoreMap4D_eq_core C_pc.disc u, hCo_pc_pt u.1, discCoreMap4D_eq_core C.disc u]
  have hΦpc_base : ∀ x ∈ T6.baseCarrier, Φ_pc x = x := fun x hx =>
    hΦpc_fix x fun hK => (hKpc_sub hK).2 (Or.inl (Or.inl (Or.inr hx)))
  have hCpc_ev_base : ∀ u : ClosedD2, C.disc.core u ∈ T6.baseCarrier →
      C_pc.disc.core u = C.disc.core u ∧ discCoreMap4D C_pc.disc =ᶠ[𝓝 u.1] discCoreMap4D C.disc := fun u hu => by
    refine ⟨(hCpc_pt u).trans (hΦpc_base _ hu), ?_⟩
    have hnotK : discCoreMap4D C.disc u.1 ∉ K_pc := by
      rw [discCoreMap4D_eq_core]; exact fun hK => (hKpc_sub hK).2 (Or.inl (Or.inl (Or.inr hu)))
    have hcont : Continuous (discCoreMap4D C.disc) :=
      C.disc.contMDiff_extMap.continuous.comp (continuous_euc2ProdToEuc4.comp (continuous_id.prodMk continuous_const))
    filter_upwards [(hKpc_cpt.isClosed.isOpen_compl.preimage hcont).mem_nhds hnotK] with z hz
    rw [hCo_pc_pt z, hΦpc_fix _ hz]
  have hSet_pc : {u : ClosedD2 | C_pc.disc.core u ∈ T6.Φ '' surf.image} =
      {u : ClosedD2 | C.disc.core u ∈ T6.Φ '' surf.image} := by
    ext u; simp only [mem_ofPred_eq]; constructor
    · intro hm
      have hfix : Φ_pc (C_pc.disc.core u) = C_pc.disc.core u := hΦpc_base _ (hSurf_sub_base hm)
      have heq : C.disc.core u = C_pc.disc.core u := Φ_pc.injective ((hCpc_pt u).symm.trans hfix.symm)
      rwa [heq]
    · intro hm; rwa [(hCpc_ev_base u (hSurf_sub_base hm)).1]
  have hGood_pc : P1BStep2GoodSurfaceHits P.orient C_pc surf T6.Φ := by
    refine ⟨hSet_pc ▸ hGood.1, fun u hu => ?_⟩
    have huC : C.disc.core u ∈ T6.Φ '' surf.image :=
      show u ∈ {v : ClosedD2 | C.disc.core v ∈ T6.Φ '' surf.image} by rw [← hSet_pc]; exact hu
    obtain ⟨huo, hu_uniq, xi, hxi_reg, hxi_eq, hxi_sign⟩ := hGood.2 u huC
    have hev := hCpc_ev_base u (hSurf_sub_base huC)
    refine ⟨huo, fun v hv => hu_uniq v (Φ_pc.injective ((hCpc_pt v).symm.trans (hv.trans (hCpc_pt u)))),
      xi, hxi_reg, hxi_eq.trans hev.1.symm, ?_⟩
    rwa [ft03b2b_surfSign_congr_nhds P.orient surf T6.Φ hev.2]
  have hCpc_no_M0 : S.M0.disc.core ⟨0, mem_closedBall_self zero_le_one⟩ ∉ range C_pc.disc.core := by
    rintro ⟨u, hu⟩
    have hm_base : S.M0.disc.core ⟨0, mem_closedBall_self zero_le_one⟩ ∈ T6.baseCarrier := by
      let xec : ClosedD2 := ⟨S.x_end, Metric.ball_subset_closedBall S.x_end_open.1⟩
      have hxb : (xec : Euc2) ∈ Metric.ball S.x_end S.r_hit :=
        Metric.mem_ball.mpr (by show dist S.x_end S.x_end < S.r_hit; rw [dist_self]; exact S.hr_hit)
      have hmem : S.F_patch.core xec ∈ range F_sub.core := hBall_sub_Fsub ⟨xec, hxb, rfl⟩
      rw [← discCoreMap4D_eq_core S.M0.disc ⟨0, mem_closedBall_self zero_le_one⟩, S.M_hit_eq,
        discCoreMap4D_eq_core S.F_patch xec]
      exact hF_core_sub_base hmem
    exact hC_no_M0 ⟨u, Φ_pc.injective ((hCpc_pt u).symm.trans (hu.trans (hΦpc_base _ hm_base).symm))⟩
  -- Step 2: Choose `r_guard ∈ (0, S.r_hit]` so `S.F_patch.core '' closedBall S.x_end r_guard` avoids `range C_pc.disc.core`!
  have hCpc_cpt : IsCompact (range C_pc.disc.core) := isCompact_range C_pc.disc.core.continuous
  have hxend_nCpc : discCoreMap4D S.F_patch S.x_end ∉ range C_pc.disc.core := by
    rw [← S.M_hit_eq, discCoreMap4D_eq_core S.M0.disc ⟨0, mem_closedBall_self zero_le_one⟩]; exact hCpc_no_M0
  have hFp_cont : Continuous (discCoreMap4D S.F_patch) :=
    S.F_patch.contMDiff_extMap.continuous.comp (continuous_euc2ProdToEuc4.comp (continuous_id.prodMk continuous_const))
  obtain ⟨r_g0, hrg0_pos, hrg0_sub⟩ := Metric.isOpen_iff.mp
    (hCpc_cpt.isClosed.isOpen_compl.preimage hFp_cont) S.x_end hxend_nCpc
  let r_guard : ℝ := min S.r_hit (r_g0 / 2)
  have hrg_pos : 0 < r_guard := lt_min S.hr_hit (half_pos hrg0_pos)
  have hrg_le : r_guard ≤ S.r_hit := min_le_left _ _
  have hBall_nCpc : ∀ x : ClosedD2, x.1 ∈ ball S.x_end r_guard → S.F_patch.core x ∉ range C_pc.disc.core := fun x hx => by
    rw [← discCoreMap4D_eq_core S.F_patch x]
    exact hrg0_sub (Metric.ball_subset_ball (by linarith [min_le_right S.r_hit (r_g0 / 2)]) hx)
  -- Step 3: Spawn parallel normal-shifted pair `(M₁, Δ₁, x_end₁)` and `(M₂, Δ₂, x_end₂)`!
  obtain ⟨b₁, b₂, M₁, Δ₁, M₂, Δ₂, x_end₁, x_end₂,
      hxend_ne, hxe1_ball, hxe2_ball, _hxe1_o, _hxe2_o,
      hb1_sub, hb2_sub, hM1_sub, hM2_sub, hΔ1_sub, hΔ2_sub,
      hM1_inj, hM2_inj, hΔ1_M1, hΔ2_M2,
      hΔ1_tr, hΔ1_fin, hΔ1_nt, hΔ1_bal,
      hΔ2_tr, hΔ2_fin, hΔ2_nt, hΔ2_bal,
      hM1_eq, hM2_eq, hM1_sgn, hM2_sgn, hM1_uniq, hM2_uniq, hM1_base, hM2_base,
      hΔ1_base, hΔ2_base, hM1_col, hM2_col, hb1_disj_Cbase, hb2_disj_Cbase,
      hM1_disj_2, hM2_disj_1, hb1_disj_2, hb2_disj_1,
      hsum_M_eq, hsum_Δ_eq, hsum_Δ12_zero,
      hCM1_tr, hCM2_tr, hCΔ1_tr, hCΔ2_tr, hΔ12_tr,
      hCM1_fin, hCM2_fin, hCΔ1_fin, hCΔ2_fin, hΔ12_fin,
      hnt_CC_all, hnt_CΔ1Δ1, hnt_CΔ2Δ2, hnt_CΔ12, hnt_Δ112, hnt_Δ221⟩ :=
    p1bStep3_uniDrv_stage2Dual_normalShift_pair S C_pc hGen_pc hCbdy_disj_S
      hδ₀_pos hrcol_lo hrcol_hi hrg_pos hrg_le
      hCpc_col hCpc_M_tr hCpc_Δ_tr hnt_CCM hnt_CCΔ hnt_CΔΔ
  -- Helper: any `x ∈ ball S.x_end S.r_hit` rescales into `OpenD2` under `r_sub⁻¹ • ·`!
  have hRescale_open : ∀ x : ClosedD2, x.1 ∈ ball S.x_end S.r_hit → r_sub⁻¹ • x.1 ∈ OpenD2 := by
    intro x hx
    rw [OpenD2, mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hrsub_pos,
      inv_mul_lt_iff₀ hrsub_pos, mul_one]
    by_cases hx0 : x.1 = 0
    · rwa [hx0, norm_zero]
    · have hxpos : 0 < ‖x.1‖ := norm_pos_iff.mpr hx0
      obtain ⟨δ, hδ0, hδ_sub⟩ := Metric.isOpen_iff.mp isOpen_ball x.1 hx
      let t : ℝ := 1 + δ / (2 * ‖x.1‖)
      have ht1 : 1 < t := by dsimp [t]; linarith [div_pos hδ0 (mul_pos two_pos hxpos)]
      have htx_ball : t • x.1 ∈ ball S.x_end S.r_hit := hδ_sub (by
        rw [mem_ball, dist_eq_norm, show t • x.1 - x.1 = (δ / (2 * ‖x.1‖)) • x.1 by
          dsimp [t]; rw [add_smul, one_smul, add_sub_cancel_left],
          norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hδ0 (mul_pos two_pos hxpos))]
        have : δ / (2 * ‖x.1‖) * ‖x.1‖ = δ / 2 := by field_simp [hxpos.ne']
        linarith)
      have htx_cl : t • x.1 ∈ ClosedD2 := ball_subset_closedBall (S.x_end_open.2 (ball_subset_closedBall htx_ball))
      obtain ⟨u, hu⟩ := hBall_sub_Fsub ⟨⟨t • x.1, htx_cl⟩, htx_ball, rfl⟩
      have hru_cl : r_sub • u.1 ∈ ClosedD2 := mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrsub_pos]; nlinarith [mem_closedBall_zero_iff.mp u.2])
      have hu_eq : r_sub • u.1 = t • x.1 :=
        congrArg Subtype.val (@hFp_core_inj ⟨r_sub • u.1, hru_cl⟩ ⟨t • x.1, htx_cl⟩ (by
          rw [← discCoreMap4D_eq_core S.F_patch ⟨r_sub • u.1, hru_cl⟩, ← hScale u.1,
            discCoreMap4D_eq_core F_sub u]; exact hu))
      have hnorm_le : t * ‖x.1‖ ≤ r_sub := by
        have h1 : ‖t • x.1‖ = ‖r_sub • u.1‖ := congrArg norm hu_eq.symm
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by linarith),
          abs_of_pos hrsub_pos] at h1
        nlinarith [mem_closedBall_zero_iff.mp u.2]
      nlinarith
  let xe1s : Euc2 := r_sub⁻¹ • x_end₁.1
  let xe2s : Euc2 := r_sub⁻¹ • x_end₂.1
  have hxe1s_o : xe1s ∈ OpenD2 := hRescale_open x_end₁ (Metric.ball_subset_ball hrg_le hxe1_ball)
  have hxe2s_o : xe2s ∈ OpenD2 := hRescale_open x_end₂ (Metric.ball_subset_ball hrg_le hxe2_ball)
  have hxe12s_ne : xe1s ≠ xe2s := fun h => hxend_ne (Subtype.ext (smul_right_injective Euc2 (inv_ne_zero hrsub_pos.ne') h))
  have hM1_eq_s : discCoreMap4D M₁.disc 0 = discCoreMap4D F_sub xe1s := by
    rw [hScale, show r_sub • xe1s = x_end₁.1 from smul_inv_smul₀ hrsub_pos.ne' _]; exact hM1_eq
  have hM2_eq_s : discCoreMap4D M₂.disc 0 = discCoreMap4D F_sub xe2s := by
    rw [hScale, show r_sub • xe2s = x_end₂.1 from smul_inv_smul₀ hrsub_pos.ne' _]; exact hM2_eq
  have hM1_sgn_s : manifoldTransverseSign4D P.orient (discCoreMap4D F_sub) (discCoreMap4D M₁.disc) xe1s 0 =
      manifoldTransverseSign4D P.orient (discCoreMap4D S.F_patch) (discCoreMap4D S.M0.disc) S.x_end 0 := by
    rw [ft03b2b_sign_scale_left P.orient F_sub S.F_patch hrsub_pos hScale,
      show r_sub • xe1s = x_end₁.1 from smul_inv_smul₀ hrsub_pos.ne' _, hM1_sgn]
  have hM2_sgn_s : manifoldTransverseSign4D P.orient (discCoreMap4D F_sub) (discCoreMap4D M₂.disc) xe2s 0 =
      manifoldTransverseSign4D P.orient (discCoreMap4D S.F_patch) (discCoreMap4D S.M0.disc) S.x_end 0 := by
    rw [ft03b2b_sign_scale_left P.orient F_sub S.F_patch hrsub_pos hScale,
      show r_sub • xe2s = x_end₂.1 from smul_inv_smul₀ hrsub_pos.ne' _, hM2_sgn]
  have hM1_only_s : ∀ w u : ClosedD2, M₁.disc.core w = F_sub.core u → w.1 = 0 ∧ u.1 = xe1s := fun w u hEq => by
    have hru : r_sub • u.1 ∈ ClosedD2 := mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrsub_pos]; nlinarith [mem_closedBall_zero_iff.mp u.2])
    have hEq' : M₁.disc.core w = S.F_patch.core ⟨r_sub • u.1, hru⟩ := by
      rw [hEq, ← discCoreMap4D_eq_core F_sub u, hScale u.1, discCoreMap4D_eq_core S.F_patch ⟨r_sub • u.1, hru⟩]
    obtain ⟨hw0, hu⟩ := hM1_uniq w ⟨r_sub • u.1, hru⟩ hEq'
    refine ⟨hw0, ?_⟩
    have h1 : r_sub • u.1 = x_end₁.1 := congrArg Subtype.val hu
    rw [show xe1s = r_sub⁻¹ • x_end₁.1 from rfl, ← h1, inv_smul_smul₀ hrsub_pos.ne']
  have hM2_only_s : ∀ w u : ClosedD2, M₂.disc.core w = F_sub.core u → w.1 = 0 ∧ u.1 = xe2s := fun w u hEq => by
    have hru : r_sub • u.1 ∈ ClosedD2 := mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrsub_pos]; nlinarith [mem_closedBall_zero_iff.mp u.2])
    have hEq' : M₂.disc.core w = S.F_patch.core ⟨r_sub • u.1, hru⟩ := by
      rw [hEq, ← discCoreMap4D_eq_core F_sub u, hScale u.1, discCoreMap4D_eq_core S.F_patch ⟨r_sub • u.1, hru⟩]
    obtain ⟨hw0, hu⟩ := hM2_uniq w ⟨r_sub • u.1, hru⟩ hEq'
    refine ⟨hw0, ?_⟩
    have h1 : r_sub • u.1 = x_end₂.1 := congrArg Subtype.val hu
    rw [show xe2s = r_sub⁻¹ • x_end₂.1 from rfl, ← h1, inv_smul_smul₀ hrsub_pos.ne']
  -- Step 4: Tube 1 eliminates `(y₁, x₁)` into `(M₁, Δ₁)`!
  have hy₁_inS : C.disc.core y₁ ∈ T6.Φ '' surf.image := hEq₁ ▸ hF_core_sub_S (mem_range_self x₁)
  have hy₂_inS : C.disc.core y₂ ∈ T6.Φ '' surf.image := hEq₂ ▸ hF_core_sub_S (mem_range_self x₂)
  have hpc_y₁ := hCpc_ev_base y₁ (hSurf_sub_base hy₁_inS)
  have hpc_y₂ := hCpc_ev_base y₂ (hSurf_sub_base hy₂_inS)
  have hEq₁_pc : discCoreMap4D C_pc.disc y₁.1 = discCoreMap4D F_sub x₁.1 := by
    rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core, hpc_y₁.1, hEq₁]
  have hEq₂_pc : discCoreMap4D C_pc.disc y₂.1 = discCoreMap4D F_sub x₂.1 := by
    rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core, hpc_y₂.1, hEq₂]
  have hsgn₁_pc_eq : manifoldTransverseSign4D P.orient (discCoreMap4D F_sub) (discCoreMap4D C_pc.disc) x₁.1 y₁.1 =
      manifoldTransverseSign4D P.orient (discCoreMap4D F_sub) (discCoreMap4D C.disc) x₁.1 y₁.1 :=
    p1bStep3_sign_congr_nhds_right P.orient hpc_y₁.2
  have hsgn₂_pc_eq : manifoldTransverseSign4D P.orient (discCoreMap4D F_sub) (discCoreMap4D C_pc.disc) x₂.1 y₂.1 =
      manifoldTransverseSign4D P.orient (discCoreMap4D F_sub) (discCoreMap4D C.disc) x₂.1 y₂.1 :=
    p1bStep3_sign_congr_nhds_right P.orient hpc_y₂.2
  have hxe1_nCpc : discCoreMap4D F_sub xe1s ∉ range C_pc.disc.core := by
    rw [hScale, show r_sub • xe1s = x_end₁.1 from smul_inv_smul₀ hrsub_pos.ne' _, discCoreMap4D_eq_core]
    exact hBall_nCpc x_end₁ hxe1_ball
  have hxe2_nCpc : discCoreMap4D F_sub xe2s ∉ range C_pc.disc.core := by
    rw [hScale, show r_sub • xe2s = x_end₂.1 from smul_inv_smul₀ hrsub_pos.ne' _, discCoreMap4D_eq_core]
    exact hBall_nCpc x_end₂ hxe2_ball
  have hx1_ne_xe1 : x₁.1 ≠ xe1s := fun h => hxe1_nCpc ⟨y₁, (discCoreMap4D_eq_core _ _).symm.trans (hEq₁_pc.trans (congrArg _ h))⟩
  have hx1_ne_xe2 : x₁.1 ≠ xe2s := fun h => hxe2_nCpc ⟨y₁, (discCoreMap4D_eq_core _ _).symm.trans (hEq₁_pc.trans (congrArg _ h))⟩
  have hx2_ne_xe2 : x₂.1 ≠ xe2s := fun h => hxe2_nCpc ⟨y₂, (discCoreMap4D_eq_core _ _).symm.trans (hEq₂_pc.trans (congrArg _ h))⟩
  let Z₁ : Set Euc2 :=
    Subtype.val '' ((F_sub.core ⁻¹' (range C_pc.disc.core ∩ T6.Φ '' surf.image)) \ {x₁}) ∪ {xe2s}
  have hZ₁_fin : Z₁.Finite :=
    (((hGood_pc.1.image C_pc.disc.core |>.subset (by rintro _ ⟨⟨u, rfl⟩, hu⟩; exact ⟨u, hu, rfl⟩)).preimage
      hF_core_inj.injOn).subset sdiff_subset |>.image _).union (finite_singleton _)
  have hx1_nZ1 : x₁.1 ∉ Z₁ := by
    rintro (⟨x, ⟨_, hne⟩, hval⟩ | heq)
    · exact hne (Subtype.ext hval)
    · exact hx1_ne_xe2 heq
  have hxe1_nZ1 : xe1s ∉ Z₁ := by
    rintro (⟨x, ⟨⟨hxC, _⟩, _⟩, hval⟩ | heq)
    · exact hxe1_nCpc (by rwa [← hval, discCoreMap4D_eq_core])
    · exact hxe12s_ne heq
  let M2_col : Set M := M₂.disc.framing '' {p : StandardHandle | 2 / 3 ≤ ‖(p.1 : Euc2)‖}
  have hM2col_cpt : IsCompact M2_col :=
    ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact).image
      M₂.disc.framing.continuous
  let C_avoid₁ : Set M :=
    K_keep ∪ range b.map ∪ range M₂.disc.core ∪ range b₂.map ∪ M2_col ∪ range Δ₂.disc.framing
  have hCav1_cpt : IsCompact C_avoid₁ :=
    (((((hKkeep_cpt.union (isCompact_range b.isEmbedding.continuous)).union
      (isCompact_range M₂.disc.core.continuous)).union
      (isCompact_range b₂.isEmbedding.continuous)).union hM2col_cpt).union
      (isCompact_range Δ₂.disc.framing.continuous))
  have hCav1_disj : Disjoint (discCoreMap4D F_sub '' (OpenD2 \ Z₁)) C_avoid₁ := by
    rw [disjoint_left]; rintro _ ⟨x, ⟨hxo, hxZ⟩, rfl⟩ hm
    let xc : ClosedD2 := ⟨x, ball_subset_closedBall hxo⟩
    have hxc_fr : F_sub.core xc ∈ range F_sub.framing := F_sub.range_core_subset (mem_range_self xc)
    have hxc_base : F_sub.core xc ∈ T6.baseCarrier := hF_core_sub_base (mem_range_self xc)
    rw [discCoreMap4D_eq_core F_sub xc] at hm
    rcases hm with (((((hK | hb) | ⟨w, hw⟩) | hb2) | hmc) | hΔ2)
    · exact disjoint_left.mp hFsub_disj_Kb hxc_fr (Or.inl hK)
    · exact disjoint_left.mp hFsub_disj_Kb hxc_fr (Or.inr hb)
    · exact hxZ (Or.inr (hM2_only_s w xc hw).2)
    · exact disjoint_left.mp hb2_disj_Cbase hb2 (Or.inr hxc_base)
    · exact disjoint_left.mp hM2_col hmc (Or.inr hxc_base)
    · exact disjoint_left.mp hΔ2_base hΔ2 hxc_base
  have hb1_av_C1 : Disjoint (range b₁.map) C_avoid₁ := by
    rw [disjoint_left]; intro m hm1 hmC
    have hm_bm : m ∈ closure S.V_seam := subset_closure (S.V_seam_bdy (hb1_sub hm1))
    rcases hmC with (((((hK | hb) | hm2) | hb2) | hmc) | hΔ2)
    · exact disjoint_left.mp hS_disj_Kkeep (Or.inr hm_bm) (Or.inl hK)
    · exact disjoint_left.mp hS_disj_Kkeep (Or.inr hm_bm) (Or.inr hb)
    · exact disjoint_left.mp hb1_disj_2 hm1 (Or.inl (M₂.disc.range_core_subset hm2))
    · obtain ⟨p, rfl⟩ := hb2
      exact disjoint_left.mp hb1_disj_2 hm1 (Or.inl ⟨p.1, M₂.disc.agrees_boundary p⟩)
    · exact disjoint_left.mp hb1_disj_2 hm1 (Or.inl (image_subset_range _ _ hmc))
    · exact disjoint_left.mp hb1_disj_2 hm1 (Or.inr hΔ2)
  let K_ext₁ : Set M := range C_pc.disc.core ∪ range Δ₂.disc.core
  have hKext1_cpt : IsCompact K_ext₁ := hCpc_cpt.union (isCompact_range Δ₂.disc.core.continuous)
  have hb1_av_Kext1 : Disjoint (range b₁.map) K_ext₁ :=
    Disjoint.union_right (hb1_disj_Cbase.mono_right subset_union_left)
      (hb1_disj_2.mono_right (Δ₂.disc.range_core_subset.trans subset_union_right))
  let S_r1 : Finset ℝ :=
    ((hGood_pc.1.toFinset.filter fun u => u ≠ y₁).image fun u => ‖u.1 - y₁.1‖) ∪
    (hCΔ2_fin.toFinset.image fun p => ‖p.1.1 - y₁.1‖) ∪
    (hCM2_fin.toFinset.image fun p => ‖p.1.1 - y₁.1‖)
  obtain ⟨ρ_cap₁, hρcap1_pos, hρcap1_lt⟩ := ft03b2b_exists_pos_lt_finset S_r1 (by
    intro r hr
    simp only [S_r1, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Set.Finite.mem_toFinset, mem_ofPred_eq] at hr
    rcases hr with ((⟨u, ⟨_, hne⟩, rfl⟩ | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩)
    · exact norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hne (Subtype.ext h))
    · exact norm_pos_iff.mpr (sub_ne_zero.mpr fun h =>
        disjoint_left.mp hΔ2_base (Δ₂.disc.range_core_subset (mem_range_self p.2))
          (hp ▸ (Subtype.ext h : p.1 = y₁) ▸ hpc_y₁.1 ▸ hSurf_sub_base hy₁_inS))
    · exact norm_pos_iff.mpr (sub_ne_zero.mpr fun h => by
        have hp' : M₂.disc.core p.2 = F_sub.core x₁ :=
          hp.symm.trans ((congrArg C_pc.disc.core (Subtype.ext h)).trans (hpc_y₁.1.trans hEq₁))
        exact hx1_ne_xe2 (hM2_only_s p.2 x₁ hp').2))
  obtain ⟨C₁, flip₁, ρ₀₁, δ_s₁, a_pre₁, a_z₁, ha_pre₁, ha_z₁, U_tube₁, V_s0₁,
      hρ01_pos, hρ01_le, hcl1_o, hδs1_pos, hδs1_8,
      _hVs01_o, hVs01_sub, _hVs01_D, hVs01_C1, hUt1_C1, _hUt1_Vs1,
      hflip1_eq, hGen₁, hsi₁,
      hZ1_1, hZ1_ev1, hZ2_1, hZ3a_1, hZ3a_ev1, hZ3b_1, hZ3b'_1, hZ3c_1, _hZ3c_ev1,
      hInv₁, hFoff₁, hUt1_sub_F, hC1_rng, hC1_int, hC1_col⟩ :=
    p1bStep3_singleTube_generic_and_signSum P.orient F_sub hF_bij C_pc hGen_pc
      M₁ hM1_inj Δ₁ hΔ1_M1 hΔ1_tr hΔ1_fin hΔ1_nt hΔ1_bal
      (hS_disj_Kkeep.symm.mono subset_union_right (union_subset (hΔ1_sub.trans (subset_union_left.trans subset_union_left))
        (hM1_sub.trans (subset_union_right.trans subset_union_left))))
      (hb1_disj_Cbase.mono_right subset_union_left)
      (hb1_disj_Cbase.mono_right (hF_core_sub_base.trans subset_union_right))
      (hM1_col.mono_right subset_union_left)
      (hM1_col.mono_right (hF_core_sub_base.trans subset_union_right))
      hCM1_tr hCΔ1_tr hCM1_fin hCΔ1_fin
      (fun u₁ u₂ v hne h12 => (hnt_CC_all u₁ u₂ v hne h12).1)
      (fun u₁ u₂ v hne h12 => (hnt_CC_all u₁ u₂ v hne h12).2.2.1)
      hnt_CΔ1Δ1
      hx₁_o hxe1s_o hx1_ne_xe1 hZ₁_fin hx1_nZ1 hxe1_nZ1 hy₁_o hEq₁_pc
      (by rw [manifoldTransverseSign4D_swap P.orient hEq₁_pc.symm, hsgn₁_pc_eq]; exact hsgn₁_ne)
      hM1_eq_s (by rw [hM1_sgn_s]; exact S.M_hit_transv)
      (fun a b ha hb hEq => congrArg Subtype.val
        (@hF_core_inj ⟨a, ball_subset_closedBall ha.1⟩ ⟨b, ball_subset_closedBall hb.1⟩ (by
          rw [← discCoreMap4D_eq_core F_sub ⟨a, ball_subset_closedBall ha.1⟩,
              ← discCoreMap4D_eq_core F_sub ⟨b, ball_subset_closedBall hb.1⟩]; exact hEq)))
      (fun a ha b hEq => congrArg Subtype.val (hF_core_inj (hEq.trans (discCoreMap4D_eq_core F_sub ⟨a, ball_subset_closedBall ha.1⟩))))
      (fun u ⟨x, ⟨hxo, hxZ⟩, hEq⟩ => by
        let xc : ClosedD2 := ⟨x, ball_subset_closedBall hxo⟩
        have hxc : xc = x₁ := by
          by_contra hne; exact hxZ (Or.inl ⟨xc, ⟨⟨⟨u, hEq.symm.trans (discCoreMap4D_eq_core F_sub xc)⟩,
            hF_core_sub_S (mem_range_self xc)⟩, hne⟩, rfl⟩)
        have huEq : C_pc.disc.core u = C_pc.disc.core y₁ := by
          rw [← hEq, discCoreMap4D_eq_core F_sub xc, hxc, ← hEq₁, ← hpc_y₁.1]
        have hy1_pc : C_pc.disc.core y₁ ∈ T6.Φ '' surf.image :=
          show y₁ ∈ {v : ClosedD2 | C_pc.disc.core v ∈ T6.Φ '' surf.image} by rw [hSet_pc]; exact hy₁_inS
        exact congrArg Subtype.val ((hGood_pc.2 y₁ hy1_pc).2.1 u huEq))
      hM1_only_s (hΔ1_base.mono Δ₁.disc.range_core_subset hF_core_sub_base)
      S.V_seam S.V_seam_open (hb1_sub.trans S.V_seam_bdy) (S.V_seam_cl_obs.mono_left subset_closure)
      hCav1_cpt hCav1_disj hb1_av_C1 (subset_union_right.trans (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans subset_union_left))))
      hKext1_cpt subset_union_left hb1_av_Kext1 zero_lt_one hρcap1_pos
  have hρ01_lt_cap : ρ₀₁ ≤ ρ_cap₁ := hρ01_le.trans (min_le_left _ _)
  have hρ01_qtr : ρ₀₁ ≤ 1 / 4 := hρ01_le.trans (min_le_right _ _)
  have hC1_open_U : C₁.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_room :=
    hC1_int.trans (union_subset (union_subset (union_subset (union_subset hCpc_open_U
      (hUt1_sub_F.trans hFsub_sub_U)) (hΔ1_sub.trans ((subset_union_left.trans (subset_union_left.trans subset_union_left)).trans hS_U)))
      (hM1_sub.trans ((subset_union_right.trans (subset_union_left.trans subset_union_left)).trans hS_U)))
      (hVs01_sub.trans (subset_closure.trans ((subset_union_right.trans subset_union_left).trans hS_U))))
  -- Step 5: Partner updates for `E = Δ₂` and `E = M₂`!
  obtain ⟨hC1Δ2_tr, hC1Δ2_fin, hnt_C1C1Δ2, hnt_C1Δ2Δ2, hsum_C1Δ2⟩ :=
    p1bStep3_singleTube_partner_update P.orient C_pc C₁ M₁ Δ₁ Δ₂
      hρ01_pos hρ01_qtr hcl1_o hδs1_pos hδs1_8 ha_pre₁ ha_z₁
      hZ1_1 hZ1_ev1 hZ2_1 hZ3a_1 hZ3a_ev1 hZ3b_1 hZ3b'_1 hZ3c_1
      (fun v hv => hInv₁ v (Or.inr hv))
      (hUt1_C1.mono_right (Δ₂.disc.range_core_subset.trans subset_union_right))
      (hVs01_C1.mono_right (Δ₂.disc.range_core_subset.trans subset_union_right))
      (hM1_disj_2.mono_right (Δ₂.disc.range_core_subset.trans subset_union_right))
      (fun u w hEq => lt_of_le_of_lt hρ01_lt_cap (hρcap1_lt _ (by
        simp only [S_r1, Finset.mem_union, Finset.mem_image, Set.Finite.mem_toFinset, mem_ofPred_eq]
        exact Or.inl (Or.inr ⟨(u, w), hEq, rfl⟩))))
      hCΔ2_tr hΔ12_tr hCΔ2_fin hΔ12_fin
      (fun u₁ u₂ w hne h12 => (hnt_CC_all u₁ u₂ w hne h12).2.2.2)
      hnt_CΔ12 hnt_Δ112 hnt_CΔ2Δ2
      (fun v w₁ w₂ hne h12 hEq => hnt_Δ221 w₁ w₂ v hne h12 hEq.symm)
  obtain ⟨hC1M2_tr0, hC1M2_fin, hnt_C1C1M2, _, hsum_C1M2⟩ :=
    p1bStep3_singleTube_partner_update P.orient C_pc C₁ M₁ Δ₁ M₂
      hρ01_pos hρ01_qtr hcl1_o hδs1_pos hδs1_8 ha_pre₁ ha_z₁
      hZ1_1 hZ1_ev1 hZ2_1 hZ3a_1 hZ3a_ev1 hZ3b_1 hZ3b'_1 hZ3c_1
      (fun v hv => (disjoint_left.mp hM2_disj_1 (M₂.disc.range_core_subset hv) (Or.inr (Δ₁.disc.range_core_subset (mem_range_self v)))).elim)
      (hUt1_C1.mono_right (subset_union_right.trans (subset_union_left.trans (subset_union_left.trans subset_union_left))))
      (hVs01_C1.mono_right (subset_union_right.trans (subset_union_left.trans (subset_union_left.trans subset_union_left))))
      (hM1_disj_2.mono_right (M₂.disc.range_core_subset.trans subset_union_left))
      (fun u w hEq => lt_of_le_of_lt hρ01_lt_cap (hρcap1_lt _ (by
        simp only [S_r1, Finset.mem_union, Finset.mem_image, Set.Finite.mem_toFinset, mem_ofPred_eq]
        exact Or.inr ⟨(u, w), hEq, rfl⟩)))
      (fun u w hEq => let h := hCM2_tr u w hEq; ⟨h.1, h.2.1.trans (by norm_num), h.2.2⟩)
      (fun v w hEq => (disjoint_left.mp hM2_disj_1 (M₂.disc.range_core_subset (mem_range_self w))
        (Or.inr (Δ₁.disc.range_core_subset (hEq ▸ mem_range_self v)))).elim)
      hCM2_fin
      ((Set.finite_empty).subset fun p hp => (disjoint_left.mp hM2_disj_1
        (M₂.disc.range_core_subset (mem_range_self p.2))
        (Or.inr (Δ₁.disc.range_core_subset (hp ▸ mem_range_self p.1)))).elim)
      (fun u₁ u₂ w hne h12 => (hnt_CC_all u₁ u₂ w hne h12).2.1)
      (fun _ v w hEq => (disjoint_left.mp hM2_disj_1 (M₂.disc.range_core_subset (mem_range_self w))
        (Or.inr (Δ₁.disc.range_core_subset (hEq ▸ mem_range_self v)))).elim)
      (fun v₁ _ w _ _ hEq => (disjoint_left.mp hM2_disj_1 (M₂.disc.range_core_subset (mem_range_self w))
        (Or.inr (Δ₁.disc.range_core_subset (hEq ▸ mem_range_self v₁)))).elim)
      (fun _ w₁ w₂ hne h12 => (hne (Prod.mk.inj (hM2_inj h12)).1).elim)
      (fun _ w₁ w₂ hne h12 => (hne (Prod.mk.inj (hM2_inj h12)).1).elim)
  have hC1_off_ball1 : ∀ x : ClosedD2, ‖x.1 - y₁.1‖ < ρ₀₁ → C₁.disc.core x ∉ T6.Φ '' surf.image := by
    intro x hx hm
    by_cases h2 : 1 / 2 * ρ₀₁ ≤ ‖x.1 - y₁.1‖
    · exact disjoint_left.mp hF_off_disj ⟨hUt1_sub_F (hZ2_1 x h2 hx), hFoff₁ x hx⟩ hm
    · push Not at h2
      by_cases h3a : ‖x.1 - y₁.1‖ ≤ (1 - δ_s₁) * (1 / 2 * ρ₀₁ ^ 2)
      · have hm' := hZ3a_1 x h3a
        have hu_le : ‖ρ₀₁⁻¹ • ((ρ₀₁ / 2)⁻¹ • (x.1 - y₁.1))‖ ≤ 1 := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_inv,
            abs_of_pos hρ01_pos, abs_of_pos (half_pos hρ01_pos)]
          have h1 : ‖x.1 - y₁.1‖ ≤ 1 / 2 * ρ₀₁ ^ 2 := by nlinarith [sq_pos_of_pos hρ01_pos]
          have hmul : ρ₀₁⁻¹ * (ρ₀₁ / 2)⁻¹ * (1 / 2 * ρ₀₁ ^ 2) = 1 := by field_simp [hρ01_pos.ne']
          calc ρ₀₁⁻¹ * ((ρ₀₁ / 2)⁻¹ * ‖x.1 - y₁.1‖) = ρ₀₁⁻¹ * (ρ₀₁ / 2)⁻¹ * ‖x.1 - y₁.1‖ := by ring
            _ ≤ ρ₀₁⁻¹ * (ρ₀₁ / 2)⁻¹ * (1 / 2 * ρ₀₁ ^ 2) := mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = 1 := hmul
        have hcl : radZoom2D a_pre₁ (flipEuc2 flip₁ (radZoom2D a_z₁ (ρ₀₁⁻¹ • ((ρ₀₁ / 2)⁻¹ • (x.1 - y₁.1))))) ∈ ClosedD2 := by
          rw [mem_closedBall_zero_iff]
          exact (radZoom2D_norm_le_one_iff ha_pre₁ _).mpr
            (by rw [flipEuc2_norm]; exact (radZoom2D_norm_le_one_iff ha_z₁ _).mpr hu_le)
        rw [discCoreMap4D_eq_core Δ₁.disc ⟨_, hcl⟩] at hm'
        exact disjoint_left.mp hΔ1_base (Δ₁.disc.range_core_subset (hm' ▸ mem_range_self _)) (hSurf_sub_base hm)
      · push Not at h3a
        by_cases h3b : ‖x.1 - y₁.1‖ ≤ 1 / 2 * ρ₀₁ ^ 2
        · exact disjoint_left.mp S.Δ_clV_disj_base (Or.inr (subset_closure (hVs01_sub (hZ3b_1 x h3a.le h3b)))) (hSurf_sub_base hm)
        · push Not at h3b
          by_cases h3b' : ‖x.1 - y₁.1‖ ≤ 5 / 8 * ρ₀₁ ^ 2
          · exact disjoint_left.mp hM1_col (hZ3b'_1 x h3b.le h3b') (Or.inr (hSurf_sub_base hm))
          · push Not at h3b'
            have hne0 : (ρ₀₁ / 2)⁻¹ • (x.1 - y₁.1) ≠ 0 := by
              simp only [ne_eq, smul_eq_zero, inv_eq_zero, (half_pos hρ01_pos).ne', false_or]
              exact norm_pos_iff.mp (by nlinarith [sq_pos_of_pos hρ01_pos])
            have hnorm_eq : ‖flipEuc2 flip₁ (ρ₀₁ • circleInv2D ((ρ₀₁ / 2)⁻¹ • (x.1 - y₁.1)))‖ =
                1 / 2 * ρ₀₁ ^ 2 / ‖x.1 - y₁.1‖ := by
              rw [flipEuc2_norm, norm_smul, Real.norm_eq_abs, abs_of_pos hρ01_pos, circleInv2D_norm hne0,
                norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (half_pos hρ01_pos)]
              have hp : 0 < ‖x.1 - y₁.1‖ := by nlinarith [sq_pos_of_pos hρ01_pos]
              field_simp [hρ01_pos.ne', hp.ne']
            have hle1 : ‖flipEuc2 flip₁ (ρ₀₁ • circleInv2D ((ρ₀₁ / 2)⁻¹ • (x.1 - y₁.1)))‖ ≤ 1 := by
              rw [hnorm_eq, div_le_one (by nlinarith [sq_pos_of_pos hρ01_pos])]; nlinarith [sq_pos_of_pos hρ01_pos]
            have hpos_m : 0 < ‖flipEuc2 flip₁ (ρ₀₁ • circleInv2D ((ρ₀₁ / 2)⁻¹ • (x.1 - y₁.1)))‖ := by
              rw [hnorm_eq]; exact div_pos (by positivity) (by nlinarith [sq_pos_of_pos hρ01_pos])
            let wm : ClosedD2 := ⟨_, mem_closedBall_zero_iff.mpr hle1⟩
            have hwm0 : wm.1 = 0 := hM1_base wm (by
              rw [← discCoreMap4D_eq_core M₁.disc wm, ← hZ3c_1 x h3b'.le h2]; exact hSurf_sub_base hm)
            dsimp only [wm] at hwm0
            rw [hwm0, norm_zero] at hpos_m; exact lt_irrefl 0 hpos_m
  have hSet_1 : {u : ClosedD2 | C₁.disc.core u ∈ T6.Φ '' surf.image} =
      {u : ClosedD2 | C.disc.core u ∈ T6.Φ '' surf.image} \ {y₁} := by
    ext u; simp only [mem_ofPred_eq, Set.mem_sdiff, mem_singleton_iff]; constructor
    · intro hm
      have hge : ρ₀₁ ≤ ‖u.1 - y₁.1‖ := not_lt.mp fun hlt => hC1_off_ball1 u hlt hm
      have hu_pc : C_pc.disc.core u ∈ T6.Φ '' surf.image := by rwa [← hZ1_1 u hge]
      have hu_c : C.disc.core u ∈ T6.Φ '' surf.image :=
        show u ∈ {v : ClosedD2 | C.disc.core v ∈ T6.Φ '' surf.image} by rw [← hSet_pc]; exact hu_pc
      refine ⟨hu_c, fun heq => ?_⟩
      subst heq; rw [sub_self, norm_zero] at hge; linarith
    · rintro ⟨hm, hne⟩
      have hm_pc : C_pc.disc.core u ∈ T6.Φ '' surf.image :=
        show u ∈ {v : ClosedD2 | C_pc.disc.core v ∈ T6.Φ '' surf.image} by rw [hSet_pc]; exact hm
      have hgt : ρ₀₁ < ‖u.1 - y₁.1‖ := lt_of_le_of_lt hρ01_lt_cap (hρcap1_lt _ (by
        simp only [S_r1, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Set.Finite.mem_toFinset, mem_ofPred_eq]
        exact Or.inl (Or.inl ⟨u, ⟨hm_pc, hne⟩, rfl⟩)))
      rw [hZ1_1 u hgt.le]; exact hm_pc
  have hC1_disj_b2 : Disjoint (range b₂.map) (range C₁.disc.core) := by
    rw [disjoint_right]; rintro _ ⟨u, rfl⟩ hb2
    have hm := hC1_rng (C₁.disc.range_core_subset (mem_range_self u))
    rcases hm with (((hD | hU) | hΔ) | hM) | hV
    · by_cases h1 : ρ₀₁ ≤ ‖u.1 - y₁.1‖
      · rw [hZ1_1 u h1] at hb2; exact disjoint_left.mp hb2_disj_Cbase hb2 (Or.inl (mem_range_self u))
      · push Not at h1
        have hmem_other : C₁.disc.core u ∈ U_tube₁ ∪ range Δ₁.disc.framing ∪ range M₁.disc.framing ∪ V_s0₁ := by
          by_cases h2 : 1 / 2 * ρ₀₁ ≤ ‖u.1 - y₁.1‖
          · exact Or.inl (Or.inl (Or.inl (hZ2_1 u h2 h1)))
          · push Not at h2
            by_cases h3a : ‖u.1 - y₁.1‖ ≤ (1 - δ_s₁) * (1 / 2 * ρ₀₁ ^ 2)
            · have hu_le : ‖ρ₀₁⁻¹ • ((ρ₀₁ / 2)⁻¹ • (u.1 - y₁.1))‖ ≤ 1 := by
                rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_inv,
                  abs_of_pos hρ01_pos, abs_of_pos (half_pos hρ01_pos)]
                have h1' : ‖u.1 - y₁.1‖ ≤ 1 / 2 * ρ₀₁ ^ 2 := by nlinarith [sq_pos_of_pos hρ01_pos]
                have hmul : ρ₀₁⁻¹ * (ρ₀₁ / 2)⁻¹ * (1 / 2 * ρ₀₁ ^ 2) = 1 := by field_simp [hρ01_pos.ne']
                calc ρ₀₁⁻¹ * ((ρ₀₁ / 2)⁻¹ * ‖u.1 - y₁.1‖) = ρ₀₁⁻¹ * (ρ₀₁ / 2)⁻¹ * ‖u.1 - y₁.1‖ := by ring
                  _ ≤ ρ₀₁⁻¹ * (ρ₀₁ / 2)⁻¹ * (1 / 2 * ρ₀₁ ^ 2) := mul_le_mul_of_nonneg_left h1' (by positivity)
                  _ = 1 := hmul
              have hcl : radZoom2D a_pre₁ (flipEuc2 flip₁ (radZoom2D a_z₁ (ρ₀₁⁻¹ • ((ρ₀₁ / 2)⁻¹ • (u.1 - y₁.1))))) ∈ ClosedD2 := by
                rw [mem_closedBall_zero_iff]
                exact (radZoom2D_norm_le_one_iff ha_pre₁ _).mpr
                  (by rw [flipEuc2_norm]; exact (radZoom2D_norm_le_one_iff ha_z₁ _).mpr hu_le)
              exact Or.inl (Or.inl (Or.inr (Δ₁.disc.range_core_subset
                ⟨⟨_, hcl⟩, (discCoreMap4D_eq_core Δ₁.disc _).symm.trans (hZ3a_1 u h3a).symm⟩)))
            · push Not at h3a
              by_cases h3b : ‖u.1 - y₁.1‖ ≤ 1 / 2 * ρ₀₁ ^ 2
              · exact Or.inr (hZ3b_1 u h3a.le h3b)
              · push Not at h3b
                by_cases h3b' : ‖u.1 - y₁.1‖ ≤ 5 / 8 * ρ₀₁ ^ 2
                · exact Or.inl (Or.inr (image_subset_range _ _ (hZ3b'_1 u h3b.le h3b')))
                · push Not at h3b'
                  have hne0 : (ρ₀₁ / 2)⁻¹ • (u.1 - y₁.1) ≠ 0 := by
                    simp only [ne_eq, smul_eq_zero, inv_eq_zero, (half_pos hρ01_pos).ne', false_or]
                    exact norm_pos_iff.mp (by nlinarith [sq_pos_of_pos hρ01_pos])
                  have hle1 : ‖flipEuc2 flip₁ (ρ₀₁ • circleInv2D ((ρ₀₁ / 2)⁻¹ • (u.1 - y₁.1)))‖ ≤ 1 := by
                    rw [flipEuc2_norm, norm_smul, Real.norm_eq_abs, abs_of_pos hρ01_pos, circleInv2D_norm hne0,
                      norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (half_pos hρ01_pos)]
                    have hp : 0 < ‖u.1 - y₁.1‖ := by nlinarith [sq_pos_of_pos hρ01_pos]
                    have heq : ρ₀₁ * ((ρ₀₁ / 2)⁻¹ * ‖u.1 - y₁.1‖)⁻¹ = 1 / 2 * ρ₀₁ ^ 2 / ‖u.1 - y₁.1‖ := by
                      field_simp [hρ01_pos.ne', hp.ne']
                    rw [heq, div_le_one hp]; nlinarith [sq_pos_of_pos hρ01_pos]
                  exact Or.inl (Or.inr (M₁.disc.range_core_subset
                    ⟨⟨_, mem_closedBall_zero_iff.mpr hle1⟩, (discCoreMap4D_eq_core M₁.disc _).symm.trans (hZ3c_1 u h3b'.le h2).symm⟩))
        rcases hmem_other with ((hU | hΔ) | hM) | hV
        · exact disjoint_left.mp hUt1_C1 hU (Or.inl (Or.inl (Or.inr hb2)))
        · exact disjoint_left.mp hb2_disj_1 hb2 (Or.inr hΔ)
        · exact disjoint_left.mp hb2_disj_1 hb2 (Or.inl hM)
        · exact disjoint_left.mp hVs01_C1 hV (Or.inl (Or.inl (Or.inr hb2)))
    · exact disjoint_left.mp hUt1_C1 hU (Or.inl (Or.inl (Or.inr hb2)))
    · exact disjoint_left.mp hb2_disj_1 hb2 (Or.inr hΔ)
    · exact disjoint_left.mp hb2_disj_1 hb2 (Or.inl hM)
    · exact disjoint_left.mp hVs01_C1 hV (Or.inl (Or.inl (Or.inr hb2)))
  have hC1_disj_M2col : Disjoint M2_col (range C₁.disc.core) := by
    rw [disjoint_right]; rintro _ ⟨u, rfl⟩ hmc
    by_cases h1 : ρ₀₁ ≤ ‖u.1 - y₁.1‖
    · rw [hZ1_1 u h1] at hmc; exact disjoint_left.mp hM2_col hmc (Or.inl (mem_range_self u))
    · push Not at h1
      by_cases h2 : 1 / 2 * ρ₀₁ ≤ ‖u.1 - y₁.1‖
      · exact disjoint_left.mp hUt1_C1 (hZ2_1 u h2 h1) (Or.inl (Or.inr hmc))
      · push Not at h2
        by_cases h3a : ‖u.1 - y₁.1‖ ≤ (1 - δ_s₁) * (1 / 2 * ρ₀₁ ^ 2)
        · have hu_le : ‖ρ₀₁⁻¹ • ((ρ₀₁ / 2)⁻¹ • (u.1 - y₁.1))‖ ≤ 1 := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_inv,
              abs_of_pos hρ01_pos, abs_of_pos (half_pos hρ01_pos)]
            have h1' : ‖u.1 - y₁.1‖ ≤ 1 / 2 * ρ₀₁ ^ 2 := by nlinarith [sq_pos_of_pos hρ01_pos]
            have hmul : ρ₀₁⁻¹ * (ρ₀₁ / 2)⁻¹ * (1 / 2 * ρ₀₁ ^ 2) = 1 := by field_simp [hρ01_pos.ne']
            calc ρ₀₁⁻¹ * ((ρ₀₁ / 2)⁻¹ * ‖u.1 - y₁.1‖) = ρ₀₁⁻¹ * (ρ₀₁ / 2)⁻¹ * ‖u.1 - y₁.1‖ := by ring
              _ ≤ ρ₀₁⁻¹ * (ρ₀₁ / 2)⁻¹ * (1 / 2 * ρ₀₁ ^ 2) := mul_le_mul_of_nonneg_left h1' (by positivity)
              _ = 1 := hmul
          have hcl : radZoom2D a_pre₁ (flipEuc2 flip₁ (radZoom2D a_z₁ (ρ₀₁⁻¹ • ((ρ₀₁ / 2)⁻¹ • (u.1 - y₁.1))))) ∈ ClosedD2 := by
            rw [mem_closedBall_zero_iff]
            exact (radZoom2D_norm_le_one_iff ha_pre₁ _).mpr
              (by rw [flipEuc2_norm]; exact (radZoom2D_norm_le_one_iff ha_z₁ _).mpr hu_le)
          exact disjoint_left.mp hM2_disj_1 (image_subset_range _ _ hmc)
            (Or.inr (Δ₁.disc.range_core_subset ⟨⟨_, hcl⟩, (discCoreMap4D_eq_core Δ₁.disc _).symm.trans (hZ3a_1 u h3a).symm⟩))
        · push Not at h3a
          by_cases h3b : ‖u.1 - y₁.1‖ ≤ 1 / 2 * ρ₀₁ ^ 2
          · exact disjoint_left.mp hVs01_C1 (hZ3b_1 u h3a.le h3b) (Or.inl (Or.inr hmc))
          · push Not at h3b
            by_cases h3b' : ‖u.1 - y₁.1‖ ≤ 5 / 8 * ρ₀₁ ^ 2
            · exact disjoint_left.mp hM2_disj_1 (image_subset_range _ _ hmc)
                (Or.inl (image_subset_range _ _ (hZ3b'_1 u h3b.le h3b')))
            · push Not at h3b'
              have hne0 : (ρ₀₁ / 2)⁻¹ • (u.1 - y₁.1) ≠ 0 := by
                simp only [ne_eq, smul_eq_zero, inv_eq_zero, (half_pos hρ01_pos).ne', false_or]
                exact norm_pos_iff.mp (by nlinarith [sq_pos_of_pos hρ01_pos])
              have hle1 : ‖flipEuc2 flip₁ (ρ₀₁ • circleInv2D ((ρ₀₁ / 2)⁻¹ • (u.1 - y₁.1)))‖ ≤ 1 := by
                rw [flipEuc2_norm, norm_smul, Real.norm_eq_abs, abs_of_pos hρ01_pos, circleInv2D_norm hne0,
                  norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (half_pos hρ01_pos)]
                have hp : 0 < ‖u.1 - y₁.1‖ := by nlinarith [sq_pos_of_pos hρ01_pos]
                have heq : ρ₀₁ * ((ρ₀₁ / 2)⁻¹ * ‖u.1 - y₁.1‖)⁻¹ = 1 / 2 * ρ₀₁ ^ 2 / ‖u.1 - y₁.1‖ := by
                  field_simp [hρ01_pos.ne', hp.ne']
                rw [heq, div_le_one hp]; nlinarith [sq_pos_of_pos hρ01_pos]
              exact disjoint_left.mp hM2_disj_1 (image_subset_range _ _ hmc)
                (Or.inl (M₁.disc.range_core_subset
                  ⟨⟨_, mem_closedBall_zero_iff.mpr hle1⟩, (discCoreMap4D_eq_core M₁.disc _).symm.trans (hZ3c_1 u h3b'.le h2).symm⟩))
  have hC1_disj_Kkeep : Disjoint (range C₁.disc.core) K_keep := by
    rw [disjoint_left]; rintro _ ⟨u, rfl⟩ hK
    by_cases h1 : ρ₀₁ ≤ ‖u.1 - y₁.1‖
    · rw [hZ1_1 u h1] at hK; exact disjoint_left.mp hCpc_Kkeep (mem_range_self u) hK
    · push Not at h1
      by_cases h2 : 1 / 2 * ρ₀₁ ≤ ‖u.1 - y₁.1‖
      · exact disjoint_left.mp hUt1_C1 (hZ2_1 u h2 h1) (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hK)))))
      · push Not at h2
        by_cases h3a : ‖u.1 - y₁.1‖ ≤ (1 - δ_s₁) * (1 / 2 * ρ₀₁ ^ 2)
        · have hu_le : ‖ρ₀₁⁻¹ • ((ρ₀₁ / 2)⁻¹ • (u.1 - y₁.1))‖ ≤ 1 := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_inv,
              abs_of_pos hρ01_pos, abs_of_pos (half_pos hρ01_pos)]
            have h1' : ‖u.1 - y₁.1‖ ≤ 1 / 2 * ρ₀₁ ^ 2 := by nlinarith [sq_pos_of_pos hρ01_pos]
            have hmul : ρ₀₁⁻¹ * (ρ₀₁ / 2)⁻¹ * (1 / 2 * ρ₀₁ ^ 2) = 1 := by field_simp [hρ01_pos.ne']
            calc ρ₀₁⁻¹ * ((ρ₀₁ / 2)⁻¹ * ‖u.1 - y₁.1‖) = ρ₀₁⁻¹ * (ρ₀₁ / 2)⁻¹ * ‖u.1 - y₁.1‖ := by ring
              _ ≤ ρ₀₁⁻¹ * (ρ₀₁ / 2)⁻¹ * (1 / 2 * ρ₀₁ ^ 2) := mul_le_mul_of_nonneg_left h1' (by positivity)
              _ = 1 := hmul
          have hcl : radZoom2D a_pre₁ (flipEuc2 flip₁ (radZoom2D a_z₁ (ρ₀₁⁻¹ • ((ρ₀₁ / 2)⁻¹ • (u.1 - y₁.1))))) ∈ ClosedD2 := by
            rw [mem_closedBall_zero_iff]
            exact (radZoom2D_norm_le_one_iff ha_pre₁ _).mpr
              (by rw [flipEuc2_norm]; exact (radZoom2D_norm_le_one_iff ha_z₁ _).mpr hu_le)
          exact disjoint_left.mp hS_disj_Kkeep
            (Or.inl (Or.inl (hΔ1_sub (Δ₁.disc.range_core_subset
              ⟨⟨_, hcl⟩, (discCoreMap4D_eq_core Δ₁.disc _).symm.trans (hZ3a_1 u h3a).symm⟩)))) (Or.inl hK)
        · push Not at h3a
          by_cases h3b : ‖u.1 - y₁.1‖ ≤ 1 / 2 * ρ₀₁ ^ 2
          · exact disjoint_left.mp hVs01_C1 (hZ3b_1 u h3a.le h3b) (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hK)))))
          · push Not at h3b
            by_cases h3b' : ‖u.1 - y₁.1‖ ≤ 5 / 8 * ρ₀₁ ^ 2
            · exact disjoint_left.mp hS_disj_Kkeep
                (Or.inl (Or.inr (hM1_sub (image_subset_range _ _ (hZ3b'_1 u h3b.le h3b'))))) (Or.inl hK)
            · push Not at h3b'
              have hne0 : (ρ₀₁ / 2)⁻¹ • (u.1 - y₁.1) ≠ 0 := by
                simp only [ne_eq, smul_eq_zero, inv_eq_zero, (half_pos hρ01_pos).ne', false_or]
                exact norm_pos_iff.mp (by nlinarith [sq_pos_of_pos hρ01_pos])
              have hle1 : ‖flipEuc2 flip₁ (ρ₀₁ • circleInv2D ((ρ₀₁ / 2)⁻¹ • (u.1 - y₁.1)))‖ ≤ 1 := by
                rw [flipEuc2_norm, norm_smul, Real.norm_eq_abs, abs_of_pos hρ01_pos, circleInv2D_norm hne0,
                  norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (half_pos hρ01_pos)]
                have hp : 0 < ‖u.1 - y₁.1‖ := by nlinarith [sq_pos_of_pos hρ01_pos]
                have heq : ρ₀₁ * ((ρ₀₁ / 2)⁻¹ * ‖u.1 - y₁.1‖)⁻¹ = 1 / 2 * ρ₀₁ ^ 2 / ‖u.1 - y₁.1‖ := by
                  field_simp [hρ01_pos.ne', hp.ne']
                rw [heq, div_le_one hp]; nlinarith [sq_pos_of_pos hρ01_pos]
              exact disjoint_left.mp hS_disj_Kkeep
                (Or.inl (Or.inr (hM1_sub (M₁.disc.range_core_subset
                  ⟨⟨_, mem_closedBall_zero_iff.mpr hle1⟩, (discCoreMap4D_eq_core M₁.disc _).symm.trans (hZ3c_1 u h3b'.le h2).symm⟩)))) (Or.inl hK)
  -- Step 6: Tube 2 eliminates `(y₂, x₂)` into `(M₂, Δ₂)`!
  have hy2_pc_inS : C_pc.disc.core y₂ ∈ T6.Φ '' surf.image :=
    show y₂ ∈ {v : ClosedD2 | C_pc.disc.core v ∈ T6.Φ '' surf.image} by rw [hSet_pc]; exact hy₂_inS
  have hy2_gt1 : ρ₀₁ < ‖y₂.1 - y₁.1‖ := lt_of_le_of_lt hρ01_lt_cap (hρcap1_lt _ (by
    simp only [S_r1, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Set.Finite.mem_toFinset, mem_ofPred_eq]
    exact Or.inl (Or.inl ⟨y₂, ⟨hy2_pc_inS, hy_ne.symm⟩, rfl⟩)))
  have hEq₂_1 : discCoreMap4D C₁.disc y₂.1 = discCoreMap4D F_sub x₂.1 := by
    rw [discCoreMap4D_eq_core, hZ1_1 y₂ hy2_gt1.le, ← discCoreMap4D_eq_core]; exact hEq₂_pc
  have hsgn₂_1_eq : manifoldTransverseSign4D P.orient (discCoreMap4D F_sub) (discCoreMap4D C₁.disc) x₂.1 y₂.1 =
      manifoldTransverseSign4D P.orient (discCoreMap4D F_sub) (discCoreMap4D C.disc) x₂.1 y₂.1 :=
    (p1bStep3_sign_congr_nhds_right P.orient (hZ1_ev1 y₂.1 hy₂_o hy2_gt1)).trans hsgn₂_pc_eq
  have hSet_1_fin : {u : ClosedD2 | C₁.disc.core u ∈ T6.Φ '' surf.image}.Finite := by
    rw [hSet_1]; exact hGood.1.subset sdiff_subset
  let Z₂ : Set Euc2 :=
    Subtype.val '' ((F_sub.core ⁻¹' (range C₁.disc.core ∩ T6.Φ '' surf.image)) \ {x₂})
  have hZ₂_fin : Z₂.Finite :=
    ((hSet_1_fin.image C₁.disc.core |>.subset (by rintro _ ⟨⟨u, rfl⟩, hu⟩; exact ⟨u, hu, rfl⟩)).preimage
      hF_core_inj.injOn).subset sdiff_subset |>.image _
  have hx2_nZ2 : x₂.1 ∉ Z₂ := by rintro ⟨x, ⟨_, hne⟩, hval⟩; exact hne (Subtype.ext hval)
  have hxe2_nZ2 : xe2s ∉ Z₂ := by
    rintro ⟨x, ⟨⟨⟨u, hu⟩, huS⟩, _⟩, hval⟩
    have hu_mem : u ∈ {v : ClosedD2 | C.disc.core v ∈ T6.Φ '' surf.image} \ {y₁} := by
      rw [← hSet_1]; exact show C₁.disc.core u ∈ T6.Φ '' surf.image by rwa [hu]
    have hu_pc : C_pc.disc.core u ∈ T6.Φ '' surf.image :=
      show u ∈ {v : ClosedD2 | C_pc.disc.core v ∈ T6.Φ '' surf.image} by rw [hSet_pc]; exact hu_mem.1
    have hgt : ρ₀₁ < ‖u.1 - y₁.1‖ := lt_of_le_of_lt hρ01_lt_cap (hρcap1_lt _ (by
      simp only [S_r1, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Set.Finite.mem_toFinset, mem_ofPred_eq]
      exact Or.inl (Or.inl ⟨u, ⟨hu_pc, hu_mem.2⟩, rfl⟩)))
    exact hxe2_nCpc ⟨u, (hZ1_1 u hgt.le).symm.trans (hu.trans ((discCoreMap4D_eq_core F_sub x).symm.trans (congrArg _ hval)))⟩
  let S_r2 : Finset ℝ :=
    ((hSet_1_fin.toFinset.filter fun u => u ≠ y₂).image fun u => ‖u.1 - y₂.1‖)
  obtain ⟨ρ_cap₂, hρcap2_pos, hρcap2_lt⟩ := ft03b2b_exists_pos_lt_finset S_r2 (by
    intro r hr
    simp only [S_r2, Finset.mem_image, Finset.mem_filter] at hr
    rcases hr with ⟨u, ⟨_, hne⟩, rfl⟩
    exact norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hne (Subtype.ext h)))
  obtain ⟨C₂, flip₂, ρ₀₂, δ_s₂, a_pre₂, a_z₂, ha_pre₂, ha_z₂, U_tube₂, V_s0₂,
      hρ02_pos, hρ02_le, _hcl2_o, hδs2_pos, _hδs2_8,
      _hVs02_o, hVs02_sub, _hVs02_D, hVs02_C2, hUt2_C2, _hUt2_Vs2,
      hflip2_eq, hGen₂, hsi₂,
      hZ1_2, hZ1_ev2, hZ2_2, hZ3a_2, _hZ3a_ev2, hZ3b_2, hZ3b'_2, hZ3c_2, _hZ3c_ev2,
      _hInv₂, hFoff₂, hUt2_sub_F, _hC2_rng, hC2_int, hC2_col⟩ :=
    p1bStep3_singleTube_generic_and_signSum P.orient F_sub hF_bij C₁ hGen₁
      M₂ hM2_inj Δ₂ hΔ2_M2 hΔ2_tr hΔ2_fin hΔ2_nt hΔ2_bal
      (hS_disj_Kkeep.symm.mono subset_union_right (union_subset (hΔ2_sub.trans (subset_union_left.trans subset_union_left))
        (hM2_sub.trans (subset_union_right.trans subset_union_left))))
      hC1_disj_b2
      (hb2_disj_Cbase.mono_right (hF_core_sub_base.trans subset_union_right))
      hC1_disj_M2col
      (hM2_col.mono_right (hF_core_sub_base.trans subset_union_right))
      (fun u w hEq => by
        have h := hC1M2_tr0 u w hEq
        refine ⟨h.1, not_le.mp fun hge => disjoint_left.mp hC1_disj_M2col
          ⟨(w, ⟨0, mem_closedBall_self zero_le_one⟩), hge, rfl⟩ ⟨u, hEq⟩, h.2.2⟩)
      hC1Δ2_tr hC1M2_fin hC1Δ2_fin hnt_C1C1M2 hnt_C1C1Δ2 hnt_C1Δ2Δ2
      hx₂_o hxe2s_o hx2_ne_xe2 hZ₂_fin hx2_nZ2 hxe2_nZ2 hy₂_o hEq₂_1
      (by rw [manifoldTransverseSign4D_swap P.orient hEq₂_1.symm, hsgn₂_1_eq, hsgn_opp]; exact neg_ne_zero.mpr hsgn₁_ne)
      hM2_eq_s (by rw [hM2_sgn_s]; exact S.M_hit_transv)
      (fun a b ha hb hEq => congrArg Subtype.val
        (@hF_core_inj ⟨a, ball_subset_closedBall ha.1⟩ ⟨b, ball_subset_closedBall hb.1⟩ (by
          rw [← discCoreMap4D_eq_core F_sub ⟨a, ball_subset_closedBall ha.1⟩,
              ← discCoreMap4D_eq_core F_sub ⟨b, ball_subset_closedBall hb.1⟩]; exact hEq)))
      (fun a ha b hEq => congrArg Subtype.val (hF_core_inj (hEq.trans (discCoreMap4D_eq_core F_sub ⟨a, ball_subset_closedBall ha.1⟩))))
      (fun u ⟨x, ⟨hxo, hxZ⟩, hEq⟩ => by
        let xc : ClosedD2 := ⟨x, ball_subset_closedBall hxo⟩
        have hxc : xc = x₂ := by
          by_contra hne; exact hxZ ⟨xc, ⟨⟨⟨u, hEq.symm.trans (discCoreMap4D_eq_core F_sub xc)⟩,
            hF_core_sub_S (mem_range_self xc)⟩, hne⟩, rfl⟩
        have huS : C₁.disc.core u ∈ T6.Φ '' surf.image :=
          hEq ▸ (discCoreMap4D_eq_core F_sub xc ▸ hF_core_sub_S (mem_range_self xc))
        have hu_mem : u ∈ {v : ClosedD2 | C.disc.core v ∈ T6.Φ '' surf.image} \ {y₁} := by
          rw [← hSet_1]; exact huS
        have hu_pc : C_pc.disc.core u ∈ T6.Φ '' surf.image :=
          show u ∈ {v : ClosedD2 | C_pc.disc.core v ∈ T6.Φ '' surf.image} by rw [hSet_pc]; exact hu_mem.1
        have hgt : ρ₀₁ < ‖u.1 - y₁.1‖ := lt_of_le_of_lt hρ01_lt_cap (hρcap1_lt _ (by
          simp only [S_r1, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Set.Finite.mem_toFinset, mem_ofPred_eq]
          exact Or.inl (Or.inl ⟨u, ⟨hu_pc, hu_mem.2⟩, rfl⟩)))
        have huEq : C.disc.core u = C.disc.core y₂ := by
          rw [← (hCpc_ev_base u (hSurf_sub_base hu_mem.1)).1, ← hZ1_1 u hgt.le, ← hEq,
            discCoreMap4D_eq_core F_sub xc, hxc, ← hEq₂]
        exact congrArg Subtype.val ((hGood.2 y₂ hy₂_inS).2.1 u huEq))
      hM2_only_s (hΔ2_base.mono Δ₂.disc.range_core_subset hF_core_sub_base)
      S.V_seam S.V_seam_open (hb2_sub.trans S.V_seam_bdy) (S.V_seam_cl_obs.mono_left subset_closure)
      (hKkeep_cpt.union (isCompact_range b.isEmbedding.continuous))
      (hFsub_disj_Kb.mono_left (by rintro _ ⟨x, ⟨hxo, _⟩, rfl⟩; rw [discCoreMap4D_eq_core F_sub ⟨x, ball_subset_closedBall hxo⟩]; exact F_sub.range_core_subset (mem_range_self _)))
      (hS_disj_Kkeep.mono_left (hb2_sub.trans (S.V_seam_bdy.trans (subset_closure.trans subset_union_right))))
      subset_union_right
      (isCompact_range C₁.disc.core.continuous) Subset.rfl hC1_disj_b2 zero_lt_one hρcap2_pos
  have hρ02_lt_cap : ρ₀₂ ≤ ρ_cap₂ := hρ02_le.trans (min_le_left _ _)
  -- Step 7: Exact sign cancellation `discSelfInterSignSum C₂ = discSelfInterSignSum C`!
  have hΔ1M2_zero : uniDrvDiscDiscSum4D P.orient Δ₁.disc M₂.disc = 0 :=
    ft03b2b_discDiscSum_eq_zero_of_disjoint P.orient Δ₁.disc M₂.disc
      (hM2_disj_1.symm.mono (Δ₁.disc.range_core_subset.trans subset_union_right) M₂.disc.range_core_subset)
  have hflip_opp : (if flip₂ then (-1 : ℤ) else 1) = - (if flip₁ then (-1 : ℤ) else 1) := by
    rw [hflip2_eq, hflip1_eq, hsgn₂_1_eq, hsgn₁_pc_eq, hsgn_opp, hM2_sgn_s, hM1_sgn_s]; ring
  have hsi_cancel : discSelfInterSignSum P.orient C₂.disc = discSelfInterSignSum P.orient C.disc := by
    rw [hsi₂, hsi₁, hsum_C1Δ2, hsum_C1M2, hsum_Δ12_zero, hΔ1M2_zero, hflip_opp, hsum_M_eq, hsum_Δ_eq, hsi_pc]
    ring
  -- Step 8: Restore exact `𝓝ˢ attachingCircle` collar germ relative to `C_pc` (hence `C`)!
  obtain ⟨R₁, hR1_lt, hR1_eq⟩ := hC1_col
  obtain ⟨R₂, hR2_lt, hR2_eq⟩ := hC2_col
  obtain ⟨D_out, _, hDout_int, hDout_core, hDout_open, hDout_si, hDout_gm⟩ :=
    p1bStep3_restore_collar_germ C_pc C₂ (R_col := max R₁ R₂) (max_lt hR1_lt hR2_lt)
      (fun p hp => (hR2_eq p ((le_max_right _ _).trans hp)).trans (hR1_eq p ((le_max_left _ _).trans hp)))
  have hC2_open_U : C₂.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_room :=
    hC2_int.trans (union_subset (union_subset (union_subset (union_subset hC1_open_U
      (hUt2_sub_F.trans hFsub_sub_U)) (hΔ2_sub.trans ((subset_union_left.trans (subset_union_left.trans subset_union_left)).trans hS_U)))
      (hM2_sub.trans ((subset_union_right.trans (subset_union_left.trans subset_union_left)).trans hS_U)))
      (hVs02_sub.trans (subset_closure.trans ((subset_union_right.trans subset_union_left).trans hS_U))))
  have hC2_off_ball2 : ∀ x : ClosedD2, ‖x.1 - y₂.1‖ < ρ₀₂ → C₂.disc.core x ∉ T6.Φ '' surf.image := by
    intro x hx hm
    by_cases h2 : 1 / 2 * ρ₀₂ ≤ ‖x.1 - y₂.1‖
    · exact disjoint_left.mp hF_off_disj ⟨hUt2_sub_F (hZ2_2 x h2 hx), hFoff₂ x hx⟩ hm
    · push Not at h2
      by_cases h3a : ‖x.1 - y₂.1‖ ≤ (1 - δ_s₂) * (1 / 2 * ρ₀₂ ^ 2)
      · have hm' := hZ3a_2 x h3a
        have hu_le : ‖ρ₀₂⁻¹ • ((ρ₀₂ / 2)⁻¹ • (x.1 - y₂.1))‖ ≤ 1 := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_inv,
            abs_of_pos hρ02_pos, abs_of_pos (half_pos hρ02_pos)]
          have h1 : ‖x.1 - y₂.1‖ ≤ 1 / 2 * ρ₀₂ ^ 2 := by nlinarith [sq_pos_of_pos hρ02_pos]
          have hmul : ρ₀₂⁻¹ * (ρ₀₂ / 2)⁻¹ * (1 / 2 * ρ₀₂ ^ 2) = 1 := by field_simp [hρ02_pos.ne']
          calc ρ₀₂⁻¹ * ((ρ₀₂ / 2)⁻¹ * ‖x.1 - y₂.1‖) = ρ₀₂⁻¹ * (ρ₀₂ / 2)⁻¹ * ‖x.1 - y₂.1‖ := by ring
            _ ≤ ρ₀₂⁻¹ * (ρ₀₂ / 2)⁻¹ * (1 / 2 * ρ₀₂ ^ 2) := mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = 1 := hmul
        have hcl : radZoom2D a_pre₂ (flipEuc2 flip₂ (radZoom2D a_z₂ (ρ₀₂⁻¹ • ((ρ₀₂ / 2)⁻¹ • (x.1 - y₂.1))))) ∈ ClosedD2 := by
          rw [mem_closedBall_zero_iff]
          exact (radZoom2D_norm_le_one_iff ha_pre₂ _).mpr
            (by rw [flipEuc2_norm]; exact (radZoom2D_norm_le_one_iff ha_z₂ _).mpr hu_le)
        rw [discCoreMap4D_eq_core Δ₂.disc ⟨_, hcl⟩] at hm'
        exact disjoint_left.mp hΔ2_base (Δ₂.disc.range_core_subset (hm' ▸ mem_range_self _)) (hSurf_sub_base hm)
      · push Not at h3a
        by_cases h3b : ‖x.1 - y₂.1‖ ≤ 1 / 2 * ρ₀₂ ^ 2
        · exact disjoint_left.mp S.Δ_clV_disj_base (Or.inr (subset_closure (hVs02_sub (hZ3b_2 x h3a.le h3b)))) (hSurf_sub_base hm)
        · push Not at h3b
          by_cases h3b' : ‖x.1 - y₂.1‖ ≤ 5 / 8 * ρ₀₂ ^ 2
          · exact disjoint_left.mp hM2_col (hZ3b'_2 x h3b.le h3b') (Or.inr (hSurf_sub_base hm))
          · push Not at h3b'
            have hne0 : (ρ₀₂ / 2)⁻¹ • (x.1 - y₂.1) ≠ 0 := by
              simp only [ne_eq, smul_eq_zero, inv_eq_zero, (half_pos hρ02_pos).ne', false_or]
              exact norm_pos_iff.mp (by nlinarith [sq_pos_of_pos hρ02_pos])
            have hnorm_eq : ‖flipEuc2 flip₂ (ρ₀₂ • circleInv2D ((ρ₀₂ / 2)⁻¹ • (x.1 - y₂.1)))‖ =
                1 / 2 * ρ₀₂ ^ 2 / ‖x.1 - y₂.1‖ := by
              rw [flipEuc2_norm, norm_smul, Real.norm_eq_abs, abs_of_pos hρ02_pos, circleInv2D_norm hne0,
                norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (half_pos hρ02_pos)]
              have hp : 0 < ‖x.1 - y₂.1‖ := by nlinarith [sq_pos_of_pos hρ02_pos]
              field_simp [hρ02_pos.ne', hp.ne']
            have hle1 : ‖flipEuc2 flip₂ (ρ₀₂ • circleInv2D ((ρ₀₂ / 2)⁻¹ • (x.1 - y₂.1)))‖ ≤ 1 := by
              rw [hnorm_eq, div_le_one (by nlinarith [sq_pos_of_pos hρ02_pos])]; nlinarith [sq_pos_of_pos hρ02_pos]
            have hpos_m : 0 < ‖flipEuc2 flip₂ (ρ₀₂ • circleInv2D ((ρ₀₂ / 2)⁻¹ • (x.1 - y₂.1)))‖ := by
              rw [hnorm_eq]; exact div_pos (by positivity) (by nlinarith [sq_pos_of_pos hρ02_pos])
            let wm : ClosedD2 := ⟨_, mem_closedBall_zero_iff.mpr hle1⟩
            have hwm0 : wm.1 = 0 := hM2_base wm (by
              rw [← discCoreMap4D_eq_core M₂.disc wm, ← hZ3c_2 x h3b'.le h2]; exact hSurf_sub_base hm)
            dsimp only [wm] at hwm0
            rw [hwm0, norm_zero] at hpos_m; exact lt_irrefl 0 hpos_m
  have hC2_disj_Kkeep : Disjoint (range C₂.disc.core) K_keep := by
    rw [disjoint_left]; rintro _ ⟨u, rfl⟩ hK
    by_cases h1 : ρ₀₂ ≤ ‖u.1 - y₂.1‖
    · rw [hZ1_2 u h1] at hK; exact disjoint_left.mp hC1_disj_Kkeep (mem_range_self u) hK
    · push Not at h1
      by_cases h2 : 1 / 2 * ρ₀₂ ≤ ‖u.1 - y₂.1‖
      · exact disjoint_left.mp hUt2_C2 (hZ2_2 u h2 h1) (Or.inl hK)
      · push Not at h2
        by_cases h3a : ‖u.1 - y₂.1‖ ≤ (1 - δ_s₂) * (1 / 2 * ρ₀₂ ^ 2)
        · have hu_le : ‖ρ₀₂⁻¹ • ((ρ₀₂ / 2)⁻¹ • (u.1 - y₂.1))‖ ≤ 1 := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_inv,
              abs_of_pos hρ02_pos, abs_of_pos (half_pos hρ02_pos)]
            have h1' : ‖u.1 - y₂.1‖ ≤ 1 / 2 * ρ₀₂ ^ 2 := by nlinarith [sq_pos_of_pos hρ02_pos]
            have hmul : ρ₀₂⁻¹ * (ρ₀₂ / 2)⁻¹ * (1 / 2 * ρ₀₂ ^ 2) = 1 := by field_simp [hρ02_pos.ne']
            calc ρ₀₂⁻¹ * ((ρ₀₂ / 2)⁻¹ * ‖u.1 - y₂.1‖) = ρ₀₂⁻¹ * (ρ₀₂ / 2)⁻¹ * ‖u.1 - y₂.1‖ := by ring
              _ ≤ ρ₀₂⁻¹ * (ρ₀₂ / 2)⁻¹ * (1 / 2 * ρ₀₂ ^ 2) := mul_le_mul_of_nonneg_left h1' (by positivity)
              _ = 1 := hmul
          have hcl : radZoom2D a_pre₂ (flipEuc2 flip₂ (radZoom2D a_z₂ (ρ₀₂⁻¹ • ((ρ₀₂ / 2)⁻¹ • (u.1 - y₂.1))))) ∈ ClosedD2 := by
            rw [mem_closedBall_zero_iff]
            exact (radZoom2D_norm_le_one_iff ha_pre₂ _).mpr
              (by rw [flipEuc2_norm]; exact (radZoom2D_norm_le_one_iff ha_z₂ _).mpr hu_le)
          exact disjoint_left.mp hS_disj_Kkeep
            (Or.inl (Or.inl (hΔ2_sub (Δ₂.disc.range_core_subset
              ⟨⟨_, hcl⟩, (discCoreMap4D_eq_core Δ₂.disc _).symm.trans (hZ3a_2 u h3a).symm⟩)))) (Or.inl hK)
        · push Not at h3a
          by_cases h3b : ‖u.1 - y₂.1‖ ≤ 1 / 2 * ρ₀₂ ^ 2
          · exact disjoint_left.mp hVs02_C2 (hZ3b_2 u h3a.le h3b) (Or.inl hK)
          · push Not at h3b
            by_cases h3b' : ‖u.1 - y₂.1‖ ≤ 5 / 8 * ρ₀₂ ^ 2
            · exact disjoint_left.mp hS_disj_Kkeep
                (Or.inl (Or.inr (hM2_sub (image_subset_range _ _ (hZ3b'_2 u h3b.le h3b'))))) (Or.inl hK)
            · push Not at h3b'
              have hne0 : (ρ₀₂ / 2)⁻¹ • (u.1 - y₂.1) ≠ 0 := by
                simp only [ne_eq, smul_eq_zero, inv_eq_zero, (half_pos hρ02_pos).ne', false_or]
                exact norm_pos_iff.mp (by nlinarith [sq_pos_of_pos hρ02_pos])
              have hle1 : ‖flipEuc2 flip₂ (ρ₀₂ • circleInv2D ((ρ₀₂ / 2)⁻¹ • (u.1 - y₂.1)))‖ ≤ 1 := by
                rw [flipEuc2_norm, norm_smul, Real.norm_eq_abs, abs_of_pos hρ02_pos, circleInv2D_norm hne0,
                  norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (half_pos hρ02_pos)]
                have hp : 0 < ‖u.1 - y₂.1‖ := by nlinarith [sq_pos_of_pos hρ02_pos]
                have heq : ρ₀₂ * ((ρ₀₂ / 2)⁻¹ * ‖u.1 - y₂.1‖)⁻¹ = 1 / 2 * ρ₀₂ ^ 2 / ‖u.1 - y₂.1‖ := by
                  field_simp [hρ02_pos.ne', hp.ne']
                rw [heq, div_le_one hp]; nlinarith [sq_pos_of_pos hρ02_pos]
              exact disjoint_left.mp hS_disj_Kkeep
                (Or.inl (Or.inr (hM2_sub (M₂.disc.range_core_subset
                  ⟨⟨_, mem_closedBall_zero_iff.mpr hle1⟩, (discCoreMap4D_eq_core M₂.disc _).symm.trans (hZ3c_2 u h3b'.le h2).symm⟩)))) (Or.inl hK)
  have hSet_2 : {u : ClosedD2 | C₂.disc.core u ∈ T6.Φ '' surf.image} =
      {u : ClosedD2 | C.disc.core u ∈ T6.Φ '' surf.image} \ {y₁, y₂} := by
    ext u; simp only [mem_ofPred_eq, Set.mem_sdiff, mem_insert_iff, mem_singleton_iff, not_or]; constructor
    · intro hm
      have hge : ρ₀₂ ≤ ‖u.1 - y₂.1‖ := not_lt.mp fun hlt => hC2_off_ball2 u hlt hm
      have hu1 : u ∈ {v : ClosedD2 | C₁.disc.core v ∈ T6.Φ '' surf.image} :=
        show C₁.disc.core u ∈ T6.Φ '' surf.image by rwa [← hZ1_2 u hge]
      rw [hSet_1] at hu1
      refine ⟨hu1.1, hu1.2, fun heq => ?_⟩
      subst heq; rw [sub_self, norm_zero] at hge; linarith
    · rintro ⟨hm, hne1, hne2⟩
      have hu1 : u ∈ {v : ClosedD2 | C₁.disc.core v ∈ T6.Φ '' surf.image} := by rw [hSet_1]; exact ⟨hm, hne1⟩
      have hgt2 : ρ₀₂ < ‖u.1 - y₂.1‖ := lt_of_le_of_lt hρ02_lt_cap (hρcap2_lt _ (by
        simp only [S_r2, Finset.mem_image, Finset.mem_filter, Set.Finite.mem_toFinset]
        exact ⟨u, ⟨hu1, hne2⟩, rfl⟩))
      rw [hZ1_2 u hgt2.le]; exact hu1
  have hRem_C2 : ∀ u : ClosedD2, C.disc.core u ∈ T6.Φ '' surf.image → u ≠ y₁ → u ≠ y₂ →
      C₂.disc.core u = C.disc.core u ∧ discCoreMap4D C₂.disc =ᶠ[𝓝 u.1] discCoreMap4D C.disc := by
    intro u hu hne1 hne2
    have huo : u.1 ∈ OpenD2 := (hGood.2 u hu).1
    have hu_pc : C_pc.disc.core u ∈ T6.Φ '' surf.image :=
      show u ∈ {v : ClosedD2 | C_pc.disc.core v ∈ T6.Φ '' surf.image} by rw [hSet_pc]; exact hu
    have hgt1 : ρ₀₁ < ‖u.1 - y₁.1‖ := lt_of_le_of_lt hρ01_lt_cap (hρcap1_lt _ (by
      simp only [S_r1, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Set.Finite.mem_toFinset, mem_ofPred_eq]
      exact Or.inl (Or.inl ⟨u, ⟨hu_pc, hne1⟩, rfl⟩)))
    have hu1 : u ∈ {v : ClosedD2 | C₁.disc.core v ∈ T6.Φ '' surf.image} := by rw [hSet_1]; exact ⟨hu, hne1⟩
    have hgt2 : ρ₀₂ < ‖u.1 - y₂.1‖ := lt_of_le_of_lt hρ02_lt_cap (hρcap2_lt _ (by
      simp only [S_r2, Finset.mem_image, Finset.mem_filter, Set.Finite.mem_toFinset]
      exact ⟨u, ⟨hu1, hne2⟩, rfl⟩))
    have hev_pc := hCpc_ev_base u (hSurf_sub_base hu)
    exact ⟨(hZ1_2 u hgt2.le).trans ((hZ1_1 u hgt1.le).trans hev_pc.1),
      (hZ1_ev2 u.1 huo hgt2).trans ((hZ1_ev1 u.1 huo hgt1).trans hev_pc.2)⟩
  have hGood_C2 : P1BStep2GoodSurfaceHits P.orient C₂ surf T6.Φ := by
    refine ⟨by rw [hSet_2]; exact hGood.1.subset sdiff_subset, fun u hu => ?_⟩
    have hum : u ∈ {v : ClosedD2 | C.disc.core v ∈ T6.Φ '' surf.image} \ {y₁, y₂} := by
      rw [← hSet_2]; exact hu
    have hne1 : u ≠ y₁ := fun h => hum.2 (Or.inl h)
    have hne2 : u ≠ y₂ := fun h => hum.2 (Or.inr h)
    obtain ⟨huo, hu_uniq, xi, hxi_reg, hxi_eq, hxi_sign⟩ := hGood.2 u hum.1
    have hr := hRem_C2 u hum.1 hne1 hne2
    refine ⟨huo, fun v hv => ?_, xi, hxi_reg, hxi_eq.trans hr.1.symm, ?_⟩
    · have hvS : C₂.disc.core v ∈ T6.Φ '' surf.image := hv ▸ hu
      have hvm : v ∈ {w : ClosedD2 | C.disc.core w ∈ T6.Φ '' surf.image} \ {y₁, y₂} := by
        rw [← hSet_2]; exact hvS
      have hrv := hRem_C2 v hvm.1 (fun h => hvm.2 (Or.inl h)) (fun h => hvm.2 (Or.inr h))
      exact hu_uniq v (hrv.1.symm.trans (hv.trans hr.1))
    · rwa [ft03b2b_surfSign_congr_nhds P.orient surf T6.Φ hr.2]
  refine ⟨D_out, hDout_int.trans hC2_open_U, hDout_gm.trans hgm_pc,
    ft03b2b_genericCap_of_core_eq P.orient hGen₂ hDout_core hDout_open,
    (hDout_si P.orient).trans hsi_cancel,
    by rw [disjoint_left]; rintro _ ⟨u, rfl⟩ hK; rw [hDout_core u] at hK; exact disjoint_left.mp hC2_disj_Kkeep (mem_range_self u) hK,
    ft03b2b_goodHits_of_core_eq P.orient hGood_C2 hDout_core hDout_open,
    by ext u; simp only [mem_ofPred_eq, hDout_core]; exact Set.ext_iff.mp hSet_2 u,
    fun u hu hne1 hne2 => ?_⟩
  have hr := hRem_C2 u hu hne1 hne2
  refine ⟨(hDout_core u).trans hr.1, ?_⟩
  exact Filter.EventuallyEq.trans
    (Filter.eventually_of_mem (isOpen_ball.mem_nhds (hGood.2 u hu).1) hDout_open) hr.2

end SinglePairClear

/-! ## Section 2 — Complete Sign-Preserving Clearing of Opposite-Sign `r₂` Pair Lists -/

section FullPairedClear

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

set_option maxHeartbeats 6000000 in
/-- **Complete Sign-Preserving Stage-2 Dual Clearing of Opposite-Sign Hit Pairs
(`p1bStep3_stage2Dual_clear_r2_pairs_preserving_signSum`)**:
Slides all hits of a disjoint opposite-sign pair list `ps : List (ClosedD2 × ClosedD2)`
covering `{u | C.disc.core u ∈ T6.Φ '' (dec.r₂ i₁).surface.image}` onto the shrunk flat patch
`F_sub` and clears all `ps.length` pairs via `S : P1BStep3Stage2DualSphere T6 dec i₁`, preserving
`P1BStep2GenericCap`, **exact `discSelfInterSignSum`**, exact `b`, exact `𝓝ˢ attachingCircle`
collar germ, `U_room`-containment, and `K_keep`-avoidance! -/
theorem p1bStep3_stage2Dual_clear_r2_pairs_preserving_signSum
    {l : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U l)
    (dec : SixLevelTowerDecomp T6.tower) (i₁ : dec.r₁.Outlet)
    (S : P1BStep3Stage2DualSphere T6 dec i₁)
    {b : FramedDiskBoundary M OG.obstacleWExt} (C : SmoothCap4D b)
    (hGen : P1BStep2GenericCap P.orient C)
    (hGood : P1BStep2GoodSurfaceHits P.orient C (dec.r₂ i₁).surface T6.Φ)
    (ps : List (ClosedD2 × ClosedD2))
    (hps_nd : (ps.flatMap fun p => [p.1, p.2]).Nodup)
    (hps_eq : {u : ClosedD2 | C.disc.core u ∈ T6.Φ '' (dec.r₂ i₁).surface.image} =
      {u : ClosedD2 | u ∈ ps.flatMap fun p => [p.1, p.2]})
    (hps_opp : ∀ p ∈ ps, ∃ x₁ x₂ : (dec.r₂ i₁).surface.sites.ambientSurface,
      x₁ ∈ (dec.r₂ i₁).surface.sites.regularInterior ∧
      x₂ ∈ (dec.r₂ i₁).surface.sites.regularInterior ∧
      C.disc.core p.1 = T6.Φ ((dec.r₂ i₁).surface.parametrization x₁) ∧
      C.disc.core p.2 = T6.Φ ((dec.r₂ i₁).surface.parametrization x₂) ∧
      p1bStep2_surfaceOrientedSign4D P.orient (dec.r₂ i₁).surface T6.Φ (discCoreMap4D C.disc) p.2.1 x₂ =
        - p1bStep2_surfaceOrientedSign4D P.orient (dec.r₂ i₁).surface T6.Φ (discCoreMap4D C.disc) p.1.1 x₁)
    {U_room Z_prot O_bdy K_keep : Set M}
    (hUroom_o : IsOpen U_room) (hUroom_obs : Disjoint U_room OG.obstacleWExt)
    (hC_open_U : C.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_room)
    (hW_U : T6.Φ '' T6.W ⊆ U_room)
    (hS_U : S.closedCarrier ⊆ U_room)
    (hO_open : IsOpen O_bdy) (hO_bdy : range b.map ⊆ O_bdy)
    (hO_Z : O_bdy ⊆ Z_prot) (hK_Z : OG.obstacleWExt ⊆ Z_prot)
    (hZ_disj_reg : Disjoint (closure Z_prot)
      (T6.Φ '' ((dec.r₂ i₁).surface.parametrization '' (dec.r₂ i₁).surface.sites.regularInterior)))
    (hKkeep_cpt : IsCompact K_keep) (hKkeep_Z : K_keep ⊆ Z_prot)
    (hC_disj_Kkeep : Disjoint (range C.disc.core) K_keep)
    (hCbdy_disj_S : Disjoint (range b.map) S.closedCarrier)
    (hS_disj_Kkeep : Disjoint (range S.Δ0.disc.framing ∪ range S.M0.disc.framing ∪ closure S.V_seam)
      (K_keep ∪ range b.map))
    (hKkeep_disj_Fsub : Disjoint (K_keep ∪ range b.map)
      (T6.Φ '' ((dec.r₂ i₁).surface.parametrization '' (dec.r₂ i₁).surface.sites.regularInterior) ∪
        (range S.F_patch.framing \ T6.Φ '' (dec.r₂ i₁).surface.image))) :
    ∃ D_out : SmoothCap4D b,
      D_out.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_room ∧
      ((D_out.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
        (C.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
      P1BStep2GenericCap P.orient D_out ∧
      discSelfInterSignSum P.orient D_out.disc = discSelfInterSignSum P.orient C.disc ∧
      Disjoint (range D_out.disc.core) (T6.Φ '' (dec.r₂ i₁).surface.image) ∧
      Disjoint (range D_out.disc.core) K_keep := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  let surf := (dec.r₂ i₁).surface
  have hh1_sub_t : (dec.h₁ i₁).support ⊆ T6.tower.support := fun x hx => by
    rw [dec.eq₁]; exact Tower.child_subset dec.h₁ i₁ hx
  have hr2_sub_W : surf.image ⊆ T6.W :=
    (subset_union_left.trans (p1bStep3_h1_support_eq_r2_union_h2 dec i₁).symm.subset).trans
      (hh1_sub_t.trans (subset_union_left.trans T6.base_sub))
  by_cases hNil : ps = []
  · subst hNil
    refine ⟨C, hC_open_U, EventuallyEq.rfl, hGen, rfl, ?_, hC_disj_Kkeep⟩
    rw [disjoint_left]; rintro _ ⟨u, rfl⟩ huS
    have hm : u ∈ {v : ClosedD2 | C.disc.core v ∈ T6.Φ '' surf.image} := huS
    rw [hps_eq] at hm; simp at hm
  obtain ⟨r_sub, ρ_n, _, F_sub, z_sub, x_end_sub, hrsub_pos, hrsub_lt1, _, _, hxend_eq, hxe_open,
      hFsub_ext, hz_sub_eq, hF_inj, hF_bij, hF_rng, hF_off_disj, _, _, _, hz_props, hF_transv_plane,
      _, _, _, _, hBall_sub_Fsub⟩ :=
    p1bStep3_stage2Dual_shrinkPatch T6 dec i₁ S
  have hF_core_inj : Injective F_sub.core := fun a b hEq => (Prod.mk.inj (hF_inj hEq)).1
  have hF_core_sub_S : range F_sub.core ⊆ T6.Φ '' surf.image := by
    rintro _ ⟨x, rfl⟩; rw [(hz_props x).2]; have hz := (hz_props x).1
    exact mem_image_of_mem _ (mem_image_of_mem _
      ((surf.sites.planeInclusion_mem_surface_iff (ft03b2b_rem34_sub_chart surf.sites hz.2)).mpr
        (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp hz.1).le)))
  have hFsub_disj_Kb : Disjoint (range F_sub.framing) (K_keep ∪ range b.map) := by
    rw [disjoint_left]; intro y hyF hyKb
    by_cases hyS : y ∈ T6.Φ '' surf.image
    · by_cases hyC : y ∈ range F_sub.core
      · obtain ⟨x, rfl⟩ := hyC
        have hreg : F_sub.core x ∈ T6.Φ '' (surf.parametrization '' surf.sites.regularInterior) := by
          rw [(hz_props x).2]; exact mem_image_of_mem _ (mem_image_of_mem _
            (ft03b2b_plane_mem_regInt surf (hz_props x).1.1 (hz_props x).1.2))
        exact disjoint_left.mp hKkeep_disj_Fsub hyKb (Or.inl hreg)
      · exact disjoint_left.mp hF_off_disj ⟨hyF, hyC⟩ hyS
    · exact disjoint_left.mp hKkeep_disj_Fsub hyKb (Or.inr ⟨hF_rng hyF, hyS⟩)
  -- Enumerate the `2 * m` hits in `L := ps.flatMap fun p => [p.1, p.2]`:
  let m : ℕ := ps.length
  let L : List ClosedD2 := ps.flatMap fun p => [p.1, p.2]
  have hL_len : L.length = 2 * m := by
    dsimp [L, m]; induction ps with
    | nil => simp
    | cons _ tl ih => simp [List.flatMap_cons]; omega
  let n : ℕ := L.length
  let y_hit : Fin n → ClosedD2 := fun i => L[i.1]'(i.2)
  have hyhit_inj : Injective y_hit := fun i j hEq =>
    Fin.ext (congrArg Fin.val (List.nodup_iff_injective_getElem.mp hps_nd hEq))
  have hyhit_mem : ∀ i : Fin n, C.disc.core (y_hit i) ∈ T6.Φ '' surf.image := fun i => by
    change y_hit i ∈ {u : ClosedD2 | C.disc.core u ∈ T6.Φ '' surf.image}
    rw [hps_eq]; exact List.getElem_mem i.2
  -- Choose `n` fresh distinct target points `x_t i ∈ OpenD2 \ {x_end_sub}` on `F_sub`:
  have hOpen_inf : ({u : ClosedD2 | (u : Euc2) ∈ OpenD2} : Set ClosedD2).Infinite := by
    let g_l : Ioo (0 : ℝ) 1 → ClosedD2 := fun t =>
      ⟨WithLp.toLp 2 ![t.1, (0 : ℝ)], mem_closedBall_zero_iff.mpr (by
        rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two, Real.sqrt_sq t.2.1.le, t.2.2.le])⟩
    have hgl_inj : Injective g_l := fun a b hEq => Subtype.ext (by
      simpa [g_l] using congrArg (fun u : ClosedD2 => (u.1 : Euc2) 0) hEq)
    have : Infinite (Ioo (0 : ℝ) 1) := (Ioo_infinite zero_lt_one).to_subtype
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
      exact mem_image_of_mem _ (mem_image_of_mem _ (ft03b2b_plane_mem_regInt surf hz.1 hz.2)))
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
  -- Record original surface point `xi0 i` for each `i : Fin n`:
  have hxi0_ex : ∀ i : Fin n, ∃ xi ∈ surf.sites.regularInterior,
      C.disc.core (y_hit i) = T6.Φ (surf.parametrization xi) := fun i =>
    let ⟨_, _, xi, hreg, heq, _⟩ := hGood.2 (y_hit i) (hyhit_mem i); ⟨xi, hreg, heq.symm⟩
  choose xi0 hxi0_reg hxi0_eq using hxi0_ex
  -- Step 1: Slide all `n` hits onto `x_t i`, preserving `discSelfInterSignSum` AND every hit's `surfaceOrientedSign4D`!
  have hSlideLoop : ∀ k : ℕ, k ≤ n →
      ∃ (Φ_k : SmoothDiffeo4D M) (C_k : SmoothCap4D b),
        (∀ x ∉ T6.Φ '' T6.W, Φ_k x = x) ∧
        (∀ x ∈ Z_prot, Φ_k x = x) ∧
        range C_k.disc.framing = Φ_k '' range C.disc.framing ∧
        range C_k.disc.core = Φ_k '' range C.disc.core ∧
        (∀ u : Euc2, discCoreMap4D C_k.disc u = Φ_k (discCoreMap4D C.disc u)) ∧
        P1BStep2GenericCap P.orient C_k ∧
        discSelfInterSignSum P.orient C_k.disc = discSelfInterSignSum P.orient C.disc ∧
        ((C_k.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
          (C.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
        P1BStep2GoodSurfaceHits P.orient C_k surf T6.Φ ∧
        {u : ClosedD2 | C_k.disc.core u ∈ T6.Φ '' surf.image} = {u : ClosedD2 | C.disc.core u ∈ T6.Φ '' surf.image} ∧
        (∀ i : Fin n, i.1 < k →
          C_k.disc.core (y_hit i) = F_sub.core (x_t i) ∧
          p1bStep2_surfaceOrientedSign4D P.orient surf T6.Φ (discCoreMap4D C_k.disc) (y_hit i).1
            (surf.sites.planeInclusion (z_sub (x_t i))) =
            p1bStep2_surfaceOrientedSign4D P.orient surf T6.Φ (discCoreMap4D C.disc) (y_hit i).1 (xi0 i)) ∧
        (∀ i : Fin n, k ≤ i.1 →
          C_k.disc.core (y_hit i) = C.disc.core (y_hit i) ∧
          discCoreMap4D C_k.disc =ᶠ[𝓝 (y_hit i).1] discCoreMap4D C.disc) := by
    intro k; induction k with
    | zero =>
      intro _
      refine ⟨SmoothDiffeo4D.refl M, C, fun _ _ => rfl, fun _ _ => rfl,
        by simp [SmoothDiffeo4D.refl], by simp [SmoothDiffeo4D.refl], fun _ => rfl,
        hGen, rfl, EventuallyEq.rfl, hGood, rfl,
        fun _ h => (Nat.not_lt_zero _ h).elim, fun _ _ => ⟨rfl, EventuallyEq.rfl⟩⟩
    | succ k ih =>
      intro hkle
      obtain ⟨Φ_k, C_k, hΦk_out, hΦk_Z, hFrk, hCok, hCok_pt, hGenk, hsik, hgk, hGoodk, hSetk, hDonek, hRemk⟩ :=
        ih (Nat.le_of_succ_le hkle)
      let idx : Fin n := ⟨k, hkle⟩
      have hC_idx_S : C_k.disc.core (y_hit idx) ∈ T6.Φ '' surf.image := by
        rw [(hRemk idx le_rfl).1]; exact hyhit_mem idx
      have hx₀_eq : C_k.disc.core (y_hit idx) = T6.Φ (surf.parametrization (xi0 idx)) :=
        (hRemk idx le_rfl).1.trans (hxi0_eq idx)
      let x₀ := xi0 idx
      have hx₀_reg := hxi0_reg idx
      let q_tgt : M := F_sub.core (x_t idx)
      let z_tgt : ℂ := z_sub (x_t idx)
      have hqtgt_eq : q_tgt = T6.Φ (surf.parametrization (surf.sites.planeInclusion z_tgt)) := (hz_props (x_t idx)).2
      let X_forb : Set M := (range C_k.disc.core ∩ T6.Φ '' surf.image) \ {C_k.disc.core (y_hit idx)}
      have hXf_fin : X_forb.Finite := (hGoodk.1.image C_k.disc.core |>.subset (by
        rintro _ ⟨⟨u, rfl⟩, huS⟩; exact ⟨u, huS, rfl⟩)).subset sdiff_subset
      have hp_nX : T6.Φ (surf.parametrization x₀) ∉ X_forb := fun h => h.2 hx₀_eq.symm
      have hq_nX : q_tgt ∉ X_forb := by
        rintro ⟨⟨⟨u, huEq⟩, huS⟩, _⟩
        have hu_mem : u ∈ L := by
          have h1 : u ∈ {v : ClosedD2 | C_k.disc.core v ∈ T6.Φ '' surf.image} :=
            show C_k.disc.core u ∈ T6.Φ '' surf.image by rw [huEq]; exact huS
          rw [hSetk, hps_eq] at h1; exact h1
        obtain ⟨j_nat, hj_lt, hj_eq⟩ := List.getElem_of_mem hu_mem
        let j : Fin n := ⟨j_nat, hj_lt⟩
        have hqt_u : C_k.disc.core (y_hit j) = q_tgt := by dsimp only [y_hit, j]; rw [hj_eq]; exact huEq
        by_cases hjk : j.1 < k
        · rw [(hDonek j hjk).1] at hqt_u
          exact (Nat.ne_of_lt hjk) (congrArg Fin.val (hxt_inj (hF_core_inj hqt_u)))
        · rw [(hRemk j (not_lt.mp hjk)).1] at hqt_u
          exact hxt_nC idx ⟨y_hit j, hqt_u⟩
      have hpq_ne : T6.Φ (surf.parametrization x₀) ≠ q_tgt := fun hEq =>
        hxt_nC idx ⟨y_hit idx, (hRemk idx le_rfl).1.symm.trans (hx₀_eq.trans hEq)⟩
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
          discSelfInterSignSum P.orient C_s.disc = discSelfInterSignSum P.orient C_k.disc ∧
          ((C_s.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
            (C_k.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
          (∀ u₀ ∈ ClosedD2, discCoreMap4D C_k.disc u₀ = T6.Φ (surf.parametrization x₀) →
            p1bStep2_surfaceOrientedSign4D P.orient surf T6.Φ (discCoreMap4D C_s.disc) u₀ (surf.sites.planeInclusion z_tgt) =
              p1bStep2_surfaceOrientedSign4D P.orient surf T6.Φ (discCoreMap4D C_k.disc) u₀ x₀) := by
        by_cases hpl : ∃ z₀ ∈ ball (0 : ℂ) 1 ∩ surf.sites.remainingPlane (closedDisk (3 / 4)),
            surf.sites.planeInclusion z₀ = x₀
        · obtain ⟨z₀, ⟨hz₀_b, hz₀_r⟩, hz₀_eq⟩ := hpl
          obtain ⟨Φ_s, C_s, O_X, hOX_o, hX_OX, hΦs_out, hΦs_Z, hΦs_OX, hΦsp, hFrs, _, hCos, hCos_pt,
              hHits, hGens, hsis, hgs, hsgns⟩ :=
            p1bStep3_slide_plane_avoiding_balls P.orient C_k surf T6.openW T6.smooth T6.injective T6.regular hr2_sub_W
              Fin.elim0 zero_lt_one (fun q => Fin.elim0 q) (fun q => Fin.elim0 q)
              hz₀_b (hz_props (x_t idx)).1.1 hz₀_r (hz_props (x_t idx)).1.2
              (fun q => Fin.elim0 q) (fun q => Fin.elim0 q)
              T6.openV (image_mono hr2_sub_W) hO_open hO_bdy hO_Z hK_Z
              hXf_fin hZ_disj_pl (hz₀_eq.symm ▸ hx₀_eq ▸ ⟨mem_range_self _, hC_idx_S⟩)
              (hz₀_eq.symm ▸ hx₀_eq ▸ Subset.rfl) (hz₀_eq.symm ▸ hp_nX) (hqtgt_eq ▸ hq_nX) hGenk
          exact ⟨Φ_s, C_s, O_X, hOX_o, hX_OX, hΦs_out, hΦs_Z, hΦs_OX,
            hz₀_eq ▸ hqtgt_eq.symm ▸ hΦsp, hFrs, hCos, hCos_pt,
            hz₀_eq ▸ hqtgt_eq.symm ▸ hHits, hGens, hsis, hgs, hz₀_eq ▸ hsgns⟩
        · have htor : ∃ p ∈ surf.sites.sites, ∃ w₀ ∈ openUnitSquare \ punctureDisk.openDisk,
              surf.sites.torusInclusion p (torusParam w₀) = x₀ := by
            rcases surf.sites.mem_surface_iff.mp hx₀_reg.1.1 with ⟨z, hz, hz_eq⟩ | ⟨p, hp, t, ht, ht_eq⟩
            · exfalso
              have hz_lt : ‖z‖ < 1 := (surf.sites.planeInclusion_mem_interior_iff (surf.sites.puncturedDisk_subset_chart hz)).mp (hz_eq ▸ hx₀_reg.1)
              have hz_rem : z ∈ surf.sites.remainingPlane (closedDisk (3 / 4)) := by
                rw [surf.sites.remainingPlane_iff]; intro q hq hm
                linarith [surf.sites.mem_puncturedPlane_iff.mp hz.2 q hq, closedDisk_mem.mp hm]
              exact hpl ⟨z, ⟨mem_ball_zero_iff.mpr hz_lt, hz_rem⟩, hz_eq⟩
            · have ht_nax : t ∉ axes :=
                (surf.sites.torusInclusion_axisCircles hp (puncturedTorus_subset_chart ht)).not.mp (ht_eq ▸ hx₀_reg.2)
              have ht_im : t ∈ torusParam '' (openUnitSquare \ punctureDisk.openDisk) := by
                rw [puncturedTorus_openUnitSquare]; exact ⟨ht, ht_nax⟩
              obtain ⟨w₀, hw₀, rfl⟩ := ht_im
              exact ⟨p, hp, w₀, hw₀, ht_eq⟩
          obtain ⟨p, hp, w₀, hw₀, hw₀_eq⟩ := htor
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
              hFr₁, _, hCo₁, hCo₁_pt, hHit₁, hdp₁, htr₁, hnt₁, hsi₁, hgerm₁, hsign₁⟩ :=
            p1bStep2_slide_torus_to_seam P.orient C_k surf T6.openW T6.smooth T6.injective T6.regular hr2_sub_W hp
              ((isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_Ioo.preimage Complex.continuous_im))
              hOpenSq_conv Subset.rfl hSeam_sq hw₀.1 hw₀.2
              T6.openV (image_mono hr2_sub_W) hO_open hO_bdy hO_Z hK_Z
              (hXf_fin.union (finite_singleton q_tgt)) (hZ_disj_tor p hp)
              (hw₀_eq.symm ▸ hx₀_eq ▸ ⟨mem_range_self _, hC_idx_S⟩)
              (hw₀_eq.symm ▸ hx₀_eq ▸ subset_union_left)
              (fun h => h.elim (hw₀_eq.symm ▸ hp_nX) (hw₀_eq.symm ▸ hpq_ne))
              hGenk.dp_open hGenk.transverse hGenk.no_triple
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
              have hw0' : T6.Φ (surf.parametrization (surf.sites.torusInclusion p (torusParam w₀))) =
                  T6.Φ (surf.parametrization (xi0 idx)) :=
                congrArg (fun x => T6.Φ (surf.parametrization x)) hw₀_eq
              rwa [hx₀_eq, ← hw0']
            · exact (hne rfl).elim
          obtain ⟨Φ₂, C₂, O_X2, hOX2_o, hX_OX2, hΦ₂_out, hΦ₂_Z, hΦ₂_OX2, hΦ₂p, hFr₂, _, hCo₂, hCo₂_pt,
              hHit₂, hGen₂, hsi₂, hgerm₂, hsign₂⟩ :=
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
            by change Φ₂ (Φ₁ _) = q_tgt; rw [← hw₀_eq, hΦ₁p, hΦ₂p, hqtgt_eq],
            by rw [hFr₂, hFr₁, ← image_comp]; rfl,
            by rw [hCo₂, hCo₁, ← image_comp]; rfl,
            fun u => by change discCoreMap4D C₂.disc u = Φ₂ (Φ₁ (discCoreMap4D C_k.disc u)); rw [hCo₂_pt u, hCo₁_pt u],
            ?_, hGen₂, hsi₂.trans hsi₁, hgerm₂.trans hgerm₁, fun u₀ hu₀ hCu₀ => ?_⟩
          · rw [hHit₂, hHit₁, ← hqtgt_eq, ← hw₀_eq]; ext y; simp only [mem_union, Set.mem_sdiff, mem_singleton_iff]
            constructor
            · rintro (⟨(⟨hy, hnp⟩ | rfl), hnm⟩ | rfl)
              · exact Or.inl ⟨hy, hnp⟩
              · exact (hnm rfl).elim
              · exact Or.inr rfl
            · rintro (⟨hy, hnp⟩ | rfl)
              · refine Or.inl ⟨Or.inl ⟨hy, hnp⟩, fun h => hmid_nX1 (Or.inl (by
                  change mid_pt ∈ (range C_k.disc.core ∩ T6.Φ '' surf.image) \ {C_k.disc.core (y_hit idx)}
                  have hw0' : T6.Φ (surf.parametrization (surf.sites.torusInclusion p (torusParam w₀))) =
                      T6.Φ (surf.parametrization (xi0 idx)) :=
                    congrArg (fun x => T6.Φ (surf.parametrization x)) hw₀_eq
                  dsimp only [mid_pt]; rw [hx₀_eq, ← hw0', ← h]; exact ⟨hy, hnp⟩))⟩
              · exact Or.inr rfl
          · exact (hsign₂ u₀ hu₀ (by rw [hCo₁_pt u₀, hCu₀, ← hw₀_eq, hΦ₁p])).trans
              (hw₀_eq ▸ hsign₁ u₀ hu₀ (hw₀_eq ▸ hCu₀))
      obtain ⟨Φ_s, C_s, O_X, hOX_o, hX_OX, hΦs_out, hΦs_Z, hΦs_OX, hΦsp, hFrs, hCos, hCos_pt,
          hHits, hGens, hsis, hgs, hsgns⟩ := hStep
      have hCs_pt (u : ClosedD2) : C_s.disc.core u = Φ_s (C_k.disc.core u) := by
        rw [← discCoreMap4D_eq_core C_s.disc u, hCos_pt u.1, discCoreMap4D_eq_core C_k.disc u]
      have hCs_ev_other : ∀ u : ClosedD2, C_k.disc.core u ∈ T6.Φ '' surf.image → u ≠ y_hit idx →
          C_s.disc.core u = C_k.disc.core u ∧ discCoreMap4D C_s.disc =ᶠ[𝓝 u.1] discCoreMap4D C_k.disc := fun u hu hne => by
        have hmX : C_k.disc.core u ∈ X_forb :=
          ⟨⟨mem_range_self u, hu⟩, fun heq => hne ((hGoodk.2 (y_hit idx) hC_idx_S).2.1 u heq)⟩
        refine ⟨(hCs_pt u).trans (hΦs_OX _ (hX_OX hmX)), ?_⟩
        have hcont : Continuous (discCoreMap4D C_k.disc) :=
          C_k.disc.contMDiff_extMap.continuous.comp (continuous_euc2ProdToEuc4.comp (continuous_id.prodMk continuous_const))
        filter_upwards [(hOX_o.preimage hcont).mem_nhds (show discCoreMap4D C_k.disc u.1 ∈ O_X by
          rw [discCoreMap4D_eq_core C_k.disc u]; exact hX_OX hmX)] with z hz
        rw [hCos_pt z, hΦs_OX _ hz]
      have hSet_s : {u : ClosedD2 | C_s.disc.core u ∈ T6.Φ '' surf.image} =
          {u : ClosedD2 | C.disc.core u ∈ T6.Φ '' surf.image} := by
        rw [← hSetk]; ext u; simp only [mem_ofPred_eq]; constructor
        · intro hm
          have hmem : C_s.disc.core u ∈ range C_s.disc.core ∩ T6.Φ '' surf.image := ⟨mem_range_self u, hm⟩
          rw [hHits] at hmem; rcases hmem with ⟨⟨hxC, hxS⟩, hne⟩ | hqt
          · have hfix : Φ_s (C_s.disc.core u) = C_s.disc.core u :=
              hΦs_OX _ (hX_OX ⟨⟨hxC, hxS⟩, hx₀_eq ▸ hne⟩)
            have heq : C_k.disc.core u = C_s.disc.core u := Φ_s.injective ((hCs_pt u).symm.trans hfix.symm)
            rwa [heq]
          · have heq : C_k.disc.core u = T6.Φ (surf.parametrization x₀) :=
              Φ_s.injective ((hCs_pt u).symm.trans (hqt.trans hΦsp.symm))
            rw [heq, ← hx₀_eq]; exact hC_idx_S
        · intro hm
          by_cases hu : u = y_hit idx
          · rw [hu, hCs_pt, hx₀_eq, hΦsp]; exact hF_core_sub_S (mem_range_self _)
          · rwa [(hCs_ev_other u hm hu).1]
      have hGood_s : P1BStep2GoodSurfaceHits P.orient C_s surf T6.Φ := by
        refine ⟨hSet_s ▸ hGood.1, fun u hu => ?_⟩
        have hu_k : C_k.disc.core u ∈ T6.Φ '' surf.image :=
          show u ∈ {v : ClosedD2 | C_k.disc.core v ∈ T6.Φ '' surf.image} by rw [hSetk, ← hSet_s]; exact hu
        by_cases hiu : u = y_hit idx
        · subst hiu
          obtain ⟨huo, hu_uniq, xi, hxi_reg, hxi_eq, hxi_sign⟩ := hGoodk.2 (y_hit idx) hC_idx_S
          have hxi_eq0 : xi = x₀ := surf.embeddingOn_parametrization.injOn hxi_reg.1.1 hx₀_reg.1.1
            (T6.injective (hr2_sub_W (mem_image_of_mem _ hxi_reg.1.1)) (hr2_sub_W (mem_image_of_mem _ hx₀_reg.1.1))
              (hxi_eq.trans hx₀_eq))
          refine ⟨huo, fun v hv => hu_uniq v (Φ_s.injective ((hCs_pt v).symm.trans (hv.trans (hCs_pt _)))),
            surf.sites.planeInclusion z_tgt, ft03b2b_plane_mem_regInt surf (hz_props _).1.1 (hz_props _).1.2,
            hqtgt_eq.symm.trans (hΦsp.symm.trans ((congrArg Φ_s hx₀_eq.symm).trans (hCs_pt _).symm)), ?_⟩
          rw [hsgns (y_hit idx).1 (y_hit idx).2 ((discCoreMap4D_eq_core C_k.disc _).trans hx₀_eq), ← hxi_eq0]
          exact hxi_sign
        · obtain ⟨huo, hu_uniq, xi, hxi_reg, hxi_eq, hxi_sign⟩ := hGoodk.2 u hu_k
          have hev := hCs_ev_other u hu_k hiu
          refine ⟨huo, fun v hv => hu_uniq v (Φ_s.injective ((hCs_pt v).symm.trans (hv.trans (hCs_pt u)))),
            xi, hxi_reg, hxi_eq.trans hev.1.symm, ?_⟩
          rwa [ft03b2b_surfSign_congr_nhds P.orient surf T6.Φ hev.2]
      refine ⟨Φ_k.trans Φ_s, C_s,
        fun x hx => by change Φ_s (Φ_k x) = x; rw [hΦk_out x hx, hΦs_out x hx],
        fun x hx => by change Φ_s (Φ_k x) = x; rw [hΦk_Z x hx, hΦs_Z x hx],
        by rw [hFrs, hFrk, ← image_comp]; rfl,
        by rw [hCos, hCok, ← image_comp]; rfl,
        fun u => by change discCoreMap4D C_s.disc u = Φ_s (Φ_k (discCoreMap4D C.disc u)); rw [hCos_pt u, hCok_pt u],
        hGens, hsis.trans hsik, hgs.trans hgk, hGood_s, hSet_s, fun i hi => ?_, fun i hi => ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
        · have hne : y_hit i ≠ y_hit idx := fun h => (Nat.ne_of_lt hlt) (congrArg Fin.val (hyhit_inj h))
          have hi_k : C_k.disc.core (y_hit i) ∈ T6.Φ '' surf.image := by
            rw [(hDonek i hlt).1]; exact hF_core_sub_S (mem_range_self _)
          have hev := hCs_ev_other (y_hit i) hi_k hne
          refine ⟨hev.1.trans (hDonek i hlt).1, ?_⟩
          exact (ft03b2b_surfSign_congr_nhds P.orient surf T6.Φ hev.2).trans (hDonek i hlt).2
        · have hie : i = idx := Fin.ext heq; subst hie
          refine ⟨(hCs_pt _).trans (hx₀_eq.symm ▸ hΦsp), ?_⟩
          have h1 := hsgns (y_hit idx).1 (y_hit idx).2 ((discCoreMap4D_eq_core C_k.disc _).trans hx₀_eq)
          exact h1.trans (ft03b2b_surfSign_congr_nhds P.orient surf T6.Φ (hRemk idx le_rfl).2)
      · have hne : y_hit i ≠ y_hit idx := fun h => by
          have := congrArg Fin.val (hyhit_inj h); dsimp [idx] at this; omega
        have hi_k : C_k.disc.core (y_hit i) ∈ T6.Φ '' surf.image := by
          rw [(hRemk i (Nat.le_of_succ_le hi)).1]; exact hyhit_mem i
        have hev := hCs_ev_other (y_hit i) hi_k hne
        exact ⟨hev.1.trans (hRemk i (Nat.le_of_succ_le hi)).1,
          hev.2.trans (hRemk i (Nat.le_of_succ_le hi)).2⟩
  obtain ⟨Φ_sl, C_sl, hΦsl_out, hΦsl_Z, hFrsl, hCosl, _hCosl_pt, hGensl, hsisl, hgsl, hGoodsl, hSetsl, hDonesl, _⟩ :=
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
  have hCsl_disj_Kkeep : Disjoint (range C_sl.disc.core) K_keep := by
    rw [hCosl, disjoint_left]; rintro _ ⟨y, hyC, rfl⟩ hyK
    exact disjoint_left.mp hC_disj_Kkeep hyC ((Φ_sl.injective (hΦsl_Z _ (hKkeep_Z hyK)).symm) ▸ hyK)
  -- Step 2: Translate opposite `surfaceOrientedSign4D` to opposite `manifoldTransverseSign4D` on `F_sub`!
  obtain ⟨σ_F, _hσ_pm, hσ_eq⟩ := p1bStep3_uniDrv_stage2Dual_F_patch_sign S
  have hScale : ∀ u : Euc2, discCoreMap4D F_sub u = discCoreMap4D S.F_patch (r_sub • u) := fun u => by
    change F_sub.extMap (euc2ProdToEuc4 (u, 0)) = S.F_patch.extMap (euc2ProdToEuc4 (r_sub • u, 0))
    rw [hFsub_ext]; simp [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hFsub_sgn : ∀ i : Fin n,
      manifoldTransverseSign4D P.orient (discCoreMap4D F_sub) (discCoreMap4D C_sl.disc) (x_t i).1 (y_hit i).1 =
        σ_F * p1bStep2_surfaceOrientedSign4D P.orient surf T6.Φ (discCoreMap4D C.disc) (y_hit i).1 (xi0 i) := by
    intro i
    have hEq_m : discCoreMap4D C_sl.disc (y_hit i).1 = discCoreMap4D F_sub (x_t i).1 := by
      rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact (hDonesl i i.2).1
    have hrx_o : r_sub • (x_t i).1 ∈ OpenD2 := by
      rw [OpenD2, mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hrsub_pos]
      nlinarith [mem_ball_zero_iff.mp (hxt_open i)]
    rw [manifoldTransverseSign4D_swap P.orient hEq_m,
      ft03b2b_sign_scale_right P.orient F_sub S.F_patch hrsub_pos hScale _ _ _ hEq_m,
      hσ_eq _ _ _ hrx_o (hEq_m.trans (hScale _)),
      ← hz_sub_eq (x_t i) (ball_subset_closedBall hrx_o), (hDonesl i i.2).2]
  have hCsl_transv_F : ∀ i : Fin n,
      manifoldTransverseSign4D P.orient (discCoreMap4D F_sub) (discCoreMap4D C_sl.disc) (x_t i).1 (y_hit i).1 ≠ 0 := by
    intro i
    have hEq_m : discCoreMap4D C_sl.disc (y_hit i).1 = discCoreMap4D F_sub (x_t i).1 := by
      rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact (hDonesl i i.2).1
    rw [manifoldTransverseSign4D_swap P.orient hEq_m]
    obtain ⟨_, _, xi, hxi_reg, hxi_eq, hxi_sign⟩ :=
      hGoodsl.2 (y_hit i) (by rw [(hDonesl i i.2).1]; exact hF_core_sub_S (mem_range_self _))
    have hz := (hz_props (x_t i)).1
    have hz_src := ft03b2b_rem34_sub_chart surf.sites hz.2
    have hz_s : surf.sites.planeInclusion (z_sub (x_t i)) ∈ surf.sites.surface :=
      (surf.sites.planeInclusion_mem_surface_iff hz_src).mpr
        (mem_closedUnitDisk_iff.mpr (mem_ball_zero_iff.mp hz.1).le)
    have hxi_eq_z : xi = surf.sites.planeInclusion (z_sub (x_t i)) :=
      surf.embeddingOn_parametrization.injOn hxi_reg.1.1 hz_s
        (T6.injective (hr2_sub_W (mem_image_of_mem _ hxi_reg.1.1)) (hr2_sub_W (mem_image_of_mem _ hz_s))
          (hxi_eq.trans ((hDonesl i i.2).1.trans (hz_props (x_t i)).2)))
    rw [hxi_eq_z, p1bStep2_surfaceOrientedSign4D_plane P.orient surf T6.Φ _ _ hz_src] at hxi_sign
    exact hF_transv_plane (discCoreMap4D C_sl.disc) (y_hit i).1 (x_t i).1 (hxt_open i) hEq_m hxi_sign
  have hPair_get : ∀ j : Fin m,
      y_hit ⟨2 * j.1, by omega⟩ = (ps[j.1]'(j.2)).1 ∧
      y_hit ⟨2 * j.1 + 1, by omega⟩ = (ps[j.1]'(j.2)).2 := by
    have haux : ∀ (qs : List (ClosedD2 × ClosedD2)) (j : ℕ) (hj : j < qs.length),
        (qs.flatMap fun p => [p.1, p.2])[2 * j]'(by
          have hl : (qs.flatMap fun p => [p.1, p.2]).length = 2 * qs.length := by
            induction qs with | nil => simp | cons _ t _ => simp [List.flatMap_cons]; omega
          omega) = (qs[j]'hj).1 ∧
        (qs.flatMap fun p => [p.1, p.2])[2 * j + 1]'(by
          have hl : (qs.flatMap fun p => [p.1, p.2]).length = 2 * qs.length := by
            induction qs with | nil => simp | cons _ t _ => simp [List.flatMap_cons]; omega
          omega) = (qs[j]'hj).2 := by
      intro qs; induction qs with
      | nil => intro j hj; exact (Nat.not_lt_zero _ hj).elim
      | cons hd tl ih =>
        intro j hj; cases j with
        | zero => simp [List.flatMap_cons]
        | succ j' =>
          have h := ih j' (Nat.lt_of_succ_lt_succ hj)
          simpa [List.flatMap_cons, show 2 * (j' + 1) = (2 * j') + 1 + 1 by omega] using h
    intro j; exact haux ps j.1 j.2
  have hPair_opp : ∀ j : Fin m,
      let i1 : Fin n := ⟨2 * j.1, by omega⟩
      let i2 : Fin n := ⟨2 * j.1 + 1, by omega⟩
      manifoldTransverseSign4D P.orient (discCoreMap4D F_sub) (discCoreMap4D C_sl.disc) (x_t i2).1 (y_hit i2).1 =
        - manifoldTransverseSign4D P.orient (discCoreMap4D F_sub) (discCoreMap4D C_sl.disc) (x_t i1).1 (y_hit i1).1 := by
    intro j i1 i2
    rw [hFsub_sgn i1, hFsub_sgn i2, ← mul_neg]
    congr 1
    obtain ⟨x₁, x₂, hx₁_r, hx₂_r, hC1, hC2, hopp⟩ := hps_opp (ps[j.1]'(j.2)) (List.getElem_mem j.2)
    have h1 := (hPair_get j).1; have h2 := (hPair_get j).2
    have hxi1 : xi0 i1 = x₁ := surf.embeddingOn_parametrization.injOn (hxi0_reg i1).1.1 hx₁_r.1.1
      (T6.injective (hr2_sub_W (mem_image_of_mem _ (hxi0_reg i1).1.1)) (hr2_sub_W (mem_image_of_mem _ hx₁_r.1.1))
        ((hxi0_eq i1).symm.trans ((congrArg C.disc.core h1).trans hC1)))
    have hxi2 : xi0 i2 = x₂ := surf.embeddingOn_parametrization.injOn (hxi0_reg i2).1.1 hx₂_r.1.1
      (T6.injective (hr2_sub_W (mem_image_of_mem _ (hxi0_reg i2).1.1)) (hr2_sub_W (mem_image_of_mem _ hx₂_r.1.1))
        ((hxi0_eq i2).symm.trans ((congrArg C.disc.core h2).trans hC2)))
    rw [hxi1, hxi2, h1, h2]; exact hopp
  -- Step 3: Inductively clear all `m` opposite-sign pairs preserving exact `discSelfInterSignSum`!
  have hElimPairs : ∀ k : ℕ, k ≤ m →
      ∃ D_k : SmoothCap4D b,
        D_k.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} ⊆ U_room ∧
        ((D_k.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
          (C_sl.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
        P1BStep2GenericCap P.orient D_k ∧
        discSelfInterSignSum P.orient D_k.disc = discSelfInterSignSum P.orient C_sl.disc ∧
        Disjoint (range D_k.disc.core) K_keep ∧
        P1BStep2GoodSurfaceHits P.orient D_k surf T6.Φ ∧
        {u : ClosedD2 | D_k.disc.core u ∈ T6.Φ '' surf.image} =
          {u : ClosedD2 | ∃ i : Fin n, 2 * k ≤ i.1 ∧ u = y_hit i} ∧
        (∀ i : Fin n, 2 * k ≤ i.1 →
          D_k.disc.core (y_hit i) = F_sub.core (x_t i) ∧
          manifoldTransverseSign4D P.orient (discCoreMap4D F_sub) (discCoreMap4D D_k.disc) (x_t i).1 (y_hit i).1 =
            manifoldTransverseSign4D P.orient (discCoreMap4D F_sub) (discCoreMap4D C_sl.disc) (x_t i).1 (y_hit i).1) := by
    intro k; induction k with
    | zero =>
      intro _
      refine ⟨C_sl, hCsl_open_U, EventuallyEq.rfl, hGensl, rfl, hCsl_disj_Kkeep, hGoodsl, ?_,
        fun i _ => ⟨(hDonesl i i.2).1, rfl⟩⟩
      ext u; simp only [mem_ofPred_eq, mul_zero, Nat.zero_le, true_and]
      rw [show (C_sl.disc.core u ∈ T6.Φ '' surf.image) ↔ (u ∈ {v | C_sl.disc.core v ∈ T6.Φ '' surf.image}) from Iff.rfl,
        hSetsl, hps_eq]
      constructor
      · intro hm; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm; exact ⟨⟨j, hj⟩, rfl⟩
      · rintro ⟨i, rfl⟩; exact List.getElem_mem i.2
    | succ k ih =>
      intro hkle
      obtain ⟨D_k, hDk_U, hDk_gm, hDk_gen, hDk_si, hDk_K, hDk_good, hDk_hits, hDk_rem⟩ :=
        ih (Nat.le_of_succ_le hkle)
      let j : Fin m := ⟨k, hkle⟩
      let i1 : Fin n := ⟨2 * k, by omega⟩
      let i2 : Fin n := ⟨2 * k + 1, by omega⟩
      have hi12 : i1 ≠ i2 := fun h => by have := congrArg Fin.val h; dsimp [i1, i2] at this; omega
      have hxe_nhit : ∀ u : ClosedD2, D_k.disc.core u ≠ discCoreMap4D F_sub x_end_sub := fun u hEq => by
        have hm : u ∈ {v : ClosedD2 | D_k.disc.core v ∈ T6.Φ '' surf.image} :=
          show D_k.disc.core u ∈ T6.Φ '' surf.image by
            rw [hEq, discCoreMap4D_eq_core F_sub ⟨x_end_sub, ball_subset_closedBall hxe_open⟩]
            exact hF_core_sub_S (mem_range_self _)
        rw [hDk_hits] at hm; obtain ⟨i, hi, rfl⟩ := hm
        rw [(hDk_rem i hi).1, discCoreMap4D_eq_core F_sub ⟨x_end_sub, ball_subset_closedBall hxe_open⟩] at hEq
        exact hxt_nend i (congrArg Subtype.val (hF_core_inj hEq))
      have hi1_S : D_k.disc.core (y_hit i1) ∈ T6.Φ '' surf.image :=
        show y_hit i1 ∈ {v : ClosedD2 | D_k.disc.core v ∈ T6.Φ '' surf.image} by
          rw [hDk_hits]; exact ⟨i1, le_rfl, rfl⟩
      have hi2_S : D_k.disc.core (y_hit i2) ∈ T6.Φ '' surf.image :=
        show y_hit i2 ∈ {v : ClosedD2 | D_k.disc.core v ∈ T6.Φ '' surf.image} by
          rw [hDk_hits]; exact ⟨i2, by dsimp [i2]; omega, rfl⟩
      obtain ⟨D_next, hDn_U, hDn_gm, hDn_gen, hDn_si, hDn_K, hDn_good, hDn_hits, hDn_rem⟩ :=
        p1bStep3_stage2Dual_tube_one_opposite_pair T6 dec i₁ S hrsub_pos hrsub_lt1
          F_sub x_end_sub hFsub_ext hF_inj hF_bij hF_rng hF_core_sub_S hF_off_disj
          hBall_sub_Fsub hxend_eq D_k hDk_gen hDk_good
          hUroom_o hUroom_obs hDk_U hS_U hKkeep_cpt hDk_K hCbdy_disj_S hS_disj_Kkeep hFsub_disj_Kb
          (fun h => hi12 (hyhit_inj h)) (fun h => hi12 (hxt_inj h))
          (hDk_good.2 (y_hit i1) hi1_S).1 (hDk_good.2 (y_hit i2) hi2_S).1
          (hxt_open i1) (hxt_open i2)
          (hDk_rem i1 le_rfl).1 (hDk_rem i2 (by dsimp [i2]; omega)).1
          (by rw [(hDk_rem i1 le_rfl).2]; exact hCsl_transv_F i1)
          (by rw [(hDk_rem i2 (by dsimp [i2]; omega)).2, (hDk_rem i1 le_rfl).2]; exact hPair_opp j)
          hxe_nhit
      refine ⟨D_next, hDn_U, hDn_gm.trans hDk_gm, hDn_gen, hDn_si.trans hDk_si, hDn_K, hDn_good, ?_,
        fun i hi => ?_⟩
      · rw [hDn_hits, hDk_hits]; ext u
        simp only [Set.mem_sdiff, mem_insert_iff, mem_singleton_iff, not_or, mem_ofPred_eq]
        constructor
        · rintro ⟨⟨i, hge, rfl⟩, hn1, hn2⟩
          refine ⟨i, ?_, rfl⟩
          have h1 : i.1 ≠ 2 * k := fun he => hn1 (congrArg y_hit (Fin.ext he))
          have h2 : i.1 ≠ 2 * k + 1 := fun he => hn2 (congrArg y_hit (Fin.ext he))
          omega
        · rintro ⟨i, hge, rfl⟩
          refine ⟨⟨i, by omega, rfl⟩,
            fun he => by have := congrArg Fin.val (hyhit_inj he); dsimp [i1] at this; omega,
            fun he => by have := congrArg Fin.val (hyhit_inj he); dsimp [i2] at this; omega⟩
      · have hge' : 2 * k ≤ i.1 := by omega
        have hn1 : y_hit i ≠ y_hit i1 := fun he => by have := congrArg Fin.val (hyhit_inj he); dsimp [i1] at this; omega
        have hn2 : y_hit i ≠ y_hit i2 := fun he => by have := congrArg Fin.val (hyhit_inj he); dsimp [i2] at this; omega
        have hi_S : D_k.disc.core (y_hit i) ∈ T6.Φ '' surf.image :=
          show y_hit i ∈ {v : ClosedD2 | D_k.disc.core v ∈ T6.Φ '' surf.image} by
            rw [hDk_hits]; exact ⟨i, hge', rfl⟩
        obtain ⟨hEq_i, hEv_i⟩ := hDn_rem (y_hit i) hi_S hn1 hn2
        exact ⟨hEq_i.trans (hDk_rem i hge').1,
          (p1bStep3_sign_congr_nhds_right P.orient hEv_i).trans (hDk_rem i hge').2⟩
  obtain ⟨D_fin, hDf_U, hDf_gm, hDf_gen, hDf_si, hDf_K, _, hDf_hits, _⟩ := hElimPairs m le_rfl
  refine ⟨D_fin, hDf_U, hDf_gm.trans hgsl, hDf_gen, hDf_si.trans hsisl, ?_, hDf_K⟩
  rw [disjoint_left]; rintro _ ⟨u, rfl⟩ huS
  have hm : u ∈ {v : ClosedD2 | D_fin.disc.core v ∈ T6.Φ '' surf.image} := huS
  rw [hDf_hits] at hm; obtain ⟨i, hi, _⟩ := hm; omega

end FullPairedClear

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_stage2Dual_tube_one_opposite_pair
#print axioms Poincare4DModern.Core.p1bStep3_stage2Dual_clear_r2_pairs_preserving_signSum
