import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step2_Stage1Target4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 2 — Module 4A-2e2: Complete & Sign-Preserving Stage-1 Clearing (`OAI_SwarmP1BDirect_Step2_Stage1Clear4D`)

Combines `p1bStep2_stage1_patchDisc`, `p1bStep2_stage1_patch_target`, `p1bStep2_stage1_tube_one_hit`,
and `p1bStep2_stage1_tube_pair_preserving_signSum` to prove:
1. `p1bStep2_stage1_clear_all_hits`: clears ALL finite transverse simple off-rim Stage-1 crossings of a
   generic cap `C`, keeping all modifications inside `H5.U l ∪ range (D.Q.dual l).framing`, disjoint from
   any protected compact `C_avoid` (such as foreign bodies, `collar ∪ L`, and Stages 2–6), preserving
   `dp_open`, `transverse`, `no_triple`, `dp_fin`, and collar germ!
2. `p1bStep2_stage1_clear_paired_hits_preserving_signSum`: clears ANY finite list of opposite-sign
   Stage-1 crossing pairs `(y₁, y₂)` while **EXACTLY preserving** `discSelfInterSignSum P.orient C'.disc =
   discSelfInterSignSum P.orient C.disc`!

Zero `sorry`, zero `admit`, zero custom axioms, zero anonymous instances, zero legacy imports.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Function Filter Topology Metric
open Poincare4DModern.DiffTop
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology ContDiff Manifold BigOperators

section Stage1Clear

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}

/-- Helper: local congruence of `p1bStep2_surfaceOrientedSign4D` when `α' =ᶠ[𝓝 u₀] α`. -/
lemma p1bStep2_surfaceOrientedSign4D_congr_nhds
    (S : FramedSurface) (Φ_emb : complexTwoSpace → M)
    {α α' : Euc2 → M} {u₀ : Euc2} (x_s : S.sites.ambientSurface)
    (hev : α' =ᶠ[𝓝 u₀] α) :
    p1bStep2_surfaceOrientedSign4D P.orient S Φ_emb α' u₀ x_s =
      p1bStep2_surfaceOrientedSign4D P.orient S Φ_emb α u₀ x_s := by
  unfold p1bStep2_surfaceOrientedSign4D
  split_ifs
  · exact p1bStep2_manifoldTransverseSign4D_congr_nhds P.orient hev EventuallyEq.rfl
  · exact congrArg Neg.neg (p1bStep2_manifoldTransverseSign4D_congr_nhds P.orient hev EventuallyEq.rfl)
  · rfl

/-- Helper: builds the protected neighborhood `O_bdy` and `Z_prot := O_bdy ∪ OG.obstacleWExt ∪ C_avoid`
satisfying both `hZ_disj_pl` and `hZ_disj_tor` on Stage 1 of `ER`. -/
private lemma p1bStep2_stage1_protected_room
    {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
    {l : OG.κ} (ER : P1BDirectRerootedSixLevelRim D H5 l)
    {r₁ : TowerStage .uncapped} {h₁ : r₁.Outlet → Tower}
    (hT : ER.extra.T6.tower = Tower.attach r₁ h₁)
    {b_C : FramedDiskBoundary M OG.obstacleWExt}
    (hb_disj_r1 : Disjoint (range b_C.map) (ER.extra.T6.Φ '' r₁.surface.image))
    {C_avoid : Set M} (hC_cpt : IsCompact C_avoid)
    (hC_disj_inner : Disjoint C_avoid
      (ER.extra.T6.Φ '' r₁.surface.image \
        (range ER.extra.T6.collar.collarMap ∪ ER.extra.T6.Φ '' ER.extra.T6.L ∪
          ER.extra.T6.Φ '' (r₁.surface.parametrization '' r₁.surface.sites.axisCircles)))) :
    ∃ O_bdy : Set M,
      IsOpen O_bdy ∧ range b_C.map ⊆ O_bdy ∧
      let Z_prot : Set M := O_bdy ∪ OG.obstacleWExt ∪ C_avoid
      Disjoint (closure Z_prot)
        (ER.extra.T6.Φ '' (r₁.surface.parametrization '' (r₁.surface.sites.planeInclusion ''
          (ball (0 : ℂ) ER.t_rim ∩ r₁.surface.sites.remainingPlane (closedDisk (3 / 4)))))) ∧
      ∀ p ∈ r₁.surface.sites.sites, Disjoint (closure Z_prot)
        (ER.extra.T6.Φ '' (r₁.surface.parametrization '' (r₁.surface.sites.torusInclusion p ''
          (torusParam '' (openUnitSquare \ punctureDisk.parametrize '' closedDisk (1 / 2)))))) := by
  let E := ER.extra
  let Φ_e := E.T6.Φ
  have hImg_sub_W : r₁.surface.image ⊆ E.T6.W := fun y hy =>
    E.T6.base_sub (Or.inl (by rw [hT, Tower.support, r₁.support_of_single_sheet (by simp)]; exact Or.inl hy))
  have hr1_cpt : IsCompact (Φ_e '' r₁.surface.image) :=
    r₁.surface.isCompact_image.image_of_continuousOn (E.T6.smooth.continuousOn.mono hImg_sub_W)
  have hb_cpt : IsCompact (range b_C.map) := by
    have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
    have hcl : IsClosed attachingRegion :=
      isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)
    have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp hcl.isCompact
    exact isCompact_range b_C.isEmbedding.continuous
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := hb_cpt.exists_cthickening_subset_open hr1_cpt.isClosed.isOpen_compl
    (disjoint_left.mp hb_disj_r1)
  let O_bdy : Set M := Metric.thickening δ (range b_C.map)
  have hO_open : IsOpen O_bdy := Metric.isOpen_thickening
  have hO_bdy : range b_C.map ⊆ O_bdy := Metric.self_subset_thickening hδ_pos _
  have hclO_disj_r1 : Disjoint (closure O_bdy) (Φ_e '' r₁.surface.image) :=
    disjoint_left.mpr fun x hcl hx =>
      hδ_sub ((closure_minimal (Metric.thickening_subset_cthickening δ _) isClosed_cthickening) hcl) hx
  have hclObs_disj_r1 : Disjoint (closure OG.obstacleWExt) (Φ_e '' r₁.surface.image) := by
    have h1 : Disjoint (H5.U l) (closure OG.obstacleWExt) := disjoint_left.mpr fun x hx hcl => by
      obtain ⟨y, hyU, hyO⟩ := mem_closure_iff_nhds.mp hcl (H5.U l) (IsOpen.mem_nhds (H5.U_open l) hx)
      exact H5.U_sub_ext l hyU hyO
    exact h1.symm.mono_right ((image_mono hImg_sub_W).trans E.T6.image_sub)
  have hclZ_eq : closure (O_bdy ∪ OG.obstacleWExt ∪ C_avoid) = closure O_bdy ∪ closure OG.obstacleWExt ∪ C_avoid := by
    rw [closure_union, closure_union, hC_cpt.isClosed.closure_eq]
  have hrem_sub_src : r₁.surface.sites.remainingPlane (closedDisk (3 / 4)) ⊆ r₁.surface.sites.planeChartSource := fun z hz => by
    rw [HandleSites.planeChartSource, r₁.surface.sites.remainingPlane_iff]
    intro p hp hm
    exact r₁.surface.sites.remainingPlane_iff.mp hz p hp (closedDisk_mem.mpr ((closedDisk_mem.mp hm).trans (by norm_num)))
  have hCollar_iff := ER.stage1_collar_L_iff r₁ h₁ hT
  have hSites_rim := ER.stage1_sites_in_rim r₁ h₁ hT
  refine ⟨O_bdy, hO_open, hO_bdy, ?_, fun p hp => ?_⟩
  · rw [hclZ_eq, disjoint_union_left, disjoint_union_left]
    have hPl_sub_r1 : Φ_e '' (r₁.surface.parametrization '' (r₁.surface.sites.planeInclusion ''
        (ball (0 : ℂ) ER.t_rim ∩ r₁.surface.sites.remainingPlane (closedDisk (3 / 4))))) ⊆ Φ_e '' r₁.surface.image := by
      rintro _ ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
      exact mem_image_of_mem Φ_e (mem_image_of_mem _ ((r₁.surface.sites.planeInclusion_mem_surface_iff (hrem_sub_src hz.2)).mpr
        (mem_closedUnitDisk_iff.mpr ((mem_ball_zero_iff.mp hz.1).le.trans ER.ht_rim_lt.le))))
    refine ⟨⟨hclO_disj_r1.mono_right hPl_sub_r1, hclObs_disj_r1.mono_right hPl_sub_r1⟩, ?_⟩
    refine hC_disj_inner.mono_right ?_
    rintro _ ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
    have hsrc := hrem_sub_src hz.2
    have hsurf : r₁.surface.sites.planeInclusion z ∈ r₁.surface.sites.surface :=
      (r₁.surface.sites.planeInclusion_mem_surface_iff hsrc).mpr
        (mem_closedUnitDisk_iff.mpr ((mem_ball_zero_iff.mp hz.1).le.trans ER.ht_rim_lt.le))
    refine ⟨mem_image_of_mem Φ_e (mem_image_of_mem _ hsurf), ?_⟩
    rintro (hcolL | ⟨_, ⟨x, hxAx, rfl⟩, hEq⟩)
    · obtain ⟨z', hz', hz'_ge, hEqz⟩ := (hCollar_iff _ hsurf).mp hcolL
      have hzEq := r₁.surface.sites.diffeoOn_planeInclusion.injOn hsrc
        (r₁.surface.sites.puncturedDisk_subset_chart hz') hEqz
      subst hzEq; linarith [mem_ball_zero_iff.mp hz.1]
    · have h1 := E.T6.injective (hImg_sub_W (mem_image_of_mem _ (r₁.surface.sites.axisCircles_subset_interior hxAx).1))
        (hImg_sub_W (mem_image_of_mem _ hsurf)) hEq
      have h2 := r₁.surface.embeddingOn_parametrization.injOn (r₁.surface.sites.axisCircles_subset_interior hxAx).1 hsurf h1
      exact r₁.surface.sites.planeInclusion_not_mem_axisCircles hsrc (h2 ▸ hxAx)
  · rw [hclZ_eq, disjoint_union_left, disjoint_union_left]
    have hDfree_src : ∀ w ∈ openUnitSquare \ punctureDisk.parametrize '' closedDisk (1 / 2),
        torusParam w ∈ torusChartSource := fun w hw ⟨q, hq, hEq⟩ =>
      hw.2 ⟨q, hq, torusParam_eq_of_interior (openUnitSquare_subset (punctureDisk_mem_openUnitSquare ((closedDisk_mem.mp hq).trans (by norm_num)))) hw.1 hEq⟩
    have hTor_sub_r1 : Φ_e '' (r₁.surface.parametrization '' (r₁.surface.sites.torusInclusion p ''
        (torusParam '' (openUnitSquare \ punctureDisk.parametrize '' closedDisk (1 / 2))))) ⊆ Φ_e '' r₁.surface.image := by
      rintro _ ⟨_, ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩, rfl⟩
      exact mem_image_of_mem Φ_e (mem_image_of_mem _ (r₁.surface.sites.torusInclusion_mem_surface hp (hDfree_src w hw)))
    refine ⟨⟨hclO_disj_r1.mono_right hTor_sub_r1, hclObs_disj_r1.mono_right hTor_sub_r1⟩, ?_⟩
    refine hC_disj_inner.mono_right ?_
    rintro _ ⟨_, ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    have hsrc := hDfree_src w hw
    have hsurf := r₁.surface.sites.torusInclusion_mem_surface hp hsrc
    refine ⟨mem_image_of_mem Φ_e (mem_image_of_mem _ hsurf), ?_⟩
    rintro (hcolL | ⟨_, ⟨x, hxAx, rfl⟩, hEq⟩)
    · obtain ⟨z', hz', hz'_ge, hEqz⟩ := (hCollar_iff _ hsurf).mp hcolL
      obtain ⟨u, hu_s, hu_pl, _⟩ := r₁.surface.sites.exists_seam_coordinates hp
        (r₁.surface.sites.puncturedDisk_subset_chart hz') hsrc hEqz.symm
      have hlt : ‖z'‖ < ER.t_rim := hSites_rim p hp z' (hu_pl ▸ ScaledDisk.mem_image_iff.mpr
        (closedDisk_mem.mpr (by rw [ScaledDisk.op_parametrize]; exact (openSeamAnnulus_closedSeamAnnulus hu_s).2)))
      linarith
    · have h1 := E.T6.injective (hImg_sub_W (mem_image_of_mem _ (r₁.surface.sites.axisCircles_subset_interior hxAx).1))
        (hImg_sub_W (mem_image_of_mem _ hsurf)) hEq
      have h2 := r₁.surface.embeddingOn_parametrization.injOn (r₁.surface.sites.axisCircles_subset_interior hxAx).1 hsurf h1
      have hAx : torusParam w ∈ axes := (r₁.surface.sites.torusInclusion_axisCircles hp hsrc).mp (h2 ▸ hxAx)
      have hAv := torusParam_avoids_axes hw.1
      rcases hAx with h1 | h2 <;> [exact hAv.1 h1; exact hAv.2 h2]

omit [MetricSpace M] [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- Helper: pick a fresh point `u₁ ∈ ball u_c ρ` whose image under an injective map misses any finite set `X`. -/
private lemma p1bStep2_exists_fresh_in_ball {u_c : Euc2} {ρ : ℝ} (hρ : 0 < ρ)
    {f : Euc2 → M} (hf_inj : InjOn f (ball u_c ρ)) {X : Set M} (hX : X.Finite) :
    ∃ u₁ ∈ ball u_c ρ, f u₁ ∉ X := by
  let S_line : Set Euc2 := (fun t : ℝ => u_c + t • WithLp.toLp 2 ![(1 : ℝ), 0]) '' Ioo 0 ρ
  have hS_sub : S_line ⊆ ball u_c ρ := by
    rintro _ ⟨t, ht, rfl⟩
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le]
    have hn : ‖(WithLp.toLp 2 ![(1 : ℝ), 0] : Euc2)‖ = 1 := by
      rw [EuclideanSpace.norm_eq]; simp [Fin.sum_univ_two]
    rw [hn, mul_one]; exact ht.2
  have hS_inf : S_line.Infinite := by
    refine (Set.Ioo_infinite hρ).image fun t₁ _ t₂ _ hEq => ?_
    have h1 := congrArg (fun v : Euc2 => v 0) (add_left_cancel hEq)
    simpa using h1
  have hBad_fin : (S_line ∩ f ⁻¹' X).Finite :=
    Set.Finite.of_finite_image (hX.subset (by rintro _ ⟨u, hu, rfl⟩; exact hu.2))
      ((hf_inj.mono hS_sub).mono inter_subset_left)
  obtain ⟨u₁, hu₁S, hu₁Bad⟩ := (hS_inf.sdiff hBad_fin).nonempty
  exact ⟨u₁, hS_sub hu₁S, fun h => hu₁Bad ⟨hu₁S, h⟩⟩

/-- Helper: if a diffeomorphism `Φ` fixes an open set `O` containing `y = C.disc.core u`, then
`Φ ∘ discCoreMap4D C.disc =ᶠ[𝓝 u.1] discCoreMap4D C.disc`. -/
private lemma p1bStep2_diffeo_comp_ev_eq_of_open_fix
    {b_C : FramedDiskBoundary M OG.obstacleWExt} (C : SmoothCap4D b_C)
    (Φ : SmoothDiffeo4D M) {O : Set M} (hO_open : IsOpen O) (hΦ_O : ∀ x ∈ O, Φ x = x)
    {u : ClosedD2} (huO : C.disc.core u ∈ O) :
    (fun z => Φ (discCoreMap4D C.disc z)) =ᶠ[𝓝 u.1] discCoreMap4D C.disc := by
  have hcont : Continuous (discCoreMap4D C.disc) :=
    C.disc.contMDiff_extMap.continuous.comp (continuous_euc2ProdToEuc4.comp (continuous_id.prodMk continuous_const))
  have hmem : discCoreMap4D C.disc u.1 ∈ O := by rw [discCoreMap4D_eq_core C.disc u]; exact huO
  exact Filter.eventually_of_mem ((hO_open.preimage hcont).mem_nhds hmem) fun z hz => hΦ_O _ hz

set_option maxHeartbeats 2400000 in
/-- **Complete Stage-1 Hit Clearing (`p1bStep2_stage1_clear_all_hits`)**:
Clears ALL finite transverse simple off-rim Stage-1 hits of a generic cap `C` into `D.Q.dual l`,
staying inside `H5.U l ∪ range (D.Q.dual l).framing`, fixing `C_avoid` and collar germ, and preserving
all generic cap invariants (`dp_open`, `transverse`, `no_triple`, `dp_fin`)! -/
theorem p1bStep2_stage1_clear_all_hits
    {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
    {l : OG.κ} (ER : P1BDirectRerootedSixLevelRim D H5 l)
    {r₁ : TowerStage .uncapped} {h₁ : r₁.Outlet → Tower}
    (hT : ER.extra.T6.tower = Tower.attach r₁ h₁)
    {b_C : FramedDiskBoundary M OG.obstacleWExt} (C : SmoothCap4D b_C)
    (hC_dp_open : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D C.disc u = discCoreMap4D C.disc v → ‖u‖ < 1 ∧ ‖v‖ < 1)
    (hC_tr : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D C.disc u = discCoreMap4D C.disc v →
      IsManifoldTransverseAt 4 (discCoreMap4D C.disc) (discCoreMap4D C.disc) u v)
    (hC_nt : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
      discCoreMap4D C.disc u = discCoreMap4D C.disc v →
      discCoreMap4D C.disc u = discCoreMap4D C.disc w → u = v ∨ u = w ∨ v = w)
    (hC_dp_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C.disc.core p.1 = C.disc.core p.2}.Finite)
    (hHits_fin : {u : ClosedD2 | C.disc.core u ∈ ER.extra.T6.Φ '' r₁.surface.image}.Finite)
    (hHits_good : ∀ u : ClosedD2, C.disc.core u ∈ ER.extra.T6.Φ '' r₁.surface.image →
      u.1 ∈ OpenD2 ∧ (∀ v : ClosedD2, C.disc.core v = C.disc.core u → v = u) ∧
      ∃ x ∈ r₁.surface.sites.regularInterior,
        ER.extra.T6.Φ (r₁.surface.parametrization x) = C.disc.core u ∧
        C.disc.core u ∉ range ER.extra.T6.collar.collarMap ∪ ER.extra.T6.Φ '' ER.extra.T6.L ∧
        p1bStep2_surfaceOrientedSign4D P.orient r₁.surface ER.extra.T6.Φ (discCoreMap4D C.disc) u.1 x ≠ 0)
    {C_avoid : Set M} (hC_cpt : IsCompact C_avoid)
    (hC_disj_dual : Disjoint (range (D.Q.dual l).framing) C_avoid)
    (hC_disj_inner : Disjoint C_avoid
      (ER.extra.T6.Φ '' r₁.surface.image \
        (range ER.extra.T6.collar.collarMap ∪ ER.extra.T6.Φ '' ER.extra.T6.L ∪
          ER.extra.T6.Φ '' (r₁.surface.parametrization '' r₁.surface.sites.axisCircles))))
    (hb_disj_r1 : Disjoint (range b_C.map) (ER.extra.T6.Φ '' r₁.surface.image))
    (hb_disj_dual : Disjoint (range (D.Q.dual l).framing) (range b_C.map)) :
    ∃ C' : SmoothCap4D b_C,
      ((C'.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
        (C.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
      range C'.disc.framing ⊆ range C.disc.framing ∪ (H5.U l ∪ range (D.Q.dual l).framing) ∧
      Disjoint (range C'.disc.framing \ range C.disc.framing) C_avoid ∧
      Disjoint (range C'.disc.core) (ER.extra.T6.Φ '' r₁.surface.image) ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
        discCoreMap4D C'.disc u = discCoreMap4D C'.disc v → ‖u‖ < 1 ∧ ‖v‖ < 1) ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
        discCoreMap4D C'.disc u = discCoreMap4D C'.disc v →
        IsManifoldTransverseAt 4 (discCoreMap4D C'.disc) (discCoreMap4D C'.disc) u v) ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
        discCoreMap4D C'.disc u = discCoreMap4D C'.disc v →
        discCoreMap4D C'.disc u = discCoreMap4D C'.disc w → u = v ∨ u = w ∨ v = w) ∧
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C'.disc.core p.1 = C'.disc.core p.2}.Finite := by
  classical
  let E := ER.extra
  let Φ_e := E.T6.Φ
  -- Construct Stage-1 flat patch `F`, target ball `T`, and protected room `O_bdy` ONCE!
  obtain ⟨r_v, b_F, F, hrv_pos, hrv_le1, _, hF_core, hF_ext, hF_bij, hF_inj, _, hF_dual, hF_core_r1, hF_base⟩ :=
    p1bStep2_stage1_patchDisc E hT
  obtain ⟨T⟩ := p1bStep2_stage1_patch_target ER hT F hF_bij hF_inj hF_dual hF_core_r1 hF_base
  obtain ⟨O_bdy, hO_open, hO_bdy, hZ_disj_pl, hZ_disj_tor⟩ :=
    p1bStep2_stage1_protected_room ER hT hb_disj_r1 hC_cpt hC_disj_inner
  let Z_prot : Set M := O_bdy ∪ OG.obstacleWExt ∪ C_avoid
  have hImg_sub_W : Φ_e '' r₁.surface.image ⊆ Φ_e '' E.T6.W := image_mono fun y hy =>
    E.T6.base_sub (Or.inl (by rw [hT, Tower.support, r₁.support_of_single_sheet (by simp)]; exact Or.inl hy))
  -- Induction on `n := hHits_fin.toFinset.card`!
  suffices hInd : ∀ (n : ℕ) (C : SmoothCap4D b_C),
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v → discCoreMap4D C.disc u = discCoreMap4D C.disc v → ‖u‖ < 1 ∧ ‖v‖ < 1) →
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v → discCoreMap4D C.disc u = discCoreMap4D C.disc v →
        IsManifoldTransverseAt 4 (discCoreMap4D C.disc) (discCoreMap4D C.disc) u v) →
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
        discCoreMap4D C.disc u = discCoreMap4D C.disc v → discCoreMap4D C.disc u = discCoreMap4D C.disc w → u = v ∨ u = w ∨ v = w) →
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C.disc.core p.1 = C.disc.core p.2}.Finite →
      ∀ (hfin : {u : ClosedD2 | C.disc.core u ∈ Φ_e '' r₁.surface.image}.Finite),
      hfin.toFinset.card = n →
      (∀ u : ClosedD2, C.disc.core u ∈ Φ_e '' r₁.surface.image →
        u.1 ∈ OpenD2 ∧ (∀ v : ClosedD2, C.disc.core v = C.disc.core u → v = u) ∧
        ∃ x ∈ r₁.surface.sites.regularInterior,
          Φ_e (r₁.surface.parametrization x) = C.disc.core u ∧
          C.disc.core u ∉ range E.T6.collar.collarMap ∪ Φ_e '' E.T6.L ∧
          p1bStep2_surfaceOrientedSign4D P.orient r₁.surface Φ_e (discCoreMap4D C.disc) u.1 x ≠ 0) →
      ∃ C' : SmoothCap4D b_C,
        ((C'.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle] (C.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
        range C'.disc.framing ⊆ range C.disc.framing ∪ (H5.U l ∪ range (D.Q.dual l).framing) ∧
        Disjoint (range C'.disc.framing \ range C.disc.framing) C_avoid ∧
        Disjoint (range C'.disc.core) (Φ_e '' r₁.surface.image) ∧
        (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v → discCoreMap4D C'.disc u = discCoreMap4D C'.disc v → ‖u‖ < 1 ∧ ‖v‖ < 1) ∧
        (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v → discCoreMap4D C'.disc u = discCoreMap4D C'.disc v →
          IsManifoldTransverseAt 4 (discCoreMap4D C'.disc) (discCoreMap4D C'.disc) u v) ∧
        (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
          discCoreMap4D C'.disc u = discCoreMap4D C'.disc v → discCoreMap4D C'.disc u = discCoreMap4D C'.disc w → u = v ∨ u = w ∨ v = w) ∧
        {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C'.disc.core p.1 = C'.disc.core p.2}.Finite by
    exact hInd hHits_fin.toFinset.card C hC_dp_open hC_tr hC_nt hC_dp_fin hHits_fin rfl hHits_good
  intro n; induction n with
  | zero =>
    intro C hdp htr hnt hdpf hfin hcard _
    have hempty : {u : ClosedD2 | C.disc.core u ∈ Φ_e '' r₁.surface.image} = ∅ := by
      ext u; simp only [mem_empty_iff_false, iff_false]
      intro hu; have := Finset.card_eq_zero.mp hcard
      exact Finset.notMem_empty u (this ▸ hfin.mem_toFinset.mpr hu)
    exact ⟨C, EventuallyEq.rfl, subset_union_left, by simp,
      disjoint_left.mpr fun y hy hu => by obtain ⟨u, rfl⟩ := hy; have : u ∈ (∅ : Set ClosedD2) := hempty ▸ hu; exact this,
      hdp, htr, hnt, hdpf⟩
  | succ n ih =>
    intro C hdp htr hnt hdpf hfin hcard hgood
    have hne : hfin.toFinset.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨y₀, hy₀_fs⟩ := hne
    have hy₀_hit : C.disc.core y₀ ∈ Φ_e '' r₁.surface.image := hfin.mem_toFinset.mp hy₀_fs
    obtain ⟨hy₀_open, hy₀_uniq, x₀, hx₀_reg, hx₀_eq, hx₀_rim, hx₀_sign⟩ := hgood y₀ hy₀_hit
    -- Pick fresh `u₁ ∈ ball T.u_c T.ρ` avoiding all current Stage-1 hits!
    let X_all : Set M := range C.disc.core ∩ Φ_e '' r₁.surface.image
    have hXall_fin : X_all.Finite := (hfin.image C.disc.core).subset (by rintro _ ⟨⟨u, rfl⟩, hu⟩; exact ⟨u, hu, rfl⟩)
    obtain ⟨u₁, hu₁_ball, hu₁_fresh⟩ := p1bStep2_exists_fresh_in_ball T.hρ_pos
      (fun a ha b hb hEq => T.hpts_inj ha hb ((T.htoF_eq a ha).symm.trans (hEq.trans (T.htoF_eq b hb)))) hXall_fin
    let X_forbid : Set M := X_all \ {C.disc.core y₀}
    -- Step 1: Slide `y₀` into `u₁`!
    obtain ⟨Φ, C₁, O_X, hOX_o, hX_OX, _, hΦ_Z, hΦ_OX, hΦp, hFr₁_eq, hFr₁_sub, _, hCo₁_pt, hHit₁,
        hdp₁, htr₁, hnt₁, _, hgerm₁, hsign₁⟩ :=
      T.slide_to_target C hx₀_reg (show Φ_e (r₁.surface.parametrization x₀) ∉ _ by rw [hx₀_eq]; exact hx₀_rim)
        hu₁_ball E.T6.openV hImg_sub_W hO_open hO_bdy
        (subset_union_left.trans subset_union_left) (subset_union_right.trans subset_union_left)
        (hXall_fin.subset sdiff_subset) hZ_disj_pl hZ_disj_tor
        ⟨⟨y₀, hx₀_eq.symm⟩, show Φ_e (r₁.surface.parametrization x₀) ∈ _ by rw [hx₀_eq]; exact hy₀_hit⟩
        (show (range C.disc.core ∩ Φ_e '' r₁.surface.image) \ {Φ_e (r₁.surface.parametrization x₀)} ⊆ X_forbid by rw [hx₀_eq])
        (show Φ_e (r₁.surface.parametrization x₀) ∉ X_forbid by rw [hx₀_eq]; exact fun h => h.2 rfl)
        (fun h => hu₁_fresh h.1) hdp htr hnt
    have hC₁_core (u : ClosedD2) : C₁.disc.core u = Φ (C.disc.core u) := by
      rw [← discCoreMap4D_eq_core C₁.disc u, hCo₁_pt u.1, discCoreMap4D_eq_core C.disc u]
    have hC₁_y₀ : C₁.disc.core y₀ = F.core (T.toF u₁) := by rw [hC₁_core y₀, ← hx₀_eq, hΦp]
    have hC₁_dpf : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C₁.disc.core p.1 = C₁.disc.core p.2}.Finite :=
      hdpf.subset fun p ⟨hne, hEq⟩ => ⟨hne, Φ.injective ((hC₁_core p.1).symm.trans (hEq.trans (hC₁_core p.2)))⟩
    have hC₁_other (u : ClosedD2) (hu : C.disc.core u ∈ Φ_e '' r₁.surface.image) (hne : u ≠ y₀) :
        C₁.disc.core u = C.disc.core u ∧ discCoreMap4D C₁.disc =ᶠ[𝓝 u.1] discCoreMap4D C.disc := by
      have huX : C.disc.core u ∈ X_forbid := ⟨⟨mem_range_self u, hu⟩, fun h => hne (hy₀_uniq u h)⟩
      refine ⟨(hC₁_core u).trans (hΦ_OX _ (hX_OX huX)), ?_⟩
      exact (Filter.EventuallyEq.of_eq (funext hCo₁_pt)).trans
        (p1bStep2_diffeo_comp_ev_eq_of_open_fix C Φ hOX_o hΦ_OX (hX_OX huX))
    have hC₁_hits_eq : {u : ClosedD2 | C₁.disc.core u ∈ Φ_e '' r₁.surface.image} =
        {u : ClosedD2 | C.disc.core u ∈ Φ_e '' r₁.surface.image} := by
      ext u; simp only [Set.mem_ofPred_eq]
      constructor
      · intro hu
        have hm : C₁.disc.core u ∈ (X_all \ {C.disc.core y₀}) ∪ {F.core (T.toF u₁)} := by
          have hH := hHit₁; change range C₁.disc.core ∩ Φ_e '' r₁.surface.image =
            (X_all \ {Φ_e (r₁.surface.parametrization x₀)}) ∪ {F.core (T.toF u₁)} at hH
          rw [hx₀_eq] at hH; rw [← hH]; exact ⟨mem_range_self u, hu⟩
        rcases hm with hX | hq
        · have hEq : C.disc.core u = C₁.disc.core u :=
            Φ.injective ((hC₁_core u).symm.trans (hΦ_OX _ (hX_OX hX)).symm)
          exact hEq.symm ▸ hX.1.2
        · have hEq : C.disc.core u = C.disc.core y₀ :=
            Φ.injective ((hC₁_core u).symm.trans (hq.trans (hC₁_y₀.symm.trans (hC₁_core y₀))))
          exact hEq.symm ▸ hy₀_hit
      · intro hu
        by_cases hne : u = y₀
        · rw [hne, hC₁_y₀]; exact hF_core_r1 (mem_range_self _)
        · rw [(hC₁_other u hu hne).1]; exact hu
    have hC₁_disjC : Disjoint (range C₁.disc.framing \ range C.disc.framing) C_avoid := by
      rw [disjoint_left]; rintro y ⟨hy1, hnotC⟩ hyCA
      rw [hFr₁_eq] at hy1; obtain ⟨z, hzC, hzEq⟩ := hy1
      have hfix : Φ y = y := hΦ_Z y (Or.inr hyCA)
      exact hnotC ((Φ.injective (hzEq.trans hfix.symm)) ▸ hzC)
    have hC₁_signF : manifoldTransverseSign4D P.orient (discCoreMap4D C₁.disc) (discCoreMap4D F) y₀.1 (T.toF u₁).1 ≠ 0 := by
      have hEq_y₀ : discCoreMap4D C₁.disc y₀.1 = F.core (T.toF u₁) := by rw [discCoreMap4D_eq_core C₁.disc y₀]; exact hC₁_y₀
      have hEq_pair : discCoreMap4D C₁.disc y₀.1 = discCoreMap4D F (T.toF u₁).1 := by
        rw [discCoreMap4D_eq_core C₁.disc y₀, discCoreMap4D_eq_core F (T.toF u₁)]; exact hC₁_y₀
      have hsw := manifoldTransverseSign4D_swap P.orient hEq_pair
      rw [← hsw, T.hSign u₁ hu₁_ball (discCoreMap4D C₁.disc) y₀.1 hEq_y₀,
        hsign₁ y₀.1 y₀.2 (by rw [discCoreMap4D_eq_core C.disc y₀]; exact hx₀_eq.symm)]
      exact mul_ne_zero (by rcases T.hε_pm with h | h <;> simp [h]) hx₀_sign
    have hC₁_y₀_uniq : ∀ u : ClosedD2, C₁.disc.core u = F.core (T.toF u₁) → u = y₀ := fun u hu =>
      hy₀_uniq u (Φ.injective ((hC₁_core u).symm.trans (hu.trans (hC₁_y₀.symm.trans (hC₁_core y₀)))))
    -- Step 2: Tube `(y₀, T.toF u₁)` off Stage 1 into `D.Q.dual l`!
    obtain ⟨C₂, hgerm₂, hFr₂_sub, hC₂_disjC, hC₂_base, hC₂_r1, hdp₂, htr₂, hnt₂, hdpf₂, hC₂_ev⟩ :=
      p1bStep2_stage1_tube_one_hit E hT F hrv_pos hrv_le1 hF_core hF_ext hF_bij hF_inj hF_dual hF_core_r1 hF_base
        C₁ hdp₁ htr₁ hnt₁ hC₁_dpf hfin (hC₁_hits_eq ▸ Subset.rfl) hy₀_open (T.htoF_open u₁ hu₁_ball)
        hC₁_y₀ hC₁_signF hC₁_y₀_uniq hC_cpt hC_disj_dual hb_disj_dual
    have hfin₂ : {u : ClosedD2 | C₂.disc.core u ∈ Φ_e '' r₁.surface.image}.Finite := by
      rw [hC₂_r1, hC₁_hits_eq]; exact hfin.subset sdiff_subset
    have hcard₂ : hfin₂.toFinset.card = n := by
      have hEqfs : hfin₂.toFinset = hfin.toFinset.erase y₀ := by
        ext u; simp only [Set.Finite.mem_toFinset, Finset.mem_erase, Set.mem_ofPred_eq]
        rw [show (C₂.disc.core u ∈ Φ_e '' r₁.surface.image) ↔ u ∈ {v | C.disc.core v ∈ Φ_e '' r₁.surface.image} \ {y₀} by
          have := Set.ext_iff.mp (hC₂_r1.trans (congrArg (· \ {y₀}) hC₁_hits_eq)) u; exact this]
        simp [and_comm]
      rw [hEqfs, Finset.card_erase_of_mem hy₀_fs, hcard]; omega
    have hgood₂ : ∀ u : ClosedD2, C₂.disc.core u ∈ Φ_e '' r₁.surface.image →
        u.1 ∈ OpenD2 ∧ (∀ v : ClosedD2, C₂.disc.core v = C₂.disc.core u → v = u) ∧
        ∃ x ∈ r₁.surface.sites.regularInterior,
          Φ_e (r₁.surface.parametrization x) = C₂.disc.core u ∧
          C₂.disc.core u ∉ range E.T6.collar.collarMap ∪ Φ_e '' E.T6.L ∧
          p1bStep2_surfaceOrientedSign4D P.orient r₁.surface Φ_e (discCoreMap4D C₂.disc) u.1 x ≠ 0 := by
      intro u hu₂
      have hu_sdiff : u ∈ {v : ClosedD2 | C.disc.core v ∈ Φ_e '' r₁.surface.image} \ {y₀} := by
        have := hC₂_r1.trans (congrArg (· \ {y₀}) hC₁_hits_eq); exact this ▸ hu₂
      have hbase_u : C₂.disc.core u ∈ E.T6.baseCarrier := Or.inl (image_mono (fun q hq => Or.inl (by
        rw [hT, Tower.support, r₁.support_of_single_sheet (by simp)]; exact Or.inl hq)) hu₂)
      have huEq_C : C₂.disc.core u = C.disc.core u :=
        (hC₂_base u hbase_u).2.trans (hC₁_other u hu_sdiff.1 hu_sdiff.2).1
      obtain ⟨hu_open, hu_uniq, x, hx_reg, hx_eq, hx_rim, hx_sign⟩ := hgood u hu_sdiff.1
      have hev_u : discCoreMap4D C₂.disc =ᶠ[𝓝 u.1] discCoreMap4D C.disc :=
        (hC₂_ev u hu_sdiff.1 hu_sdiff.2).trans (hC₁_other u hu_sdiff.1 hu_sdiff.2).2
      refine ⟨hu_open, fun v hv => ?_, x, hx_reg, hx_eq.trans huEq_C.symm, huEq_C.symm ▸ hx_rim, ?_⟩
      · have hv_base : C₂.disc.core v ∈ E.T6.baseCarrier := hv.symm ▸ hbase_u
        have hv₁ := (hC₂_base v hv_base).2
        have hv_hit₁ : C₁.disc.core v ∈ Φ_e '' r₁.surface.image := hv₁ ▸ (hv.symm ▸ hu₂)
        have hv_hit : C.disc.core v ∈ Φ_e '' r₁.surface.image :=
          show v ∈ {w : ClosedD2 | C.disc.core w ∈ Φ_e '' r₁.surface.image} by rw [← hC₁_hits_eq]; exact hv_hit₁
        have hv_ne : v ≠ y₀ := (hC₂_base v hv_base).1
        exact hu_uniq v ((hC₁_other v hv_hit hv_ne).1.symm.trans (hv₁.symm.trans (hv.trans huEq_C)))
      · rw [p1bStep2_surfaceOrientedSign4D_congr_nhds r₁.surface Φ_e x hev_u]; exact hx_sign
    -- Step 3: Recurse on `C₂` (`n` hits)!
    obtain ⟨C', hgerm', hFr'_sub, hC'_disjC, hC'_clear, hdp', htr', hnt', hdpf'⟩ :=
      ih C₂ hdp₂ htr₂ hnt₂ hdpf₂ hfin₂ hcard₂ hgood₂
    have hFr₁_U : range C₁.disc.framing ⊆ range C.disc.framing ∪ (H5.U l ∪ range (D.Q.dual l).framing) :=
      hFr₁_sub.trans (union_subset subset_union_left ((E.T6.image_sub.trans subset_union_left).trans subset_union_right))
    have hFr₂_U : range C₂.disc.framing ⊆ range C.disc.framing ∪ (H5.U l ∪ range (D.Q.dual l).framing) :=
      hFr₂_sub.trans (union_subset hFr₁_U (subset_union_right.trans subset_union_right))
    refine ⟨C', hgerm'.trans (hgerm₂.trans hgerm₁),
      hFr'_sub.trans (union_subset hFr₂_U subset_union_right),
      disjoint_left.mpr fun y ⟨hy', hnotC⟩ hyCA => by
        by_cases hy2 : y ∈ range C₂.disc.framing
        · by_cases hy1 : y ∈ range C₁.disc.framing
          · exact disjoint_left.mp hC₁_disjC ⟨hy1, hnotC⟩ hyCA
          · exact disjoint_left.mp hC₂_disjC ⟨hy2, hy1⟩ hyCA
        · exact disjoint_left.mp hC'_disjC ⟨hy', hy2⟩ hyCA,
      hC'_clear, hdp', htr', hnt', hdpf'⟩

set_option maxHeartbeats 3200000 in
/-- **Sign-Preserving Opposite-Sign Paired Stage-1 Clearing (`p1bStep2_stage1_clear_paired_hits_preserving_signSum`)**:
Clears ANY finite list `pairs` of disjoint opposite-sign transverse simple off-rim Stage-1 crossings
while **EXACTLY preserving** `discSelfInterSignSum P.orient C'.disc = discSelfInterSignSum P.orient C.disc`! -/
theorem p1bStep2_stage1_clear_paired_hits_preserving_signSum
    {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
    {l : OG.κ} (ER : P1BDirectRerootedSixLevelRim D H5 l)
    {r₁ : TowerStage .uncapped} {h₁ : r₁.Outlet → Tower}
    (hT : ER.extra.T6.tower = Tower.attach r₁ h₁)
    {b_C : FramedDiskBoundary M OG.obstacleWExt} (C : SmoothCap4D b_C)
    (hC_dp_open : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D C.disc u = discCoreMap4D C.disc v → ‖u‖ < 1 ∧ ‖v‖ < 1)
    (hC_tr : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      discCoreMap4D C.disc u = discCoreMap4D C.disc v →
      IsManifoldTransverseAt 4 (discCoreMap4D C.disc) (discCoreMap4D C.disc) u v)
    (hC_nt : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
      discCoreMap4D C.disc u = discCoreMap4D C.disc v →
      discCoreMap4D C.disc u = discCoreMap4D C.disc w → u = v ∨ u = w ∨ v = w)
    (hC_dp_fin : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C.disc.core p.1 = C.disc.core p.2}.Finite)
    (pairs : List (ClosedD2 × ClosedD2))
    (hPairs_nodup : (pairs.flatMap fun p => [p.1, p.2]).Nodup)
    (hPairs_eq : {u : ClosedD2 | C.disc.core u ∈ ER.extra.T6.Φ '' r₁.surface.image} =
      {u : ClosedD2 | u ∈ pairs.flatMap fun p => [p.1, p.2]})
    (hHits_good : ∀ u : ClosedD2, C.disc.core u ∈ ER.extra.T6.Φ '' r₁.surface.image →
      u.1 ∈ OpenD2 ∧ (∀ v : ClosedD2, C.disc.core v = C.disc.core u → v = u) ∧
      ∃ x ∈ r₁.surface.sites.regularInterior,
        ER.extra.T6.Φ (r₁.surface.parametrization x) = C.disc.core u ∧
        C.disc.core u ∉ range ER.extra.T6.collar.collarMap ∪ ER.extra.T6.Φ '' ER.extra.T6.L ∧
        p1bStep2_surfaceOrientedSign4D P.orient r₁.surface ER.extra.T6.Φ (discCoreMap4D C.disc) u.1 x ≠ 0)
    (hPairs_opp : ∀ p ∈ pairs, ∀ x₁ ∈ r₁.surface.sites.regularInterior, ∀ x₂ ∈ r₁.surface.sites.regularInterior,
      ER.extra.T6.Φ (r₁.surface.parametrization x₁) = C.disc.core p.1 →
      ER.extra.T6.Φ (r₁.surface.parametrization x₂) = C.disc.core p.2 →
      p1bStep2_surfaceOrientedSign4D P.orient r₁.surface ER.extra.T6.Φ (discCoreMap4D C.disc) p.2.1 x₂ =
        - p1bStep2_surfaceOrientedSign4D P.orient r₁.surface ER.extra.T6.Φ (discCoreMap4D C.disc) p.1.1 x₁)
    {C_avoid : Set M} (hC_cpt : IsCompact C_avoid)
    (hC_disj_dual : Disjoint (range (D.Q.dual l).framing) C_avoid)
    (hC_disj_inner : Disjoint C_avoid
      (ER.extra.T6.Φ '' r₁.surface.image \
        (range ER.extra.T6.collar.collarMap ∪ ER.extra.T6.Φ '' ER.extra.T6.L ∪
          ER.extra.T6.Φ '' (r₁.surface.parametrization '' r₁.surface.sites.axisCircles))))
    (hb_disj_r1 : Disjoint (range b_C.map) (ER.extra.T6.Φ '' r₁.surface.image))
    (hb_disj_dual : Disjoint (range (D.Q.dual l).framing) (range b_C.map)) :
    ∃ C' : SmoothCap4D b_C,
      ((C'.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle]
        (C.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
      range C'.disc.framing ⊆ range C.disc.framing ∪ (H5.U l ∪ range (D.Q.dual l).framing) ∧
      Disjoint (range C'.disc.framing \ range C.disc.framing) C_avoid ∧
      Disjoint (range C'.disc.core) (ER.extra.T6.Φ '' r₁.surface.image) ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
        discCoreMap4D C'.disc u = discCoreMap4D C'.disc v → ‖u‖ < 1 ∧ ‖v‖ < 1) ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
        discCoreMap4D C'.disc u = discCoreMap4D C'.disc v →
        IsManifoldTransverseAt 4 (discCoreMap4D C'.disc) (discCoreMap4D C'.disc) u v) ∧
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
        discCoreMap4D C'.disc u = discCoreMap4D C'.disc v →
        discCoreMap4D C'.disc u = discCoreMap4D C'.disc w → u = v ∨ u = w ∨ v = w) ∧
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C'.disc.core p.1 = C'.disc.core p.2}.Finite ∧
      discSelfInterSignSum P.orient C'.disc = discSelfInterSignSum P.orient C.disc := by
  classical
  let E := ER.extra
  let Φ_e := E.T6.Φ
  obtain ⟨r_v, b_F, F, hrv_pos, hrv_le1, _, hF_core, hF_ext, hF_bij, hF_inj, _, hF_dual, hF_core_r1, hF_base⟩ :=
    p1bStep2_stage1_patchDisc E hT
  obtain ⟨T⟩ := p1bStep2_stage1_patch_target ER hT F hF_bij hF_inj hF_dual hF_core_r1 hF_base
  obtain ⟨O_bdy, hO_open, hO_bdy, hZ_disj_pl, hZ_disj_tor⟩ :=
    p1bStep2_stage1_protected_room ER hT hb_disj_r1 hC_cpt hC_disj_inner
  let Z_prot : Set M := O_bdy ∪ OG.obstacleWExt ∪ C_avoid
  have hImg_sub_W : Φ_e '' r₁.surface.image ⊆ Φ_e '' E.T6.W := image_mono fun y hy =>
    E.T6.base_sub (Or.inl (by rw [hT, Tower.support, r₁.support_of_single_sheet (by simp)]; exact Or.inl hy))
  -- Induction on `pairs`!
  suffices hInd : ∀ (ps : List (ClosedD2 × ClosedD2)) (C : SmoothCap4D b_C),
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v → discCoreMap4D C.disc u = discCoreMap4D C.disc v → ‖u‖ < 1 ∧ ‖v‖ < 1) →
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v → discCoreMap4D C.disc u = discCoreMap4D C.disc v →
        IsManifoldTransverseAt 4 (discCoreMap4D C.disc) (discCoreMap4D C.disc) u v) →
      (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
        discCoreMap4D C.disc u = discCoreMap4D C.disc v → discCoreMap4D C.disc u = discCoreMap4D C.disc w → u = v ∨ u = w ∨ v = w) →
      {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C.disc.core p.1 = C.disc.core p.2}.Finite →
      (ps.flatMap fun p => [p.1, p.2]).Nodup →
      {u : ClosedD2 | C.disc.core u ∈ Φ_e '' r₁.surface.image} = {u : ClosedD2 | u ∈ ps.flatMap fun p => [p.1, p.2]} →
      (∀ u : ClosedD2, C.disc.core u ∈ Φ_e '' r₁.surface.image →
        u.1 ∈ OpenD2 ∧ (∀ v : ClosedD2, C.disc.core v = C.disc.core u → v = u) ∧
        ∃ x ∈ r₁.surface.sites.regularInterior,
          Φ_e (r₁.surface.parametrization x) = C.disc.core u ∧
          C.disc.core u ∉ range E.T6.collar.collarMap ∪ Φ_e '' E.T6.L ∧
          p1bStep2_surfaceOrientedSign4D P.orient r₁.surface Φ_e (discCoreMap4D C.disc) u.1 x ≠ 0) →
      (∀ p ∈ ps, ∀ x₁ ∈ r₁.surface.sites.regularInterior, ∀ x₂ ∈ r₁.surface.sites.regularInterior,
        Φ_e (r₁.surface.parametrization x₁) = C.disc.core p.1 →
        Φ_e (r₁.surface.parametrization x₂) = C.disc.core p.2 →
        p1bStep2_surfaceOrientedSign4D P.orient r₁.surface Φ_e (discCoreMap4D C.disc) p.2.1 x₂ =
          - p1bStep2_surfaceOrientedSign4D P.orient r₁.surface Φ_e (discCoreMap4D C.disc) p.1.1 x₁) →
      ∃ C' : SmoothCap4D b_C,
        ((C'.disc.extMap ∘ complexTwoToEuc4CLE_A8) =ᶠ[𝓝ˢ attachingCircle] (C.disc.extMap ∘ complexTwoToEuc4CLE_A8)) ∧
        range C'.disc.framing ⊆ range C.disc.framing ∪ (H5.U l ∪ range (D.Q.dual l).framing) ∧
        Disjoint (range C'.disc.framing \ range C.disc.framing) C_avoid ∧
        Disjoint (range C'.disc.core) (Φ_e '' r₁.surface.image) ∧
        (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v → discCoreMap4D C'.disc u = discCoreMap4D C'.disc v → ‖u‖ < 1 ∧ ‖v‖ < 1) ∧
        (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v → discCoreMap4D C'.disc u = discCoreMap4D C'.disc v →
          IsManifoldTransverseAt 4 (discCoreMap4D C'.disc) (discCoreMap4D C'.disc) u v) ∧
        (∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w ∈ ClosedD2,
          discCoreMap4D C'.disc u = discCoreMap4D C'.disc v → discCoreMap4D C'.disc u = discCoreMap4D C'.disc w → u = v ∨ u = w ∨ v = w) ∧
        {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C'.disc.core p.1 = C'.disc.core p.2}.Finite ∧
        discSelfInterSignSum P.orient C'.disc = discSelfInterSignSum P.orient C.disc by
    exact hInd pairs C hC_dp_open hC_tr hC_nt hC_dp_fin hPairs_nodup hPairs_eq hHits_good hPairs_opp
  intro ps; induction ps with
  | nil =>
    intro C hdp htr hnt hdpf _ heq _ _
    exact ⟨C, EventuallyEq.rfl, subset_union_left, by simp,
      disjoint_left.mpr fun y hy hu => by obtain ⟨u, rfl⟩ := hy; have : u ∈ ({v : ClosedD2 | v ∈ ([] : List ClosedD2)}) := heq ▸ hu; simp at this,
      hdp, htr, hnt, hdpf, rfl⟩
  | cons hd rest ih =>
    rcases hd with ⟨y₁, y₂⟩
    intro C hdp htr hnt hdpf hnd heq hgood hopp
    have hnd_cons : y₁ ∉ y₂ :: (rest.flatMap fun p => [p.1, p.2]) ∧
        y₂ ∉ (rest.flatMap fun p => [p.1, p.2]) ∧ (rest.flatMap fun p => [p.1, p.2]).Nodup := by
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons] at hnd
      exact ⟨hnd.1, hnd.2.1, hnd.2.2⟩
    have hy₁₂ : y₁ ≠ y₂ := fun h => hnd_cons.1 (by simp [h])
    have hfin : {u : ClosedD2 | C.disc.core u ∈ Φ_e '' r₁.surface.image}.Finite := by
      rw [heq]; exact (List.finite_toSet _).subset fun _ hu => hu
    have hy₁_hit : C.disc.core y₁ ∈ Φ_e '' r₁.surface.image :=
      show y₁ ∈ {u : ClosedD2 | C.disc.core u ∈ Φ_e '' r₁.surface.image} by rw [heq]; simp
    have hy₂_hit : C.disc.core y₂ ∈ Φ_e '' r₁.surface.image :=
      show y₂ ∈ {u : ClosedD2 | C.disc.core u ∈ Φ_e '' r₁.surface.image} by rw [heq]; simp
    obtain ⟨hy₁_open, hy₁_uniq, x₁, hx₁_reg, hx₁_eq, hx₁_rim, hx₁_sign⟩ := hgood y₁ hy₁_hit
    obtain ⟨hy₂_open, hy₂_uniq, x₂, hx₂_reg, hx₂_eq, hx₂_rim, _⟩ := hgood y₂ hy₂_hit
    have hopp₁₂ := hopp (y₁, y₂) (List.mem_cons_self ..) x₁ hx₁_reg x₂ hx₂_reg hx₁_eq hx₂_eq
    -- Step 1: Slide `y₁` into fresh `u₁ ∈ ball T.u_c T.ρ`!
    let X_all0 : Set M := range C.disc.core ∩ Φ_e '' r₁.surface.image
    have hXall0_fin : X_all0.Finite := (hfin.image C.disc.core).subset (by rintro _ ⟨⟨u, rfl⟩, hu⟩; exact ⟨u, hu, rfl⟩)
    obtain ⟨u₁, hu₁_ball, hu₁_fresh⟩ := p1bStep2_exists_fresh_in_ball T.hρ_pos
      (fun a ha b hb hEq => T.hpts_inj ha hb ((T.htoF_eq a ha).symm.trans (hEq.trans (T.htoF_eq b hb)))) hXall0_fin
    obtain ⟨Φ₁, C₁, O_X₁, hOX₁_o, hX₁_OX₁, _, hΦ₁_Z, hΦ₁_OX₁, hΦ₁p, hFr₁_eq, hFr₁_sub, _, hCo₁_pt, hHit₁,
        hdp₁, htr₁, hnt₁, hsi₁, hgerm₁, hsign₁⟩ :=
      T.slide_to_target C hx₁_reg (show Φ_e (r₁.surface.parametrization x₁) ∉ _ by rw [hx₁_eq]; exact hx₁_rim)
        hu₁_ball E.T6.openV hImg_sub_W hO_open hO_bdy
        (subset_union_left.trans subset_union_left) (subset_union_right.trans subset_union_left)
        (hXall0_fin.subset sdiff_subset) hZ_disj_pl hZ_disj_tor
        ⟨⟨y₁, hx₁_eq.symm⟩, show Φ_e (r₁.surface.parametrization x₁) ∈ _ by rw [hx₁_eq]; exact hy₁_hit⟩
        (show (range C.disc.core ∩ Φ_e '' r₁.surface.image) \ {Φ_e (r₁.surface.parametrization x₁)} ⊆ X_all0 \ {C.disc.core y₁} by rw [hx₁_eq])
        (show Φ_e (r₁.surface.parametrization x₁) ∉ X_all0 \ {C.disc.core y₁} by rw [hx₁_eq]; exact fun h => h.2 rfl)
        (fun h => hu₁_fresh h.1) hdp htr hnt
    have hC₁_core (u : ClosedD2) : C₁.disc.core u = Φ₁ (C.disc.core u) := by
      rw [← discCoreMap4D_eq_core C₁.disc u, hCo₁_pt u.1, discCoreMap4D_eq_core C.disc u]
    have hC₁_y₁ : C₁.disc.core y₁ = F.core (T.toF u₁) := by rw [hC₁_core y₁, ← hx₁_eq, hΦ₁p]
    have hC₁_other (u : ClosedD2) (hu : C.disc.core u ∈ Φ_e '' r₁.surface.image) (hne : u ≠ y₁) :
        C₁.disc.core u = C.disc.core u ∧ discCoreMap4D C₁.disc =ᶠ[𝓝 u.1] discCoreMap4D C.disc := by
      have huX : C.disc.core u ∈ X_all0 \ {C.disc.core y₁} := ⟨⟨mem_range_self u, hu⟩, fun h => hne (hy₁_uniq u h)⟩
      refine ⟨(hC₁_core u).trans (hΦ₁_OX₁ _ (hX₁_OX₁ huX)), ?_⟩
      exact (Filter.EventuallyEq.of_eq (funext hCo₁_pt)).trans
        (p1bStep2_diffeo_comp_ev_eq_of_open_fix C Φ₁ hOX₁_o hΦ₁_OX₁ (hX₁_OX₁ huX))
    have hC₁_hits_eq : {u : ClosedD2 | C₁.disc.core u ∈ Φ_e '' r₁.surface.image} =
        {u : ClosedD2 | C.disc.core u ∈ Φ_e '' r₁.surface.image} := by
      ext u; simp only [Set.mem_ofPred_eq]
      constructor
      · intro hu
        have hm : C₁.disc.core u ∈ (X_all0 \ {C.disc.core y₁}) ∪ {F.core (T.toF u₁)} := by
          have hH := hHit₁; change range C₁.disc.core ∩ Φ_e '' r₁.surface.image =
            (X_all0 \ {Φ_e (r₁.surface.parametrization x₁)}) ∪ {F.core (T.toF u₁)} at hH
          rw [hx₁_eq] at hH; rw [← hH]; exact ⟨mem_range_self u, hu⟩
        rcases hm with hX | hq
        · exact (Φ₁.injective ((hC₁_core u).symm.trans (hΦ₁_OX₁ _ (hX₁_OX₁ hX)).symm)).symm ▸ hX.1.2
        · exact (Φ₁.injective ((hC₁_core u).symm.trans (hq.trans (hC₁_y₁.symm.trans (hC₁_core y₁))))).symm ▸ hy₁_hit
      · intro hu; by_cases hne : u = y₁
        · rw [hne, hC₁_y₁]; exact hF_core_r1 (mem_range_self _)
        · rw [(hC₁_other u hu hne).1]; exact hu
    have hC₁_disjC : Disjoint (range C₁.disc.framing \ range C.disc.framing) C_avoid := by
      rw [disjoint_left]; rintro y ⟨hy1, hnotC⟩ hyCA
      rw [hFr₁_eq] at hy1; obtain ⟨z, hzC, hzEq⟩ := hy1
      exact hnotC ((Φ₁.injective (hzEq.trans (hΦ₁_Z y (Or.inr hyCA)).symm)) ▸ hzC)
    -- Step 2: Slide `y₂` of `C₁` into fresh `u₂ ∈ ball T.u_c T.ρ`!
    let X_all1 : Set M := range C₁.disc.core ∩ Φ_e '' r₁.surface.image
    have hfin₁ : {u : ClosedD2 | C₁.disc.core u ∈ Φ_e '' r₁.surface.image}.Finite := hC₁_hits_eq ▸ hfin
    have hXall1_fin : X_all1.Finite := (hfin₁.image C₁.disc.core).subset (by rintro _ ⟨⟨u, rfl⟩, hu⟩; exact ⟨u, hu, rfl⟩)
    obtain ⟨u₂, hu₂_ball, hu₂_fresh⟩ := p1bStep2_exists_fresh_in_ball T.hρ_pos
      (fun a ha b hb hEq => T.hpts_inj ha hb ((T.htoF_eq a ha).symm.trans (hEq.trans (T.htoF_eq b hb)))) hXall1_fin
    have hC₁_y₂_eq : C₁.disc.core y₂ = C.disc.core y₂ := (hC₁_other y₂ hy₂_hit hy₁₂.symm).1
    have hC₁_y₂_uniq : ∀ u : ClosedD2, C₁.disc.core u = C₁.disc.core y₂ → u = y₂ := fun u hu =>
      hy₂_uniq u (Φ₁.injective ((hC₁_core u).symm.trans (hu.trans (hC₁_core y₂))))
    obtain ⟨Φ₂, C₂, O_X₂, hOX₂_o, hX₂_OX₂, _, hΦ₂_Z, hΦ₂_OX₂, hΦ₂p, hFr₂_eq, hFr₂_sub, _, hCo₂_pt, hHit₂,
        hdp₂, htr₂, hnt₂, hsi₂, hgerm₂, hsign₂⟩ :=
      T.slide_to_target C₁ hx₂_reg (show Φ_e (r₁.surface.parametrization x₂) ∉ _ by rw [hx₂_eq]; exact hx₂_rim)
        hu₂_ball E.T6.openV hImg_sub_W hO_open hO_bdy
        (subset_union_left.trans subset_union_left) (subset_union_right.trans subset_union_left)
        (hXall1_fin.subset sdiff_subset) hZ_disj_pl hZ_disj_tor
        ⟨⟨y₂, hC₁_y₂_eq.trans hx₂_eq.symm⟩, show Φ_e (r₁.surface.parametrization x₂) ∈ _ by rw [hx₂_eq]; exact hy₂_hit⟩
        (show (range C₁.disc.core ∩ Φ_e '' r₁.surface.image) \ {Φ_e (r₁.surface.parametrization x₂)} ⊆ X_all1 \ {C₁.disc.core y₂} by rw [hx₂_eq, ← hC₁_y₂_eq])
        (show Φ_e (r₁.surface.parametrization x₂) ∉ X_all1 \ {C₁.disc.core y₂} by rw [hx₂_eq, ← hC₁_y₂_eq]; exact fun h => h.2 rfl)
        (fun h => hu₂_fresh h.1) hdp₁ htr₁ hnt₁
    have hC₂_core (u : ClosedD2) : C₂.disc.core u = Φ₂ (C₁.disc.core u) := by
      rw [← discCoreMap4D_eq_core C₂.disc u, hCo₂_pt u.1, discCoreMap4D_eq_core C₁.disc u]
    have hC₂_y₂ : C₂.disc.core y₂ = F.core (T.toF u₂) := by rw [hC₂_core y₂, hC₁_y₂_eq, ← hx₂_eq, hΦ₂p]
    have hC₂_other (u : ClosedD2) (hu : C₁.disc.core u ∈ Φ_e '' r₁.surface.image) (hne : u ≠ y₂) :
        C₂.disc.core u = C₁.disc.core u ∧ discCoreMap4D C₂.disc =ᶠ[𝓝 u.1] discCoreMap4D C₁.disc := by
      have huX : C₁.disc.core u ∈ X_all1 \ {C₁.disc.core y₂} := ⟨⟨mem_range_self u, hu⟩, fun h => hne (hC₁_y₂_uniq u h)⟩
      refine ⟨(hC₂_core u).trans (hΦ₂_OX₂ _ (hX₂_OX₂ huX)), ?_⟩
      exact (Filter.EventuallyEq.of_eq (funext hCo₂_pt)).trans
        (p1bStep2_diffeo_comp_ev_eq_of_open_fix C₁ Φ₂ hOX₂_o hΦ₂_OX₂ (hX₂_OX₂ huX))
    have hC₁_y₁_hit : C₁.disc.core y₁ ∈ Φ_e '' r₁.surface.image :=
      show y₁ ∈ {u : ClosedD2 | C₁.disc.core u ∈ Φ_e '' r₁.surface.image} by rw [hC₁_hits_eq]; exact hy₁_hit
    have hC₁_y₂_hit : C₁.disc.core y₂ ∈ Φ_e '' r₁.surface.image :=
      show y₂ ∈ {u : ClosedD2 | C₁.disc.core u ∈ Φ_e '' r₁.surface.image} by rw [hC₁_hits_eq]; exact hy₂_hit
    have hC₂_y₁ : C₂.disc.core y₁ = F.core (T.toF u₁) :=
      (hC₂_other y₁ hC₁_y₁_hit hy₁₂).1.trans hC₁_y₁
    have hC₂_hits_eq : {u : ClosedD2 | C₂.disc.core u ∈ Φ_e '' r₁.surface.image} =
        {u : ClosedD2 | C.disc.core u ∈ Φ_e '' r₁.surface.image} := by
      rw [← hC₁_hits_eq]; ext u; simp only [Set.mem_ofPred_eq]
      constructor
      · intro hu
        have hm : C₂.disc.core u ∈ (X_all1 \ {C₁.disc.core y₂}) ∪ {F.core (T.toF u₂)} := by
          have hH := hHit₂; change range C₂.disc.core ∩ Φ_e '' r₁.surface.image =
            (X_all1 \ {Φ_e (r₁.surface.parametrization x₂)}) ∪ {F.core (T.toF u₂)} at hH
          rw [hx₂_eq, ← hC₁_y₂_eq] at hH; rw [← hH]; exact ⟨mem_range_self u, hu⟩
        rcases hm with hX | hq
        · exact (Φ₂.injective ((hC₂_core u).symm.trans (hΦ₂_OX₂ _ (hX₂_OX₂ hX)).symm)).symm ▸ hX.1.2
        · exact (Φ₂.injective ((hC₂_core u).symm.trans (hq.trans (hC₂_y₂.symm.trans (hC₂_core y₂))))).symm ▸ hC₁_y₂_hit
      · intro hu; by_cases hne : u = y₂
        · rw [hne, hC₂_y₂]; exact hF_core_r1 (mem_range_self _)
        · rw [(hC₂_other u hu hne).1]; exact hu
    have hC₂_disjC : Disjoint (range C₂.disc.framing \ range C₁.disc.framing) C_avoid := by
      rw [disjoint_left]; rintro y ⟨hy2, hnotC1⟩ hyCA
      rw [hFr₂_eq] at hy2; obtain ⟨z, hzC1, hzEq⟩ := hy2
      exact hnotC1 ((Φ₂.injective (hzEq.trans (hΦ₂_Z y (Or.inr hyCA)).symm)) ▸ hzC1)
    have hC₂_dpf : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ C₂.disc.core p.1 = C₂.disc.core p.2}.Finite :=
      hdpf.subset fun p ⟨hne, hEq⟩ => ⟨hne, Φ₁.injective (Φ₂.injective
        ((hC₁_core p.1).symm ▸ (hC₂_core p.1).symm.trans (hEq.trans ((hC₂_core p.2).trans (congrArg Φ₂ (hC₁_core p.2))))))⟩
    -- Exact opposite signs of `(y₁, T.toF u₁)` and `(y₂, T.toF u₂)` on `F` via constant `T.ε_F`!
    have hSurf₁ : p1bStep2_surfaceOrientedSign4D P.orient r₁.surface Φ_e (discCoreMap4D C₂.disc) y₁.1 (T.pts u₁) =
        p1bStep2_surfaceOrientedSign4D P.orient r₁.surface Φ_e (discCoreMap4D C.disc) y₁.1 x₁ := by
      rw [p1bStep2_surfaceOrientedSign4D_congr_nhds r₁.surface Φ_e (T.pts u₁) (hC₂_other y₁ hC₁_y₁_hit hy₁₂).2]
      exact hsign₁ y₁.1 y₁.2 (by rw [discCoreMap4D_eq_core C.disc y₁]; exact hx₁_eq.symm)
    have hSurf₂ : p1bStep2_surfaceOrientedSign4D P.orient r₁.surface Φ_e (discCoreMap4D C₂.disc) y₂.1 (T.pts u₂) =
        p1bStep2_surfaceOrientedSign4D P.orient r₁.surface Φ_e (discCoreMap4D C.disc) y₂.1 x₂ := by
      rw [hsign₂ y₂.1 y₂.2 (by rw [discCoreMap4D_eq_core C₁.disc y₂, hC₁_y₂_eq]; exact hx₂_eq.symm),
        p1bStep2_surfaceOrientedSign4D_congr_nhds r₁.surface Φ_e x₂ (hC₁_other y₂ hy₂_hit hy₁₂.symm).2]
    have hSignF₁ : manifoldTransverseSign4D P.orient (discCoreMap4D F) (discCoreMap4D C₂.disc) (T.toF u₁).1 y₁.1 =
        T.ε_F * p1bStep2_surfaceOrientedSign4D P.orient r₁.surface Φ_e (discCoreMap4D C.disc) y₁.1 x₁ := by
      rw [T.hSign u₁ hu₁_ball (discCoreMap4D C₂.disc) y₁.1 (by rw [discCoreMap4D_eq_core C₂.disc y₁]; exact hC₂_y₁), hSurf₁]
    have hSignF₂ : manifoldTransverseSign4D P.orient (discCoreMap4D F) (discCoreMap4D C₂.disc) (T.toF u₂).1 y₂.1 =
        - manifoldTransverseSign4D P.orient (discCoreMap4D F) (discCoreMap4D C₂.disc) (T.toF u₁).1 y₁.1 := by
      rw [T.hSign u₂ hu₂_ball (discCoreMap4D C₂.disc) y₂.1 (by rw [discCoreMap4D_eq_core C₂.disc y₂]; exact hC₂_y₂),
        hSurf₂, hopp₁₂, hSignF₁]; ring
    have hDF₁_tr : manifoldTransverseSign4D P.orient (discCoreMap4D C₂.disc) (discCoreMap4D F) y₁.1 (T.toF u₁).1 ≠ 0 := by
      rw [← manifoldTransverseSign4D_swap P.orient
        (by rw [discCoreMap4D_eq_core C₂.disc y₁, discCoreMap4D_eq_core F (T.toF u₁)]; exact hC₂_y₁), hSignF₁]
      exact mul_ne_zero (by rcases T.hε_pm with h | h <;> simp [h]) hx₁_sign
    have hY₁_u : ∀ u : ClosedD2, C₂.disc.core u = F.core (T.toF u₁) → u = y₁ := fun u hu =>
      hy₁_uniq u (Φ₁.injective (Φ₂.injective ((hC₁_core u).symm ▸ (hC₂_core u).symm.trans
        (hu.trans (hC₂_y₁.symm.trans ((hC₂_core y₁).trans (congrArg Φ₂ (hC₁_core y₁))))))))
    have hY₂_u : ∀ u : ClosedD2, C₂.disc.core u = F.core (T.toF u₂) → u = y₂ := fun u hu =>
      hy₂_uniq u (Φ₁.injective (Φ₂.injective ((hC₁_core u).symm ▸ (hC₂_core u).symm.trans
        (hu.trans (hC₂_y₂.symm.trans ((hC₂_core y₂).trans (congrArg Φ₂ (hC₁_core y₂))))))))
    -- Step 3: Sign-preserving paired tubing of `(y₁, y₂)`!
    obtain ⟨C₃, hgerm₃, hFr₃_sub, hC₃_disjC, hC₃_base, hC₃_r1, hdp₃, htr₃, hnt₃, hdpf₃, hsi₃, hC₃_ev⟩ :=
      p1bStep2_stage1_tube_pair_preserving_signSum E hT F hrv_pos hrv_le1 hF_core hF_ext hF_bij hF_inj
        hF_dual hF_core_r1 hF_base C₂ hdp₂ htr₂ hnt₂ hC₂_dpf hfin (hC₂_hits_eq ▸ Subset.rfl)
        hy₁₂ hy₁_open hy₂_open (T.htoF_open u₁ hu₁_ball) (T.htoF_open u₂ hu₂_ball)
        hC₂_y₁ hC₂_y₂ hDF₁_tr hSignF₂ hY₁_u hY₂_u hC_cpt hC_disj_dual hb_disj_dual
    have heq₃ : {u : ClosedD2 | C₃.disc.core u ∈ Φ_e '' r₁.surface.image} =
        {u : ClosedD2 | u ∈ rest.flatMap fun p => [p.1, p.2]} := by
      rw [hC₃_r1, hC₂_hits_eq, heq]; ext u
      simp only [Set.mem_sdiff, Set.mem_ofPred_eq, List.flatMap_cons, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false, mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro ⟨(rfl | rfl) | hrest, hnot⟩
        · exact (hnot (Or.inl rfl)).elim
        · exact (hnot (Or.inr rfl)).elim
        · exact hrest
      · intro hrest
        refine ⟨Or.inr hrest, ?_⟩
        rintro (rfl | rfl)
        · exact hnd_cons.1 (List.mem_cons_of_mem _ hrest)
        · exact hnd_cons.2.1 hrest
    have hC₃_rest_ev : ∀ u : ClosedD2, C₃.disc.core u ∈ Φ_e '' r₁.surface.image →
        u ≠ y₁ ∧ u ≠ y₂ ∧ C.disc.core u ∈ Φ_e '' r₁.surface.image ∧
        C₃.disc.core u = C.disc.core u ∧ discCoreMap4D C₃.disc =ᶠ[𝓝 u.1] discCoreMap4D C.disc := by
      intro u hu₃
      have hu_sd : u ∈ {v : ClosedD2 | C.disc.core v ∈ Φ_e '' r₁.surface.image} \ {y₁, y₂} := by
        have := hC₃_r1.trans (congrArg (· \ {y₁, y₂}) hC₂_hits_eq); exact this ▸ hu₃
      have hne1 : u ≠ y₁ := fun h => hu_sd.2 (Or.inl h)
      have hne2 : u ≠ y₂ := fun h => hu_sd.2 (Or.inr h)
      have hbase_u : C₃.disc.core u ∈ E.T6.baseCarrier := Or.inl (image_mono (fun q hq => Or.inl (by
        rw [hT, Tower.support, r₁.support_of_single_sheet (by simp)]; exact Or.inl hq)) hu₃)
      have hu_hit₁ : C₁.disc.core u ∈ Φ_e '' r₁.surface.image :=
        show u ∈ {v : ClosedD2 | C₁.disc.core v ∈ Φ_e '' r₁.surface.image} by rw [hC₁_hits_eq]; exact hu_sd.1
      have hEq_u : C₃.disc.core u = C.disc.core u :=
        (hC₃_base u hbase_u).2.2.trans ((hC₂_other u hu_hit₁ hne2).1.trans (hC₁_other u hu_sd.1 hne1).1)
      have hev_u : discCoreMap4D C₃.disc =ᶠ[𝓝 u.1] discCoreMap4D C.disc :=
        (hC₃_ev u hu_sd.1 hne1 hne2).trans
          ((hC₂_other u hu_hit₁ hne2).2.trans (hC₁_other u hu_sd.1 hne1).2)
      exact ⟨hne1, hne2, hu_sd.1, hEq_u, hev_u⟩
    have hgood₃ : ∀ u : ClosedD2, C₃.disc.core u ∈ Φ_e '' r₁.surface.image →
        u.1 ∈ OpenD2 ∧ (∀ v : ClosedD2, C₃.disc.core v = C₃.disc.core u → v = u) ∧
        ∃ x ∈ r₁.surface.sites.regularInterior,
          Φ_e (r₁.surface.parametrization x) = C₃.disc.core u ∧
          C₃.disc.core u ∉ range E.T6.collar.collarMap ∪ Φ_e '' E.T6.L ∧
          p1bStep2_surfaceOrientedSign4D P.orient r₁.surface Φ_e (discCoreMap4D C₃.disc) u.1 x ≠ 0 := by
      intro u hu₃
      obtain ⟨_, _, hu_hit, hEq_u, hev_u⟩ := hC₃_rest_ev u hu₃
      obtain ⟨hu_open, hu_uniq, x, hx_reg, hx_eq, hx_rim, hx_sign⟩ := hgood u hu_hit
      refine ⟨hu_open, fun v hv => ?_, x, hx_reg, hx_eq.trans hEq_u.symm, hEq_u.symm ▸ hx_rim, ?_⟩
      · obtain ⟨_, _, _, hEq_v, _⟩ := hC₃_rest_ev v (hv.symm ▸ hu₃)
        exact hu_uniq v (hEq_v.symm.trans (hv.trans hEq_u))
      · rw [p1bStep2_surfaceOrientedSign4D_congr_nhds r₁.surface Φ_e x hev_u]; exact hx_sign
    have hopp₃ : ∀ p ∈ rest, ∀ xa ∈ r₁.surface.sites.regularInterior, ∀ xb ∈ r₁.surface.sites.regularInterior,
        Φ_e (r₁.surface.parametrization xa) = C₃.disc.core p.1 →
        Φ_e (r₁.surface.parametrization xb) = C₃.disc.core p.2 →
        p1bStep2_surfaceOrientedSign4D P.orient r₁.surface Φ_e (discCoreMap4D C₃.disc) p.2.1 xb =
          - p1bStep2_surfaceOrientedSign4D P.orient r₁.surface Φ_e (discCoreMap4D C₃.disc) p.1.1 xa := by
      intro p hp xa hxa xb hxb hEqa hEqb
      have ha3 : C₃.disc.core p.1 ∈ Φ_e '' r₁.surface.image :=
        show p.1 ∈ {u : ClosedD2 | C₃.disc.core u ∈ Φ_e '' r₁.surface.image} by
          rw [heq₃]; exact List.mem_flatMap.mpr ⟨p, hp, by simp⟩
      have hb3 : C₃.disc.core p.2 ∈ Φ_e '' r₁.surface.image :=
        show p.2 ∈ {u : ClosedD2 | C₃.disc.core u ∈ Φ_e '' r₁.surface.image} by
          rw [heq₃]; exact List.mem_flatMap.mpr ⟨p, hp, by simp⟩
      obtain ⟨_, _, _, hEq_a, hev_a⟩ := hC₃_rest_ev p.1 ha3
      obtain ⟨_, _, _, hEq_b, hev_b⟩ := hC₃_rest_ev p.2 hb3
      rw [p1bStep2_surfaceOrientedSign4D_congr_nhds r₁.surface Φ_e xb hev_b,
        p1bStep2_surfaceOrientedSign4D_congr_nhds r₁.surface Φ_e xa hev_a]
      exact hopp p (List.mem_cons_of_mem _ hp) xa hxa xb hxb (hEqa.trans hEq_a) (hEqb.trans hEq_b)
    -- Step 4: Recurse on `(rest, C₃)`!
    obtain ⟨C', hgerm', hFr'_sub, hC'_disjC, hC'_clear, hdp', htr', hnt', hdpf', hsi'⟩ :=
      ih C₃ hdp₃ htr₃ hnt₃ hdpf₃ hnd_cons.2.2 heq₃ hgood₃ hopp₃
    have hFr₁_U : range C₁.disc.framing ⊆ range C.disc.framing ∪ (H5.U l ∪ range (D.Q.dual l).framing) :=
      hFr₁_sub.trans (union_subset subset_union_left ((E.T6.image_sub.trans subset_union_left).trans subset_union_right))
    have hFr₂_U : range C₂.disc.framing ⊆ range C.disc.framing ∪ (H5.U l ∪ range (D.Q.dual l).framing) :=
      hFr₂_sub.trans (union_subset hFr₁_U ((E.T6.image_sub.trans subset_union_left).trans subset_union_right))
    have hFr₃_U : range C₃.disc.framing ⊆ range C.disc.framing ∪ (H5.U l ∪ range (D.Q.dual l).framing) :=
      hFr₃_sub.trans (union_subset hFr₂_U (subset_union_right.trans subset_union_right))
    refine ⟨C', hgerm'.trans (hgerm₃.trans (hgerm₂.trans hgerm₁)),
      hFr'_sub.trans (union_subset hFr₃_U subset_union_right),
      disjoint_left.mpr fun y ⟨hy', hnotC⟩ hyCA => by
        by_cases hy3 : y ∈ range C₃.disc.framing
        · by_cases hy2 : y ∈ range C₂.disc.framing
          · by_cases hy1 : y ∈ range C₁.disc.framing
            · exact disjoint_left.mp hC₁_disjC ⟨hy1, hnotC⟩ hyCA
            · exact disjoint_left.mp hC₂_disjC ⟨hy2, hy1⟩ hyCA
          · exact disjoint_left.mp hC₃_disjC ⟨hy3, hy2⟩ hyCA
        · exact disjoint_left.mp hC'_disjC ⟨hy', hy3⟩ hyCA,
      hC'_clear, hdp', htr', hnt', hdpf', hsi'.trans (hsi₃.trans (hsi₂.trans hsi₁))⟩

end Stage1Clear

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep2_stage1_clear_all_hits
#print axioms Poincare4DModern.Core.p1bStep2_stage1_clear_paired_hits_preserving_signSum
