import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmTower_UpperAtlasSector4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3

noncomputable section


/-! The realized two-level body avoids the strict terminal collar sectors.
The original realization's global gluing is unchanged; we retain the
stronger intrinsic upper-atlas classification throughout. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Function Metric Topology Filter
open Poincare4DModern.DiffTop
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology ContDiff Manifold BigOperators Real

open private torusThickMap_inj_EC from Submission.P4D.Poincare4DModern.Core.OAI_SwarmTower_ExtendedCapSep4D
open private handleToEuc4_inj_ST exists_annular_box_of_mem_nhdsSet_ST punctureBall_disjoint_ST
  torusThickMap_inj_ST torusBasisAMap_v0_pos_ST torusBasisBMap_v0_neg_ST baseMap_disj_torusMap_far_ST
  stage2_thickening_disj_opposite_collar_ST interiorImage_eq_zeroSection_interior_ST
  stage2_interior_pw_disjoint_ST bodyT_transport_ST
  from Submission.P4D.Poincare4DModern.Core.OAI_SwarmTower_BodyStagesRecovery4D

theorem swarm_terminalSector_disjoint_atlas_of_base
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (S : SmoothModelSurfaceStage4D b)
    {s_im : Bool} (E : IntrinsicStageAtlas_ST S (1/8) (by norm_num) (by norm_num) s_im)
    (j : Fin S.toThickened.genus) (f : TorusFactor)
    (hbase : ∀ z ∈ (oaiHandleSites_scaled_A9 S.toThickened.genus S.genus_pos (1/8)
        (by norm_num) (by norm_num)).puncturedDisk,
      E.Ψ ((oaiHandleSites_scaled_A9 S.toThickened.genus S.genus_pos (1/8)
        (by norm_num) (by norm_num)).planeInclusion z, 0) ∉ swarmTerminalSector S j f false) :
    Disjoint (swarmTerminalSector S j f false)
      (E.Ψ '' (oaiHandleSites_scaled_A9 S.toThickened.genus S.genus_pos (1/8)
        (by norm_num) (by norm_num)).zeroSection) := by
  let C := oaiHandleSites_scaled_A9 S.toThickened.genus S.genus_pos (1/8) (by norm_num) (by norm_num)
  rw [Set.disjoint_left]
  rintro y hy ⟨⟨a,w⟩,⟨ha,hw⟩,he⟩
  change w = 0 at hw
  subst w
  subst y
  rcases C.mem_surface_iff.mp ha with ⟨z,hz,rfl⟩ | ⟨p,⟨k,rfl⟩,q,hq,rfl⟩
  · exact hbase z hz hy
  · by_cases hseam : q ∈ diskInTorus '' unitCircleSet
    · obtain ⟨u, hu, rfl⟩ := hseam
      have hu1 : ‖u‖ = 1 := mem_unitCircleSet.mp hu
      have hinv1 : ‖sphereInversion u‖ = 1 := by rw [norm_inversion, hu1, inv_one]
      have hopen : sphereInversion u ∈ openSeamAnnulus := ⟨by linarith, by linarith⟩
      have hpd : (oaiHandleSite_scaled_A9 S.toThickened.genus S.genus_pos (1/8) (by norm_num) k).parametrize (sphereInversion u) ∈ C.puncturedDisk :=
        C.circle_mem_puncturedDisk ⟨k,rfl⟩ (mem_unitCircleSet.mpr hinv1)
      have hglue := C.seam_identification ⟨k,rfl⟩ hopen
      rw [inversion_inversion] at hglue
      rw [← hglue] at hy
      exact hbase _ hpd hy
    · obtain ⟨q₁,v₁,hq₁,_,hv₁,hcond,hEq₁⟩ := E.zeroSection_torus_or_seam k q hq hseam
      rcases hy with ⟨q₂,v₂,hd₂,hv₂,hs₂,hEq₂⟩
      have hq₂ : q₂ ∈ torusPunctured2D := by
        change (1/16 : ℝ) ≤ _
        change (1 : ℝ) < _ at hd₂
        linarith
      have hmem₁ : torusThickMap q₁.1.1 q₁.2.1 v₁ ∈ modelPuncturedTorus4D :=
        ⟨(q₁,⟨v₁,mem_closedBall_zero_iff.mpr hv₁⟩),⟨hq₁,trivial⟩,rfl⟩
      have hmem₂ : torusThickMap q₂.1.1 q₂.2.1 v₂ ∈ modelPuncturedTorus4D :=
        ⟨(q₂,⟨v₂,mem_closedBall_zero_iff.mpr hv₂⟩),⟨hq₂,trivial⟩,rfl⟩
      have hEq := hEq₁.symm.trans hEq₂
      by_cases hkj : k = j
      · subst j
        obtain ⟨hθ,hφ,hv⟩ := torusThickMap_inj_EC
          (mem_sphere_zero_iff_norm.mp q₁.1.2) (mem_sphere_zero_iff_norm.mp q₁.2.2) hv₁
          (mem_sphere_zero_iff_norm.mp q₂.1.2) (mem_sphere_zero_iff_norm.mp q₂.2.2) hv₂
          (S.injOn_torus k hmem₁ hmem₂ hEq)
        rcases hcond with hzero | hdist
        · rw [← hv,hzero] at hs₂
          cases f <;> norm_num at hs₂
        · rw [hθ,hφ] at hdist
          change (1 : ℝ) < _ at hd₂
          linarith
      · exact disjoint_left.mp (S.torus_pw_disjoint hkj) ⟨_,hmem₁,rfl⟩ ⟨_,hmem₂,hEq.symm⟩

theorem swarm_capSector_disjoint_atlas_upper
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K} (G : SmoothModelHeight2Grope4D b)
    (j : Fin G.stage1.toThickened.genus) (f : TorusFactor)
    {s_im : Bool} (E : IntrinsicStageAtlas_ST (stage2SurfaceOf_ST G j f)
      (1/8) (by norm_num) (by norm_num) s_im)
    (hsub : E.Ψ '' (oaiHandleSites_scaled_A9 (stage2SurfaceOf_ST G j f).toThickened.genus
      (stage2SurfaceOf_ST G j f).genus_pos (1/8) (by norm_num) (by norm_num)).zeroSection ⊆
        (stage2SurfaceOf_ST G j f).toThickened.thickening ∪ G.stage1.torusMap j '' modelPuncturedTorus4D)
    (hbase : ∀ z ∈ (oaiHandleSites_scaled_A9 (stage2SurfaceOf_ST G j f).toThickened.genus
      (stage2SurfaceOf_ST G j f).genus_pos (1/8) (by norm_num) (by norm_num)).puncturedDisk,
      E.Ψ ((oaiHandleSites_scaled_A9 (stage2SurfaceOf_ST G j f).toThickened.genus
      (stage2SurfaceOf_ST G j f).genus_pos (1/8) (by norm_num) (by norm_num)).planeInclusion z,0) ∈
      (stage2SurfaceOf_ST G j f).baseMap '' (handleToEuc4 '' puncturedDiscBase
        (stage2SurfaceOf_ST G j f).toThickened.genus (stage2SurfaceOf_ST G j f).genus_pos) ∪
        G.stage1.torusMap j '' modelPuncturedTorus4D)
    (i : Height2CapIndex G) :
    Disjoint (swarmCapSector G i false)
      (E.Ψ '' (oaiHandleSites_scaled_A9 (stage2SurfaceOf_ST G j f).toThickened.genus
        (stage2SurfaceOf_ST G j f).genus_pos (1/8) (by norm_num) (by norm_num)).zeroSection) := by
  let a : Fin G.stage1.toThickened.genus ⊕ Fin G.stage1.toThickened.genus :=
    match f with | .first => .inl j | .second => .inr j
  have ht : G.stage1.torusMap j '' modelPuncturedTorus4D ⊆ G.stage1.toThickened.thickening := by
    rw [G.stage1.thickening_eq]
    exact (subset_iUnion (fun l => G.stage1.torusMap l '' modelPuncturedTorus4D) j).trans subset_union_right
  have hroot := (swarm_capSector_disjoint_stage1 G i).mono_right ht
  by_cases hi : i.1 = a
  · rcases i with ⟨i,l⟩
    change i = a at hi
    subst i
    cases f <;> cases l
    all_goals
      apply swarm_terminalSector_disjoint_atlas_of_base _ E _ _
      intro z hz hm
      rcases hbase z hz with h | h
      · exact disjoint_left.mp (swarm_terminalSector_disjoint_base _ _ _) hm h
      · exact disjoint_left.mp hroot hm h
  · have hother := swarm_capSector_disjoint_other_branch G i a hi
    have hother' : Disjoint (swarmCapSector G i false) (stage2SurfaceOf_ST G j f).toThickened.thickening := by
      cases f <;> exact hother
    exact (disjoint_union_right.mpr ⟨hother',hroot⟩).mono_right hsub

#print axioms swarm_terminalSector_disjoint_atlas_of_base
#print axioms swarm_capSector_disjoint_atlas_upper
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
set_option maxErrors 250 in
/-- **Main 2-Level Body-Stages Realization Theorem (`exists_bodyStagesChart_sector_ST`)**:
Realizes ANY smooth embedded height-2 grope `G : SmoothModelHeight2Grope4D b` inside ANY open
`U_body ⊇ G.toEmbeddedCappedGrope4D.bodyCarrier`. -/
theorem exists_bodyStagesChart_sector_ST
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (G : SmoothModelHeight2Grope4D b) {U_body : Set M}
    (hU_open : IsOpen U_body)
    (hBody_sub : G.toEmbeddedCappedGrope4D.bodyCarrier ⊆ U_body) :
    ∃ B : BodyStagesChart_ST G U_body,
      ∀ i : Height2CapIndex G, Disjoint (swarmCapSector G i false)
        (B.Φ '' B.bodyTower.support) := by
  classical
  let g₁ : ℕ := G.stage1.toThickened.genus
  have hg₁ : 1 ≤ g₁ := G.stage1.genus_pos
  let g₂ : Fin g₁ → TorusFactor → ℕ := fun j f => (stage2SurfaceOf_ST G j f).toThickened.genus
  have hg₂ : ∀ j f, 1 ≤ g₂ j f := fun j f => (stage2SurfaceOf_ST G j f).genus_pos
  -- Step 1: Standard normalized 2-level `.uncapped` OAI tower box matching `(g₁, g₂)`.
  let tree : GenusTree_ST 2 :=
    .branch g₁ hg₁ (fun j f => .single (g₂ j f) (hg₂ j f))
  obtain ⟨B_std⟩ := exists_std_uncapped_tower_box_ST tree
  have hLev2 : B_std.tower.HasLevels [.uncapped, .uncapped] := B_std.hasLevels
  -- Destructure `B_std.tower` as `Tower.attach r₁ (fun o => Tower.attach (r₂ o) (fun o₂ => Tower.terminal ((r₂ o).outletCircle o₂)))`:
  cases hT_eq : B_std.tower with
  | terminal g =>
    rw [hT_eq] at hLev2; exact absurd hLev2 (by simp [Tower.HasLevels])
  | attach r₁ kid =>
    rename_i m₁
    cases m₁ with
    | partiallyCapped =>
      rw [hT_eq] at hLev2; simp [Tower.HasLevels] at hLev2
    | uncapped =>
      have hMatch1 := B_std.matchesTree
      rw [hT_eq] at hMatch1
      obtain ⟨hSites₁, hMatchKid⟩ := hMatch1
      have hAdm1 := B_std.admissible
      rw [hT_eq] at hAdm1
      have hLevKid : ∀ o : r₁.Outlet, (kid o).HasLevels [.uncapped] := by
        rw [hT_eq] at hLev2
        exact (Tower.depth_attach.mp hLev2).2
      -- Site bijection for Stage 1:
      let C₁ := oaiHandleSites_scaled_A9 g₁ hg₁ (1 / 8) (by norm_num) (by norm_num)
      let p₁ : Fin g₁ → ScaledDisk := oaiHandleSite_scaled_A9 g₁ hg₁ (1 / 8) (by norm_num)
      let siteEquiv₁ : Fin g₁ ≃ r₁.surface.sites.sites :=
        (oaiHandleSites_scaled_A9_equiv g₁ hg₁ (1 / 8) (by norm_num) (by norm_num)).trans
          (Equiv.subtypeEquiv (Equiv.refl ScaledDisk) (fun x => by rw [hSites₁]; rfl))
      have hsiteEquiv₁_apply : ∀ j : Fin g₁, (siteEquiv₁ j).1 = p₁ j := fun _ => rfl
      -- Extract `r₂ : r₁.Outlet → TowerStage .uncapped` from `kid o`:
      have hex_r₂ : ∀ o : r₁.Outlet,
          ∃ r₂_o : TowerStage .uncapped,
            kid o = Tower.attach r₂_o (fun o₂ => Tower.terminal (r₂_o.outletCircle o₂)) ∧
            r₂_o.surface.sites =
              oaiHandleSites_scaled_A9 (g₂ (siteEquiv₁.symm o.1.1) o.1.2)
                (hg₂ (siteEquiv₁.symm o.1.1) o.1.2) (1 / 8) (by norm_num) (by norm_num) := by
        intro o
        have hlo := hLevKid o
        let j := siteEquiv₁.symm o.1.1
        let f := o.1.2
        have hmem_j : p₁ j ∈ r₁.surface.sites.sites := by
          rw [← hsiteEquiv₁_apply j]; exact (siteEquiv₁ j).2
        have ho_eq : o = ⟨(⟨p₁ j, hmem_j⟩, f), Or.inl rfl⟩ := by
          apply Subtype.ext; apply Prod.ext
          · apply Subtype.ext
            change o.1.1.1 = p₁ j
            rw [← hsiteEquiv₁_apply j]
            exact congrArg Subtype.val (siteEquiv₁.apply_symm_apply o.1.1).symm
          · rfl
        have hm := hMatchKid j f hmem_j
        rw [← ho_eq] at hm
        cases hko : kid o with
        | terminal g =>
          rw [hko] at hlo; simp [Tower.HasLevels] at hlo
        | attach r₂_o kid₂ =>
          rename_i m₂
          cases m₂ with
          | partiallyCapped =>
            rw [hko] at hlo; simp [Tower.HasLevels] at hlo
          | uncapped =>
            rw [hko] at hm
            obtain ⟨hs₂, hkid₂⟩ := hm
            refine ⟨r₂_o, ?_, hs₂⟩
            congr 1; funext o₂; exact hkid₂ o₂
      choose r₂ hkid_eq hSites₂_raw using hex_r₂
      -- Identify `B_std.tower` with `Tower.attach r₁ (fun o => Tower.attach (r₂ o) ...)`:
      let bodyT : Tower :=
        Tower.attach r₁ (fun o => Tower.attach (r₂ o) (fun o₂ => Tower.terminal ((r₂ o).outletCircle o₂)))
      have hbodyT_eq : B_std.tower = bodyT := by
        rw [hT_eq]; dsimp only [bodyT]; congr 1; funext o; exact hkid_eq o
      have hkid_supp (o : r₁.Outlet) : (kid o).support = (r₂ o).support := by
        rw [hkid_eq o, Tower.support, union_eq_left]
        exact iUnion_subset fun o₂ => ((r₂ o).tips o₂).trans (r₂ o).nostrict
      have hkid_int (o : r₁.Outlet) : (kid o).interiorSupport = (r₂ o).interiorSupport := by
        rw [Tower.interiorSupport, hkid_supp o, (r₂ o).interiorSupport_eq]
        rw [hkid_eq o]; rfl
      have hSites₂ : ∀ (j : Fin g₁) (f : TorusFactor),
          (r₂ (uncappedOutlet_A8 r₁ (siteEquiv₁ j) f)).surface.sites =
            oaiHandleSites_scaled_A9
              (stage2SurfaceOf_ST G j f).toThickened.genus
              (stage2SurfaceOf_ST G j f).genus_pos
              (1 / 8) (by norm_num) (by norm_num) := by
        intro j f
        have h := hSites₂_raw (uncappedOutlet_A8 r₁ (siteEquiv₁ j) f)
        have hsym : siteEquiv₁.symm (uncappedOutlet_A8 r₁ (siteEquiv₁ j) f).1.1 = j :=
          siteEquiv₁.symm_apply_apply j
        have hf : (uncappedOutlet_A8 r₁ (siteEquiv₁ j) f).1.2 = f := rfl
        rw [hsym, hf] at h
        exact h
      let siteEquiv₂ : ∀ (j : Fin g₁) (f : TorusFactor),
          Fin (stage2SurfaceOf_ST G j f).toThickened.genus ≃
            (r₂ (uncappedOutlet_A8 r₁ (siteEquiv₁ j) f)).surface.sites.sites := fun j f =>
        (oaiHandleSites_scaled_A9_equiv
          (stage2SurfaceOf_ST G j f).toThickened.genus
          (stage2SurfaceOf_ST G j f).genus_pos
          (1 / 8) (by norm_num) (by norm_num)).trans
          (Equiv.subtypeEquiv (Equiv.refl ScaledDisk) (fun x => by rw [hSites₂ j f]; rfl))
      -- Step 2: Build Stage-1 intrinsic embedding `E₁_A9` with `stage1NormBridge_ST`.
      obtain ⟨s_im₁, θ₁, hθ₁⟩ := exists_stage1NormBridge_oaiEuc2Iso_ST
      let N_in₁ : ℂ → Euc2 := fun w => WithLp.toLp 2 ![w.re, (if s_im₁ then (1 : ℝ) else -1) * w.im]
      obtain ⟨E₁_A9⟩ := exists_intrinsic_oai_stage_embedding_A9 G.stage1
        (1 / 8) (by norm_num) (by norm_num) false
        (G_outer := id)
        contDiffOn_id (fun _ _ => rfl) (fun _ _ _ => rfl) (injOn_id _)
        (fun z _ => by rw [fderiv_id]; exact Function.bijective_id)
        (R_v := 1 / 2) (by norm_num)
        (N_norm := stage1NormBridge_ST s_im₁ θ₁) (N_in := N_in₁)
        (stage1NormBridge_ST_contDiff s_im₁ θ₁).contDiffOn
        (stage1NormBridge_ST_zero s_im₁ θ₁)
        (fun r hr w _ => stage1NormBridge_ST_eq_in s_im₁ θ₁ hr w)
        (fun r w hw => stage1NormBridge_ST_norm_le_one s_im₁ θ₁ r hw)
        (fun r w _ => stage1NormBridge_ST_bijective_fderiv s_im₁ θ₁ r w)
      let E₁ : IntrinsicStageAtlas_ST G.stage1 (1 / 8) (by norm_num) (by norm_num) s_im₁ :=
        E₁_A9.toAtlas_ST
      -- Pull `E₁` back along `r₁.surface`:
      obtain ⟨W₁_raw, Φ₁, hW₁_open, hr₁_sub_W₁, hΦ₁_cd_euc, hΦ₁_bij_euc, hΦ₁_inj_r₁,
        hΦ₁_eq_E₁, hΦ₁_img_E₁, hΦ₁_att_germ, hΦ₁_out_germ⟩ :=
        pullback_by_oai_framedSurface_ST E₁ r₁.surface hSites₁
      have hΦ₁_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ₁ W₁_raw := by
        have hcomp := hΦ₁_cd_euc.comp oaiEuc4ToComplex_A9.symm.contDiff.contMDiff.contMDiffOn
          (fun x (hx : x ∈ W₁_raw) => show oaiEuc4ToComplex_A9 (oaiEuc4ToComplex_A9.symm x) ∈ W₁_raw by
            rwa [ContinuousLinearEquiv.apply_symm_apply])
        refine hcomp.congr fun x _ =>
          (congrArg Φ₁ (oaiEuc4ToComplex_A9.apply_symm_apply x)).symm
      have hΦ₁_bij : ∀ z ∈ W₁_raw, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ₁ z) ∘ Φ₁) z) := by
        intro z hz
        have hval : (Φ₁ ∘ oaiEuc4ToComplex_A9) (oaiComplexToEuc4_A9 z) = Φ₁ z :=
          congrArg Φ₁ (oaiEuc4ToComplex_A9.apply_symm_apply z)
        have hcd_euc : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
            (chartAt Euc4 (Φ₁ z) ∘ (Φ₁ ∘ oaiEuc4ToComplex_A9)) (oaiComplexToEuc4_A9 z) :=
          ((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := Φ₁ z)).contMDiffAt
            ((chartAt Euc4 (Φ₁ z)).open_source.mem_nhds (hval.symm ▸ mem_chart_source Euc4 (Φ₁ z)))).comp
            (oaiComplexToEuc4_A9 z)
            (hΦ₁_cd_euc.contMDiffAt ((hW₁_open.preimage oaiEuc4ToComplex_A9.continuous).mem_nhds
              (show oaiEuc4ToComplex_A9 (oaiComplexToEuc4_A9 z) ∈ W₁_raw by
                simpa [oaiComplexToEuc4_A9] using hz)))
        have hdiff := (contMDiffAt_iff_contDiffAt.mp hcd_euc).differentiableAt (by simp)
        have hfn : chartAt Euc4 (Φ₁ z) ∘ Φ₁ =
            (chartAt Euc4 (Φ₁ z) ∘ (Φ₁ ∘ oaiEuc4ToComplex_A9)) ∘ ⇑oaiEuc4ToComplex_A9.symm := by
          funext x; simp only [Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply]
        have hcomp := (hdiff.hasFDerivAt.comp z oaiEuc4ToComplex_A9.symm.hasFDerivAt).fderiv
        rw [hfn, hcomp]
        exact (hΦ₁_bij_euc z hz).comp oaiEuc4ToComplex_A9.symm.bijective
      -- Restrict `Φ₁` to an open neighborhood `W₁` of `r₁.surface.image` on which `Φ₁` is injective
      -- and maps into `U_body`:
      have hΦ₁_r₁_sub_U : Φ₁ '' r₁.surface.image ⊆ U_body := by
        rw [hΦ₁_img_E₁]
        exact E₁_A9.zeroSection_sub_thickening.trans
          (subset_union_left.trans (subset_union_left.trans hBody_sub))
      let W₁_U : Set complexTwoSpace := W₁_raw ∩ Φ₁ ⁻¹' U_body
      have hW₁_U_open : IsOpen W₁_U := hΦ₁_cd.continuousOn.isOpen_inter_preimage hW₁_open hU_open
      have hr₁_sub_W₁U : r₁.surface.image ⊆ W₁_U := fun x hx =>
        ⟨hr₁_sub_W₁ hx, hΦ₁_r₁_sub_U (mem_image_of_mem _ hx)⟩
      obtain ⟨W₁_euc, _, hW₁e_open, hK₁_sub_W₁e, hW₁e_sub_U, hΦ₁_inj_W₁e, _, _, _, _⟩ :=
        exists_open_diffeo_of_compact_injOn
          (hW₁_U_open.preimage oaiEuc4ToComplex_A9.continuous)
          (by
            have heq : oaiEuc4ToComplex_A9 ⁻¹' r₁.surface.image = oaiEuc4ToComplex_A9.symm '' r₁.surface.image := by
              ext z; constructor
              · intro hz; exact ⟨oaiEuc4ToComplex_A9 z, hz, ContinuousLinearEquiv.symm_apply_apply _ _⟩
              · rintro ⟨x, hx, rfl⟩; simpa using hx
            rw [heq]; exact r₁.surface.isCompact_image.image oaiEuc4ToComplex_A9.symm.continuous)
          (preimage_mono hr₁_sub_W₁U)
          (hΦ₁_cd_euc.mono (preimage_mono inter_subset_left))
          (fun z hz => by
            have h1 := hΦ₁_bij_euc (oaiEuc4ToComplex_A9 z) hz.1
            simpa [oaiComplexToEuc4_A9] using h1)
          (fun x hx y hy hEq => oaiEuc4ToComplex_A9.injective (hΦ₁_inj_r₁ hx hy hEq))
      let W₁ : Set complexTwoSpace := oaiEuc4ToComplex_A9.symm ⁻¹' W₁_euc
      have hW₁_o : IsOpen W₁ := hW₁e_open.preimage oaiEuc4ToComplex_A9.symm.continuous
      have hW₁_sub_raw : W₁ ⊆ W₁_raw := fun x hx => by simpa using (hW₁e_sub_U hx).1
      have hW₁_img_U : Φ₁ '' W₁ ⊆ U_body := by
        rintro _ ⟨x, hx, rfl⟩; simpa using (hW₁e_sub_U hx).2
      have hr₁_sub_W₁' : r₁.surface.image ⊆ W₁ := fun x hx =>
        hK₁_sub_W₁e (by simpa using hx)
      have hΦ₁_inj_W₁ : InjOn Φ₁ W₁ := fun x hx y hy hEq =>
        oaiEuc4ToComplex_A9.symm.injective (hΦ₁_inj_W₁e hx hy (by simpa using hEq))
      -- Step 3: Extract `t₀_in ∈ (7/8, 1)`, `R_col > 1`, `R_in ∈ (0, 1/4)` around `attachingCircle`!
      have hAtt_germ_id : SameBoundaryGerm r₁.surface.attachingBoundary.chart id := by
        have h := B_std.attaching_germ
        rw [hT_eq] at h; exact h
      have hStage1_disj_s2 : ∀ o : r₁.Outlet,
          Disjoint (G.stage1.baseMap '' (handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc2)‖ = 1}))
            ((stage2SurfaceOf_ST G (siteEquiv₁.symm o.1.1) o.1.2).toThickened.thickening ∪
              G.stage1.torusMap (siteEquiv₁.symm o.1.1) '' modelPuncturedTorus4D) := by
        intro o
        let j := siteEquiv₁.symm o.1.1
        have hsub_base : G.stage1.baseMap '' (handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc2)‖ = 1}) ⊆
            G.stage1.baseMap '' (handleToEuc4 '' puncturedDiscBase g₁ hg₁) := by
          refine image_mono (image_mono fun p hp => ?_)
          have hp1 : ‖(p.1 : Euc2)‖ = 1 := hp
          exact outerAnnulus_subset_puncturedDiscBase g₁ hg₁ (by change (1 / 4 : ℝ) ≤ ‖(p.1 : Euc2)‖; linarith)
        have hdisj_tor : Disjoint
            (G.stage1.baseMap '' (handleToEuc4 '' {p : StandardHandle | ‖(p.1 : Euc2)‖ = 1}))
            (G.stage1.torusMap j '' modelPuncturedTorus4D) := by
          rw [Set.disjoint_left]
          rintro y ⟨_, ⟨p, hp1, rfl⟩, rfl⟩ htor
          have hp1' : ‖(p.1 : Euc2)‖ = 1 := hp1
          have hp_mem : G.stage1.baseMap (handleToEuc4 p) ∈
              G.stage1.baseMap '' (handleToEuc4 '' punctureSeam g₁ j) := by
            rw [← G.stage1.base_inter_torus j]
            exact ⟨hsub_base ⟨_, ⟨p, hp1, rfl⟩, rfl⟩, htor⟩
          rcases hp_mem with ⟨_, ⟨q, hq_seam, rfl⟩, hEq⟩
          have hpq := handleToEuc4_inj_ST
            (G.stage1.injOn_base
              (mem_image_of_mem _ (outerAnnulus_subset_puncturedDiscBase g₁ hg₁ (by change (1 / 4 : ℝ) ≤ ‖(p.1 : Euc2)‖; linarith)))
              (mem_image_of_mem _ (fun j' => by
                by_cases hjj : j' = j
                · subst hjj; exact le_of_eq hq_seam.symm
                · have hdisj_b := punctureBall_disjoint_ST hg₁ hjj
                  have hq_in : q.1.1 ∈ closedBall (punctureCenter g₁ j) (punctureRadius g₁) :=
                    mem_closedBall_iff_norm.mpr hq_seam.le
                  by_contra hlt
                  exact Set.disjoint_left.mp hdisj_b
                    (mem_closedBall_iff_norm.mpr (le_of_not_ge hlt)) hq_in)) hEq.symm)
          have hq_lt := punctureBall_norm_lt_quarter hg₁ j hq_seam.le
          rw [← hpq] at hq_lt
          linarith
        refine disjoint_union_right.mpr ⟨?_, hdisj_tor⟩
        rw [Set.disjoint_left]
        rintro y ⟨_, ⟨p, hp1, rfl⟩, rfl⟩ hs2
        have hy_s1 : G.stage1.baseMap (handleToEuc4 p) ∈ G.stage1.toThickened.thickening := by
          rw [G.stage1.thickening_eq]; exact Or.inl (hsub_base ⟨_, ⟨p, hp1, rfl⟩, rfl⟩)
        have hbasis_sub_tor : (stage2SurfaceOf_ST G j o.1.2).toThickened.thickening ∩ G.stage1.toThickened.thickening ⊆
            G.stage1.torusMap j '' modelPuncturedTorus4D := by
          cases hf : o.1.2 with
          | first =>
            dsimp only [stage2SurfaceOf_ST]; rw [G.stage2A_inter_stage1 j]
            exact (G.stage1.basisA_subset_bdry j).trans sdiff_subset
          | second =>
            dsimp only [stage2SurfaceOf_ST]; rw [G.stage2B_inter_stage1 j]
            exact (G.stage1.basisB_subset_bdry j).trans sdiff_subset
        exact Set.disjoint_left.mp hdisj_tor ⟨_, ⟨p, hp1, rfl⟩, rfl⟩ (hbasis_sub_tor ⟨hs2, hy_s1⟩)
      -- Closed set of Stage-2 + Stage-1-torus carrier avoided near `attachingCircle`:
      let K_s2tor : Set M :=
        ⋃ o : r₁.Outlet,
          ((stage2SurfaceOf_ST G (siteEquiv₁.symm o.1.1) o.1.2).toThickened.thickening ∪
            G.stage1.torusMap (siteEquiv₁.symm o.1.1) '' modelPuncturedTorus4D)
      have hK_s2tor_cl : IsClosed K_s2tor := by
        refine isClosed_iUnion_of_finite fun o => IsClosed.union ?_ ?_
        · exact (stage2SurfaceOf_ST G (siteEquiv₁.symm o.1.1) o.1.2).toThickened.isCompact_thickening.isClosed
        · have hcpt : IsCompact modelPuncturedTorus4D := by
            let _ : CompactSpace BoundaryS1 := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
            let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
            have hcl : IsClosed torusPunctured2D :=
              isClosed_le continuous_const
                ((((continuous_subtype_val.comp continuous_fst).sub continuous_const).norm.pow 2).add
                  (((continuous_subtype_val.comp continuous_snd).sub continuous_const).norm.pow 2))
            refine (hcl.isCompact.prod isCompact_univ).image ?_
            have h0 : Continuous (fun p : (BoundaryS1 × BoundaryS1) × ClosedD2 => (p.2.1 : Euc2) 0) :=
              (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp (continuous_subtype_val.comp continuous_snd)
            have h1 : Continuous (fun p : (BoundaryS1 × BoundaryS1) × ClosedD2 => (p.2.1 : Euc2) 1) :=
              (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp (continuous_subtype_val.comp continuous_snd)
            have hθc : Continuous (fun p : (BoundaryS1 × BoundaryS1) × ClosedD2 => (p.1.1 : Euc2)) :=
              continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
            have hφc : Continuous (fun p : (BoundaryS1 × BoundaryS1) × ClosedD2 => (p.1.2 : Euc2)) :=
              continuous_subtype_val.comp (continuous_snd.comp continuous_fst)
            exact continuous_euc2ProdToEuc4.comp
              (((continuous_const.add (continuous_const.mul h0)).smul hθc).prodMk
                ((continuous_const.add (continuous_const.mul h1)).smul hφc))
          exact (hcpt.image_of_continuousOn
            ((G.stage1.contMDiffOn_torusMap _).continuousOn.mono (G.stage1.torus_subset_dom _))).isClosed
      have hAtt_nhd : {z : complexTwoSpace |
          z ∈ W₁ ∧ z.1 ∈ E₁.O_base ∧ z.2 ∈ ball (0 : ℂ) (min (1 / 2) E₁.R_dom) ∧
          r₁.surface.attachingBoundary.chart z = z ∧
          Φ₁ (r₁.surface.attachingBoundary.chart z) = E₁.Ψ (C₁.thickenedBase z) ∧
          Φ₁ z ∉ K_s2tor} ∈ 𝓝ˢ attachingCircle := by
        have hAtt_eq_supp : attachingCircle = r₁.surface.attachingBoundary.support := by
          rw [← standardFramedCircle_A8_support, ← hAtt_germ_id.framedCircle_image_eq]
        have h1 : W₁ ∈ 𝓝ˢ attachingCircle :=
          hW₁_o.mem_nhdsSet.mpr (hAtt_eq_supp ▸ r₁.surface.attachingBoundary_subset_image.trans hr₁_sub_W₁')
        have h2 : E₁.O_base ×ˢ ball (0 : ℂ) (min (1 / 2) E₁.R_dom) ∈ 𝓝ˢ attachingCircle := by
          refine (E₁.open_O_base.prod isOpen_ball).mem_nhdsSet.mpr ?_
          rintro ⟨z, w⟩ hzw
          rw [attachingCircle_iff] at hzw
          refine ⟨E₁.puncturedDisk_sub_O_base ?_, ?_⟩
          · exact C₁.unitCircle_subset_puncturedDisk (mem_unitCircleSet.mpr hzw.1)
          · rw [hzw.2]; exact mem_ball_self (lt_min (by norm_num) E₁.R_dom_pos)
        have h3 : {z | r₁.surface.attachingBoundary.chart z = z} ∈ 𝓝ˢ attachingCircle := hAtt_germ_id
        have h4 : {z | Φ₁ (r₁.surface.attachingBoundary.chart z) = E₁.Ψ (C₁.thickenedBase z)} ∈
            𝓝ˢ attachingCircle := hΦ₁_att_germ
        have h5 : W₁ ∩ Φ₁ ⁻¹' K_s2torᶜ ∈ 𝓝ˢ attachingCircle := by
          refine ((hΦ₁_cd.mono hW₁_sub_raw).continuousOn.isOpen_inter_preimage hW₁_o
            hK_s2tor_cl.isOpen_compl).mem_nhdsSet.mpr ?_
          rintro z hz
          have hz_W₁ : z ∈ W₁ := mem_of_mem_nhds (mem_nhdsSet_iff_forall.mp h1 z hz)
          refine ⟨hz_W₁, ?_⟩
          have hz_att := attachingCircle_iff.mp hz
          have hz_id : r₁.surface.attachingBoundary.chart z = z :=
            (mem_of_mem_nhds (mem_nhdsSet_iff_forall.mp h3 z hz) : z ∈ _)
          have hz_eq : Φ₁ z = E₁.Ψ (C₁.thickenedBase z) := by
            have h4z : Φ₁ (r₁.surface.attachingBoundary.chart z) = E₁.Ψ (C₁.thickenedBase z) :=
              (mem_of_mem_nhds (mem_nhdsSet_iff_forall.mp h4 z hz) : z ∈ _)
            rwa [hz_id] at h4z
          have hz_O := mem_of_mem_nhds (mem_nhdsSet_iff_forall.mp h2 z hz)
          have hbase_eq : Φ₁ z = G.stage1.baseMap (euc2ProdToEuc4 (oaiEuc2Iso.symm z.1, 0)) := by
            rw [hz_eq]
            have hE := E₁_A9.outer_base_eq z.1 (by linarith [hz_att.1]) hz_O.1 z.2
              (mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hz_O.2).trans_le (min_le_right _ _)))
            change E₁_A9.Ψ (C₁.planeInclusion z.1, z.2) = _
            dsimp only [C₁]
            dsimp only [Bool.false_eq_true, ↓reduceIte, id_eq] at hE
            simpa [hz_att.2, stage1NormBridge_ST_zero] using hE
          rw [mem_preimage, mem_compl_iff, hbase_eq]
          intro hmem
          rcases mem_iUnion.mp hmem with ⟨o, ho⟩
          let p : StandardHandle :=
            (⟨oaiEuc2Iso.symm z.1, mem_closedBall_zero_iff.mpr (by rw [LinearIsometryEquiv.norm_map, hz_att.1])⟩,
             ⟨0, mem_closedBall_self zero_le_one⟩)
          exact Set.disjoint_left.mp (hStage1_disj_s2 o)
            ⟨handleToEuc4 p, ⟨p, by change ‖oaiEuc2Iso.symm z.1‖ = 1; rw [LinearIsometryEquiv.norm_map, hz_att.1], rfl⟩, rfl⟩ ho
        filter_upwards [h1, h2, h3, h4, h5] with z hz1 hz2 hz3 hz4 hz5
        exact ⟨hz1, hz2.1, hz2.2, hz3, hz4, hz5.2⟩
      obtain ⟨δ_att, hδ_att_pos, hδ_att_lt, hAnn_box⟩ :=
        exists_annular_box_of_mem_nhdsSet_ST hAtt_nhd
      let δ_c : ℝ := min (min δ_att (1 / 16)) (1 / 8)
      have hδc_pos : 0 < δ_c := lt_min (lt_min hδ_att_pos (by norm_num)) (by norm_num)
      have hδc_le : δ_c ≤ δ_att := (min_le_left _ _).trans (min_le_left _ _)
      have hδc_lt16 : δ_c ≤ 1 / 16 := (min_le_left _ _).trans (min_le_right _ _)
      let t₀_in : ℝ := 1 - δ_c / 2
      let R_col : ℝ := 1 + δ_c / 2
      let R_in : ℝ := δ_c / 2
      have ht₀_gt : 7 / 8 < t₀_in := by dsimp [t₀_in]; linarith
      have ht₀_lt : t₀_in < 1 := by dsimp [t₀_in]; linarith
      have hRcol_gt1 : 1 < R_col := by dsimp [R_col]; linarith
      have hRin_pos : 0 < R_in := by dsimp [R_in]; linarith
      have hRin_ltq : R_in < 1 / 4 := by dsimp [R_in]; linarith
      have hbox_mem (z : complexTwoSpace) (hlo : t₀_in ≤ ‖z.1‖) (hhi : ‖z.1‖ ≤ R_col)
          (hw : ‖z.2‖ ≤ R_in) :
          z ∈ W₁ ∧ z.1 ∈ E₁.O_base ∧ z.2 ∈ ball (0 : ℂ) (min (1 / 2) E₁.R_dom) ∧
          r₁.surface.attachingBoundary.chart z = z ∧
          Φ₁ (r₁.surface.attachingBoundary.chart z) = E₁.Ψ (C₁.thickenedBase z) ∧
          Φ₁ z ∉ K_s2tor := by
        apply hAnn_box z
        · dsimp [t₀_in] at hlo; linarith
        · dsimp [R_col] at hhi; linarith
        · dsimp [R_in] at hw; linarith
      have hCol_sub_W₁ : closedAnnularCollarSet_A8 R_col ⊆ W₁ := fun z hz =>
        (hbox_mem z (by linarith [hz.1]) hz.2.1 (by rw [hz.2.2, norm_zero]; exact hRin_pos.le)).1
      have hCol_eq_base : ∀ z : ℂ, 1 ≤ ‖z‖ → ‖z‖ ≤ R_col →
          Φ₁ (z, 0) = G.stage1.baseMap (euc2ProdToEuc4 (oaiEuc2Iso.symm z, 0)) := by
        intro z h1 hR
        have hb := hbox_mem (z, 0) (by linarith) hR (by rw [norm_zero]; exact hRin_pos.le)
        have h1' : Φ₁ (z, 0) = E₁.Ψ (C₁.thickenedBase (z, 0)) := by
          have := hb.2.2.2.2.1; rwa [hb.2.2.2.1] at this
        rw [h1']
        have hE := E₁_A9.outer_base_eq z (by linarith) hb.2.1 0
          (mem_ball_self E₁.R_dom_pos)
        simpa [E₁, IntrinsicOAIStageEmbedding_A9.toAtlas_ST, C₁, HandleSites.thickenedBase,
          stage1NormBridge_ST_zero] using hE
      have hIn_eq_base : ∀ (u v : Euc2), t₀_in ≤ ‖u‖ → ‖u‖ ≤ 1 → ‖v‖ ≤ 1 →
          let z : complexTwoSpace := (oaiEuc2Iso u, R_in • oaiEuc2Iso v)
          z ∈ W₁ ∧ r₁.surface.attachingBoundary.chart z = z ∧
            Φ₁ z = G.stage1.baseMap (euc2ProdToEuc4 (u, (2 * R_in) • v)) := by
        intro u v hlo hhi hv z
        have hz1 : ‖z.1‖ = ‖u‖ := LinearIsometryEquiv.norm_map oaiEuc2Iso u
        have hz2 : ‖z.2‖ ≤ R_in := by
          change ‖R_in • oaiEuc2Iso v‖ ≤ R_in
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hRin_pos, LinearIsometryEquiv.norm_map]
          nlinarith
        have hb := hbox_mem z (by linarith) (by linarith) hz2
        refine ⟨hb.1, hb.2.2.2.1, ?_⟩
        have h1' : Φ₁ z = E₁.Ψ (C₁.thickenedBase z) := by
          have := hb.2.2.2.2.1; rwa [hb.2.2.2.1] at this
        rw [h1']
        have hE := E₁_A9.outer_base_eq z.1 (by linarith) hb.2.1 z.2
          (mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hb.2.2.1).trans_le (min_le_right _ _)))
        have hbridge : stage1NormBridge_ST s_im₁ θ₁ ‖z.1‖ z.2 = (2 * R_in) • v := by
          rw [stage1NormBridge_ST_eq_outer s_im₁ θ₁ (by linarith)]
          rw [hθ₁ z.2]
          change (2 : ℝ) • oaiEuc2Iso.symm (R_in • oaiEuc2Iso v) = (2 * R_in) • v
          rw [map_smul, oaiEuc2Iso.symm_apply_apply, smul_smul]
        rw [hbridge] at hE
        dsimp only [Bool.false_eq_true, ↓reduceIte, id_eq] at hE
        have hsym_u : oaiEuc2Iso.symm z.1 = u := oaiEuc2Iso.symm_apply_apply u
        rw [hsym_u] at hE
        exact hE
      -- Step 4: Build Stage-2 intrinsic atlases `E₂ o` via `exists_stage2_atlas_ST` and pull back along `r₂ o`!
      have hE₁_base_disj : ∀ (j : Fin g₁),
          ∀ z ∈ C₁.puncturedDisk, ∀ (θφ : BoundaryS1 × BoundaryS1) (v : Euc2),
            θφ ∈ torusPunctured2D →
            1 < ‖θφ.1.1 - torusBaseE0‖ ^ 2 + ‖θφ.2.1 - torusBaseE0‖ ^ 2 →
            ‖v‖ ≤ 1 → v ≠ 0 →
            E₁.Ψ (C₁.planeInclusion z, 0) ≠ G.stage1.torusMap j (torusThickMap θφ.1.1 θφ.2.1 v) := by
        intro j z hz θφ v hθφ hdist hv _ hEq
        exact baseMap_disj_torusMap_far_ST G.stage1 j (E₁_A9.zeroSection_base_sub z hz)
          hθφ hdist hv hEq
      have hex_E₂ (j : Fin g₁) (f : TorusFactor) :
          let S₂ := stage2SurfaceOf_ST G j f
          let side : Bool := match f with | .first => false | .second => true
          let s_im₂ : Bool := stage2OutImSign_ST side (E₁.oriPos j) s_im₁
          let C₂ := oaiHandleSites_scaled_A9 S₂.toThickened.genus S₂.genus_pos (1 / 8) (by norm_num) (by norm_num)
          ∃ E₂ : IntrinsicStageAtlas_ST S₂ (1 / 8) (by norm_num) (by norm_num) s_im₂,
            (E₂.Ψ ∘ C₂.thickenedBase =ᶠ[𝓝ˢ attachingCircle] E₁.Ψ ∘ C₁.outletChart (p₁ j) f 1) ∧
            (E₂.Ψ '' C₂.zeroSection ⊆ S₂.toThickened.thickening ∪ G.stage1.torusMap j '' modelPuncturedTorus4D) ∧
            Disjoint (E₂.Ψ '' (C₂.interior ×ˢ ({(0 : ℂ)} : Set ℂ))) (E₁.Ψ '' C₁.zeroSection) ∧
            (∀ x ∈ C₂.interior ×ˢ ({(0 : ℂ)} : Set ℂ),
              E₂.Ψ x ∈ S₂.toThickened.thickening ∨
              ∃ (θφ : BoundaryS1 × BoundaryS1) (v : Euc2),
                θφ ∈ torusPunctured2D ∧
                1 < ‖θφ.1.1 - torusBaseE0‖ ^ 2 + ‖θφ.2.1 - torusBaseE0‖ ^ 2 ∧
                ‖v‖ ≤ 1 ∧ (if side then v 0 < 0 else 0 < v 0) ∧
                E₂.Ψ x = G.stage1.torusMap j (torusThickMap θφ.1.1 θφ.2.1 v)) ∧
            (∀ z ∈ C₂.puncturedDisk, E₂.Ψ (C₂.planeInclusion z,0) ∈
              S₂.baseMap '' (handleToEuc4 '' puncturedDiscBase S₂.toThickened.genus S₂.genus_pos) ∪
                G.stage1.torusMap j '' modelPuncturedTorus4D) := by
        intro S₂ side s_im₂ C₂
        have hInter : S₂.toThickened.thickening ∩ G.stage1.toThickened.thickening =
            Set.range (match f with | .first => G.stage1.toThickened.basisA j | .second => G.stage1.toThickened.basisB j).map := by
          cases f
          · exact G.stage2A_inter_stage1 j
          · exact G.stage2B_inter_stage1 j
        have hDisj : Disjoint (E₁.Ψ '' C₁.zeroSection)
            (S₂.toThickened.thickening \ Set.range (match f with | .first => G.stage1.toThickened.basisA j | .second => G.stage1.toThickened.basisB j).map) := by
          rw [Set.disjoint_left]
          intro y hy1 hy2
          have hy_s1 : y ∈ G.stage1.toThickened.thickening := E₁_A9.zeroSection_sub_thickening hy1
          exact hy2.2 (hInter ▸ ⟨hy2.1, hy_s1⟩)
        exact exists_stage2_atlas_with_base_sector_ST G.stage1 E₁ j f S₂ hInter hDisj (hE₁_base_disj j)
      choose E₂_jf hE₂_col hE₂_sub hE₂_disj1 hE₂_class hE₂_base using hex_E₂
      -- Pull back each `E₂_jf` along `(r₂ o).surface`:
      have hex_pull₂ (o : r₁.Outlet) :
          let j := siteEquiv₁.symm o.1.1
          let f := o.1.2
          let S₂ := stage2SurfaceOf_ST G j f
          let C₂ := oaiHandleSites_scaled_A9 S₂.toThickened.genus S₂.genus_pos (1 / 8) (by norm_num) (by norm_num)
          ∃ (W₂ : Set complexTwoSpace) (Φ₂ : complexTwoSpace → M),
            IsOpen W₂ ∧
            (r₂ o).surface.image ⊆ W₂ ∧
            ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ₂ W₂ ∧
            (∀ z ∈ W₂, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ₂ z) ∘ Φ₂) z)) ∧
            InjOn Φ₂ (r₂ o).surface.image ∧
            Φ₂ '' W₂ ⊆ U_body ∧
            (Φ₂ '' (r₂ o).interiorSupport = (E₂_jf j f).Ψ '' (C₂.interior ×ˢ ({(0 : ℂ)} : Set ℂ))) ∧
            (Φ₂ '' (r₂ o).surface.image ⊆ S₂.toThickened.thickening ∪ G.stage1.torusMap j '' modelPuncturedTorus4D) ∧
            (∀ i : Height2CapIndex G, Disjoint (swarmCapSector G i false) (Φ₂ '' (r₂ o).surface.image)) ∧
            (Φ₂ =ᶠ[𝓝ˢ (r₁.outletCircle o).support] Φ₁) ∧
            (∀ (l : Fin S₂.toThickened.genus) (f₂ : TorusFactor),
              let p₂ := oaiHandleSite_scaled_A9 S₂.toThickened.genus S₂.genus_pos (1 / 8) (by norm_num) l
              let hS2o : (r₂ o).surface.sites = C₂ := hSites₂_raw o
              let o₂ : (r₂ o).surface.Outlet := (⟨p₂, hS2o.symm ▸ ⟨l, rfl⟩⟩, f₂)
              Φ₂ ∘ ((r₂ o).surface.outgoingBoundary o₂).chart =ᶠ[𝓝ˢ attachingCircle]
                (E₂_jf j f).Ψ ∘ C₂.outletChart p₂ f₂ 1) := by
        intro j f S₂ C₂
        have hS2o : (r₂ o).surface.sites = C₂ := hSites₂_raw o
        obtain ⟨W₂_raw, Φ₂, hW₂_o, hr₂_sub, hΦ₂_cd_euc, hΦ₂_bij_euc, hΦ₂_inj,
          hΦ₂_eq, hΦ₂_img, hΦ₂_att, hΦ₂_out⟩ :=
          pullback_by_oai_framedSurface_ST (E₂_jf j f) (r₂ o).surface hS2o
        have hΦ₂_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ₂ W₂_raw := by
          have hcomp := hΦ₂_cd_euc.comp oaiEuc4ToComplex_A9.symm.contDiff.contMDiff.contMDiffOn
            (fun x (hx : x ∈ W₂_raw) => show oaiEuc4ToComplex_A9 (oaiEuc4ToComplex_A9.symm x) ∈ W₂_raw by
              rwa [ContinuousLinearEquiv.apply_symm_apply])
          refine hcomp.congr fun x _ =>
            (congrArg Φ₂ (oaiEuc4ToComplex_A9.apply_symm_apply x)).symm
        have hΦ₂_bij : ∀ z ∈ W₂_raw, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ₂ z) ∘ Φ₂) z) := by
          intro z hz
          have hval : (Φ₂ ∘ oaiEuc4ToComplex_A9) (oaiComplexToEuc4_A9 z) = Φ₂ z :=
            congrArg Φ₂ (oaiEuc4ToComplex_A9.apply_symm_apply z)
          have hcd_euc : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
              (chartAt Euc4 (Φ₂ z) ∘ (Φ₂ ∘ oaiEuc4ToComplex_A9)) (oaiComplexToEuc4_A9 z) :=
            ((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := Φ₂ z)).contMDiffAt
              ((chartAt Euc4 (Φ₂ z)).open_source.mem_nhds (hval.symm ▸ mem_chart_source Euc4 (Φ₂ z)))).comp
              (oaiComplexToEuc4_A9 z)
              (hΦ₂_cd_euc.contMDiffAt ((hW₂_o.preimage oaiEuc4ToComplex_A9.continuous).mem_nhds
                (show oaiEuc4ToComplex_A9 (oaiComplexToEuc4_A9 z) ∈ W₂_raw by
                  simpa [oaiComplexToEuc4_A9] using hz)))
          have hdiff := (contMDiffAt_iff_contDiffAt.mp hcd_euc).differentiableAt (by simp)
          have hfn : chartAt Euc4 (Φ₂ z) ∘ Φ₂ =
              (chartAt Euc4 (Φ₂ z) ∘ (Φ₂ ∘ oaiEuc4ToComplex_A9)) ∘ ⇑oaiEuc4ToComplex_A9.symm := by
            funext x; simp only [Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply]
          have hcomp := (hdiff.hasFDerivAt.comp z oaiEuc4ToComplex_A9.symm.hasFDerivAt).fderiv
          rw [hfn, hcomp]
          exact (hΦ₂_bij_euc z hz).comp oaiEuc4ToComplex_A9.symm.bijective
        have hΦ₂_img_sub : Φ₂ '' (r₂ o).surface.image ⊆
            S₂.toThickened.thickening ∪ G.stage1.torusMap j '' modelPuncturedTorus4D :=
          hΦ₂_img.symm ▸ hE₂_sub j f
        have hΦ₂_img_U : Φ₂ '' (r₂ o).surface.image ⊆ U_body := by
          refine hΦ₂_img_sub.trans (union_subset ?_ ?_)
          · dsimp only [S₂, stage2SurfaceOf_ST, f]
            cases o.1.2
            · exact (subset_iUnion (fun j' => (G.stage2A j').toThickened.thickening) j).trans
                (subset_union_right.trans (subset_union_left.trans hBody_sub))
            · exact (subset_iUnion (fun j' => (G.stage2B j').toThickened.thickening) j).trans
                (subset_union_right.trans hBody_sub)
          · intro y hy
            exact (subset_union_left.trans (subset_union_left.trans hBody_sub))
              (G.stage1.thickening_eq ▸ Or.inr (mem_iUnion.mpr ⟨j, hy⟩))
        let W₂ : Set complexTwoSpace := W₂_raw ∩ Φ₂ ⁻¹' U_body
        have hW₂_open : IsOpen W₂ := hΦ₂_cd.continuousOn.isOpen_inter_preimage hW₂_o hU_open
        have hInt_eq : Φ₂ '' (r₂ o).interiorSupport = (E₂_jf j f).Ψ '' (C₂.interior ×ˢ ({(0 : ℂ)} : Set ℂ)) := by
          have hr₂_int : (r₂ o).interiorSupport = (r₂ o).surface.interiorImage := by
            rw [(r₂ o).interiorSupport_eq, (r₂ o).support_of_single_sheet (by simp)]; rfl
          rw [hr₂_int]
          exact interiorImage_eq_zeroSection_interior_ST (r₂ o).surface hS2o Φ₂ (E₂_jf j f).Ψ hΦ₂_eq
        -- Match `Φ₂ =ᶠ[𝓝ˢ (r₁.outletCircle o).support] Φ₁`:
        have hGerm_match : Φ₂ =ᶠ[𝓝ˢ (r₁.outletCircle o).support] Φ₁ := by
          have hBdy_germ : SameBoundaryGerm (r₂ o).surface.attachingBoundary.chart (r₁.outletCircle o).chart := by
            have h := hAdm1.entry o
            rw [hkid_eq o] at h; exact h
          have h1 : Φ₂ ∘ (r₂ o).surface.attachingBoundary.chart =ᶠ[𝓝ˢ attachingCircle]
              E₁.Ψ ∘ C₁.outletChart (p₁ j) f 1 :=
            hΦ₂_att.trans (hE₂_col j f)
          have h2 : Φ₁ ∘ (r₁.outletCircle o).chart =ᶠ[𝓝ˢ attachingCircle]
              E₁.Ψ ∘ C₁.outletChart (p₁ j) f 1 := by
            have htw : r₁.surface.twists (p₁ j) f = 1 := by
              have hfree := r₁.freeFactorUntwisted (siteEquiv₁ j, f) (Or.inl rfl)
              simpa [FramedSurface.outletRotation, hsiteEquiv₁_apply j] using hfree
            have hraw := hΦ₁_out_germ j f
            dsimp only at hraw
            rw [show r₁.surface.twists (oaiHandleSite_scaled_A9 g₁ hg₁ (1 / 8) (by norm_num) j) f = 1 from htw] at hraw
            have hmem_j : oaiHandleSite_scaled_A9 g₁ hg₁ (1 / 8) (by norm_num) j ∈ r₁.surface.sites.sites :=
              hSites₁.symm ▸ (⟨j, rfl⟩ : oaiHandleSite_scaled_A9 g₁ hg₁ (1 / 8) (by norm_num) j ∈ C₁.sites)
            have hval_eq : (⟨oaiHandleSite_scaled_A9 g₁ hg₁ (1 / 8) (by norm_num) j,
                hmem_j⟩ : r₁.surface.sites.sites) = o.1.1 :=
              Subtype.ext (by
                change p₁ j = o.1.1.1
                rw [← hsiteEquiv₁_apply j]
                exact congrArg Subtype.val (siteEquiv₁.apply_symm_apply o.1.1))
            have ho_eq : ((⟨oaiHandleSite_scaled_A9 g₁ hg₁ (1 / 8) (by norm_num) j,
                hmem_j⟩ : r₁.surface.sites.sites), f) = o.1 :=
              Prod.ext hval_eq rfl
            rw [TowerStage.outletCircle, ← ho_eq]
            exact hraw
          have h3 : Φ₂ ∘ (r₁.outletCircle o).chart =ᶠ[𝓝ˢ attachingCircle]
              Φ₁ ∘ (r₁.outletCircle o).chart := by
            have hleft : Φ₂ ∘ (r₁.outletCircle o).chart =ᶠ[𝓝ˢ attachingCircle]
                Φ₂ ∘ (r₂ o).surface.attachingBoundary.chart :=
              hBdy_germ.symm.fun_comp Φ₂
            exact (hleft.trans h1).trans h2.symm
          obtain ⟨e_c, hAtt_src, _, he_eq⟩ :=
            (r₁.outletCircle o).diffeoOn.extends_to_partialHomeomorph isCompact_attachingCircle
          rw [Filter.EventuallyEq, Filter.eventually_iff, mem_nhdsSet_iff_forall]
          rintro y ⟨x, hx, rfl⟩
          have hx_src : x ∈ e_c.source := hAtt_src hx
          have hyeq : e_c x = (r₁.outletCircle o).chart x := congrFun he_eq x
          have hy_tgt : (r₁.outletCircle o).chart x ∈ e_c.target := hyeq ▸ e_c.map_source hx_src
          have h3x : (Φ₂ ∘ (r₁.outletCircle o).chart) =ᶠ[𝓝 x] (Φ₁ ∘ (r₁.outletCircle o).chart) :=
            mem_nhdsSet_iff_forall.mp h3 x hx
          have hsym_cont : ContinuousAt e_c.symm ((r₁.outletCircle o).chart x) :=
            e_c.symm.continuousOn.continuousAt (e_c.open_target.mem_nhds hy_tgt)
          have hsym_val : e_c.symm ((r₁.outletCircle o).chart x) = x := by
            rw [← hyeq, e_c.left_inv hx_src]
          have hpull := h3x.comp_tendsto (hsym_val ▸ hsym_cont.tendsto)
          filter_upwards [hpull, e_c.open_target.mem_nhds hy_tgt] with z hz hz_tgt
          have hez : (r₁.outletCircle o).chart (e_c.symm z) = z := by
            rw [← congrFun he_eq (e_c.symm z), e_c.right_inv hz_tgt]
          simpa [Function.comp_apply, hez] using hz
        refine ⟨W₂, Φ₂, hW₂_open, fun x hx => ⟨hr₂_sub hx, hΦ₂_img_U (mem_image_of_mem _ hx)⟩,
          hΦ₂_cd.mono inter_subset_left, fun z hz => hΦ₂_bij z hz.1, hΦ₂_inj,
          by rintro _ ⟨x, hx, rfl⟩; exact hx.2, hInt_eq, hΦ₂_img_sub, ?_, hGerm_match, ?_⟩
        · intro i
          rw [hΦ₂_img]
          exact swarm_capSector_disjoint_atlas_upper G j f (E₂_jf j f) (hE₂_sub j f) (hE₂_base j f) i
        · intro l f₂ p₂ _ o₂
          have htw : (r₂ o).surface.twists p₂ f₂ = 1 := by
            have hfree := (r₂ o).freeFactorUntwisted o₂ (Or.inl rfl)
            simpa [FramedSurface.outletRotation, o₂] using hfree
          have hraw := hΦ₂_out l f₂
          dsimp only at hraw ⊢
          rw [show (r₂ o).surface.twists (oaiHandleSite_scaled_A9 S₂.toThickened.genus S₂.genus_pos (1 / 8) (by norm_num) l) f₂ = 1 from htw] at hraw
          exact hraw
      choose W₂ Φ₂ hW₂_open hr₂_sub_W₂ hΦ₂_cd hΦ₂_bij hΦ₂_inj hΦ₂_U hΦ₂_int_eq hΦ₂_img_sub
        hΦ₂_sector hΦ₂_germ hΦ₂_out using hex_pull₂
      -- Step 5: Separate Stage-2 interiors in `complexTwoSpace` from `K_base = r₁.support ∪ closedAnnularCollarSet_A8 R_col`
      -- and glue `Φ₁` + `Φ₂ o` on `K_tot = bodyT.support ∪ closedAnnularCollarSet_A8 R_col`!
      let K_base : Set complexTwoSpace := r₁.support ∪ closedAnnularCollarSet_A8 R_col
      have hK_base_comp : IsCompact K_base :=
        r₁.compact_support.union (isCompact_closedAnnularCollarSet_A8 R_col)
      have hr₁_supp_eq : r₁.support = r₁.surface.image := r₁.support_of_single_sheet (by simp)
      have hK_base_sub_W₁ : K_base ⊆ W₁ :=
        union_subset (hr₁_supp_eq.symm ▸ hr₁_sub_W₁') hCol_sub_W₁
      have hInt_disj_base : ∀ o : r₁.Outlet, Disjoint (r₂ o).interiorSupport K_base := by
        intro o
        refine disjoint_union_right.mpr ⟨?_, ?_⟩
        · rw [← hkid_int o]
          exact hAdm1.interior_disjoint o
        · rw [Set.disjoint_left]
          intro x hx hcol
          have hx_in_box : x ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1 := by
            apply B_std.interior_sub_box
            rw [hT_eq]
            have hx_kid : x ∈ (kid o).support := (kid o).nostrict (hkid_int o ▸ hx)
            refine ⟨Or.inr (mem_iUnion.mpr ⟨o, hx_kid⟩), ?_⟩
            exact Set.disjoint_left.mp (hAdm1.internal o) hx_kid
          have hlt : ‖x.1‖ < 1 := mem_ball_zero_iff.mp hx_in_box.1
          linarith [hcol.1]
      have hInt_pw : Pairwise fun o₁ o₂ : r₁.Outlet =>
          Disjoint (r₂ o₁).interiorSupport (r₂ o₂).interiorSupport := by
        intro o₁ o₂ hne
        rw [← hkid_int o₁, ← hkid_int o₂]
        exact hAdm1.apart hne
      have hInt_cl_disj : ∀ o₁ o₂ : r₁.Outlet, o₁ ≠ o₂ →
          Disjoint (closure (r₂ o₁).interiorSupport) (r₂ o₂).interiorSupport := by
        intro o₁ o₂ hne
        have hcl : closure (r₂ o₁).interiorSupport ⊆ (r₂ o₁).support :=
          closure_minimal (r₂ o₁).nostrict (r₂ o₁).compact_support.isClosed
        refine (disjoint_left.mpr ?_).mono_left hcl
        intro x hx₁ hx₂
        rw [(r₂ o₁).support_eq_union] at hx₁
        rcases hx₁ with hx₁i | hx₁b
        · exact disjoint_left.mp (hInt_pw hne) hx₁i hx₂
        · have hb : x ∈ (r₁.outletCircle o₁).support := by
            have h := hAdm1.entry o₁
            rw [hkid_eq o₁] at h
            exact h.framedCircle_image_eq ▸ hx₁b
          exact disjoint_left.mp (hInt_disj_base o₂) hx₂ (Or.inl ((r₁.tips o₁).trans r₁.nostrict hb))
      obtain ⟨U_mod, hU_mod_open, hU_mod_sub, hU_mod_disj_base, hU_mod_pw⟩ :=
        exists_separated_open_nbhds_of_closure_disjoint_A8 hK_base_comp.isClosed
          (fun o => (r₂ o).interiorSupport) hInt_disj_base hInt_cl_disj
      -- Pairwise disjointness of `Φ₂ o '' (r₂ o).interiorSupport` in `M` and disjointness from `Φ₁ '' K_base`:
      have hM_int_disj_base (o : r₁.Outlet) :
          Disjoint (Φ₂ o '' (r₂ o).interiorSupport) (Φ₁ '' K_base) := by
        rw [hΦ₂_int_eq o, image_union, disjoint_union_right]
        refine ⟨?_, ?_⟩
        · rw [hr₁_supp_eq, hΦ₁_img_E₁]
          exact hE₂_disj1 (siteEquiv₁.symm o.1.1) o.1.2
        · rw [Set.disjoint_left]
          rintro y hy ⟨z, hz_col, rfl⟩
          have hsub_s2 := hE₂_sub (siteEquiv₁.symm o.1.1) o.1.2 (image_mono (prod_mono sdiff_subset Subset.rfl) hy)
          have hb := hbox_mem z (by linarith [hz_col.1]) hz_col.2.1 (by rw [hz_col.2.2, norm_zero]; exact hRin_pos.le)
          exact hb.2.2.2.2.2 (mem_iUnion.mpr ⟨o, hsub_s2⟩)
      have hM_int_pw : Pairwise fun o₁ o₂ : r₁.Outlet =>
          Disjoint (Φ₂ o₁ '' (r₂ o₁).interiorSupport) (Φ₂ o₂ '' (r₂ o₂).interiorSupport) := by
        intro o₁ o₂ hne
        rw [hΦ₂_int_eq o₁, hΦ₂_int_eq o₂, Set.disjoint_left]
        rintro y ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hEq⟩
        have hne_jf : siteEquiv₁.symm o₁.1.1 ≠ siteEquiv₁.symm o₂.1.1 ∨ o₁.1.2 ≠ o₂.1.2 := by
          by_contra hnot
          push Not at hnot
          apply hne
          apply Subtype.ext; apply Prod.ext
          · exact siteEquiv₁.symm.injective hnot.1
          · exact hnot.2
        have hcl₁ := hE₂_class (siteEquiv₁.symm o₁.1.1) o₁.1.2 x₁ hx₁
        have hcl₂ := hE₂_class (siteEquiv₁.symm o₂.1.1) o₂.1.2 x₂ hx₂
        rw [hEq] at hcl₂
        exact stage2_interior_pw_disjoint_ST G hne_jf hcl₁ hcl₂
      -- Patchwise gluing in `complexTwoSpace` (identical clean construction to `exists_threeLevel_collaredTower_chart_A8`):
      have hex_patch (o : r₁.Outlet) :
          ∃ (O_o W_oi : Set complexTwoSpace),
            IsOpen O_o ∧ IsOpen W_oi ∧
            (r₁.outletCircle o).support ⊆ O_o ∧
            O_o ⊆ W₁ ∩ W₂ o ∧
            EqOn (Φ₂ o) Φ₁ O_o ∧
            (r₂ o).support \ O_o ⊆ W_oi ∧
            W_oi ⊆ W₂ o ∧
            closure W_oi ⊆ U_mod o := by
        have hr₂_supp_eq : (r₂ o).support = (r₂ o).surface.image := (r₂ o).support_of_single_sheet (by simp)
        have hBdy_germ : SameBoundaryGerm (r₂ o).surface.attachingBoundary.chart (r₁.outletCircle o).chart := by
          have h := hAdm1.entry o; rw [hkid_eq o] at h; exact h
        have hEq_nhd : {x | x ∈ W₁ ∧ x ∈ W₂ o ∧ Φ₂ o x = Φ₁ x} ∈ 𝓝ˢ (r₁.outletCircle o).support :=
          Filter.inter_mem
            (hW₁_o.mem_nhdsSet.mpr (((r₁.tips o).trans r₁.nostrict).trans (hr₁_supp_eq.symm ▸ hr₁_sub_W₁')))
            (Filter.inter_mem
              ((hW₂_open o).mem_nhdsSet.mpr
                ((hBdy_germ.framedCircle_image_eq.symm ▸ (r₂ o).surface.attachingBoundary_subset_image).trans (hr₂_sub_W₂ o)))
              (hΦ₂_germ o))
        obtain ⟨O_o, hO_open, hg_sub_O, hO_prop⟩ := _root_.mem_nhdsSet_iff_exists.mp hEq_nhd
        have hK_int_comp : IsCompact ((r₂ o).support \ O_o) := (r₂ o).compact_support.diff hO_open
        have hK_int_sub_int : (r₂ o).support \ O_o ⊆ (r₂ o).interiorSupport := by
          rintro x ⟨hx_s, hx_nO⟩
          rw [(r₂ o).interiorSupport_eq]
          refine ⟨hx_s, fun hx_b => hx_nO (hg_sub_O ?_)⟩
          rwa [hBdy_germ.framedCircle_image_eq] at hx_b
        obtain ⟨W_oi, hW_oi_open, hK_sub_Woi, hcl_Woi⟩ :=
          exists_open_closure_subset_of_compact_A8 hK_int_comp ((hW₂_open o).inter (hU_mod_open o))
            (fun x hx => ⟨hr₂_sub_W₂ o (hr₂_supp_eq ▸ hx.1), hU_mod_sub o (hK_int_sub_int hx)⟩)
        exact ⟨O_o, W_oi, hO_open, hW_oi_open, hg_sub_O,
          fun x hx => ⟨(hO_prop hx).1, (hO_prop hx).2.1⟩,
          fun x hx => (hO_prop hx).2.2,
          hK_sub_Woi,
          fun x hx => (hcl_Woi (subset_closure hx)).1,
          hcl_Woi.trans inter_subset_right⟩
      choose O_o W_oi hO_open hWoi_open hg_sub_O hO_sub hO_eq hKint_sub hWoi_sub hcl_Woi using hex_patch
      let W_body_s : Set complexTwoSpace := W₁ \ ⋃ o : r₁.Outlet, closure (W_oi o)
      have hW_body_s_open : IsOpen W_body_s :=
        hW₁_o.sdiff (isClosed_iUnion_of_finite fun _ => isClosed_closure)
      have hK_base_sub_Wbs : K_base ⊆ W_body_s := by
        intro x hx
        refine ⟨hK_base_sub_W₁ hx, fun hmem => ?_⟩
        obtain ⟨o, ho⟩ := mem_iUnion.mp hmem
        exact disjoint_left.mp (hU_mod_disj_base o) (hcl_Woi o ho) hx
      let O_o' : r₁.Outlet → Set complexTwoSpace := fun o =>
        O_o o \ ⋃ o' : {o' : r₁.Outlet // o' ≠ o}, closure (W_oi o'.1)
      have hO'_open : ∀ o, IsOpen (O_o' o) := fun o =>
        (hO_open o).sdiff (isClosed_iUnion_of_finite fun _ => isClosed_closure)
      let W_o_s : r₁.Outlet → Set complexTwoSpace := fun o => O_o' o ∪ W_oi o
      have hWo_s_open : ∀ o, IsOpen (W_o_s o) := fun o => (hO'_open o).union (hWoi_open o)
      have hWo_s_sub : ∀ o, W_o_s o ⊆ W₂ o := fun o =>
        union_subset (sdiff_subset.trans ((hO_sub o).trans inter_subset_right)) (hWoi_sub o)
      have hr₂_sub_Wos : ∀ o, (r₂ o).support ⊆ W_o_s o := by
        intro o x hx
        by_cases hxO : x ∈ O_o o
        · refine Or.inl ⟨hxO, fun hmem => ?_⟩
          obtain ⟨⟨o', hne⟩, ho'⟩ := mem_iUnion.mp hmem
          have hxU' : x ∈ U_mod o' := hcl_Woi o' ho'
          by_cases hxb : x ∈ (r₂ o).surface.attachingBoundary.support
          · have hBdy_germ : SameBoundaryGerm (r₂ o).surface.attachingBoundary.chart (r₁.outletCircle o).chart := by
              have h := hAdm1.entry o; rw [hkid_eq o] at h; exact h
            rw [hBdy_germ.framedCircle_image_eq] at hxb
            exact disjoint_left.mp (hU_mod_disj_base o') hxU' (Or.inl ((r₁.tips o).trans r₁.nostrict hxb))
          · exact disjoint_left.mp (hU_mod_pw hne) hxU' (hU_mod_sub o ((r₂ o).interiorSupport_eq.symm ▸ ⟨hx, hxb⟩))
        · exact Or.inr (hKint_sub o ⟨hx, hxO⟩)
      have h_agree_body (o : r₁.Outlet) {x : complexTwoSpace} (hxo : x ∈ W_o_s o) (hxb : x ∈ W_body_s) :
          Φ₂ o x = Φ₁ x := by
        rcases hxo with hxO | hxoi
        · exact hO_eq o hxO.1
        · exact (hxb.2 (mem_iUnion.mpr ⟨o, subset_closure hxoi⟩)).elim
      have h_agree_pair (o₁ o₂ : r₁.Outlet) {x : complexTwoSpace} (hx₁ : x ∈ W_o_s o₁) (hx₂ : x ∈ W_o_s o₂) :
          Φ₂ o₁ x = Φ₂ o₂ x := by
        by_cases heq : o₁ = o₂
        · subst heq; rfl
        · have hn₁ : x ∉ W_oi o₁ := by
            intro h1
            rcases hx₂ with hxO₂ | hxoi₂
            · exact hxO₂.2 (mem_iUnion.mpr ⟨⟨o₁, heq⟩, subset_closure h1⟩)
            · exact disjoint_left.mp (hU_mod_pw heq) (hcl_Woi o₁ (subset_closure h1))
                (hcl_Woi o₂ (subset_closure hxoi₂))
          have hn₂ : x ∉ W_oi o₂ := by
            intro h2
            rcases hx₁ with hxO₁ | hxoi₁
            · exact hxO₁.2 (mem_iUnion.mpr ⟨⟨o₂, Ne.symm heq⟩, subset_closure h2⟩)
            · exact disjoint_left.mp (hU_mod_pw heq) (hcl_Woi o₁ (subset_closure hxoi₁))
                (hcl_Woi o₂ (subset_closure h2))
          rw [hO_eq o₁ (hx₁.resolve_right hn₁).1, hO_eq o₂ (hx₂.resolve_right hn₂).1]
      let W_glued : Set complexTwoSpace := W_body_s ∪ ⋃ o : r₁.Outlet, W_o_s o
      have hW_glued_open : IsOpen W_glued := hW_body_s_open.union (isOpen_iUnion hWo_s_open)
      let Φ_glued : complexTwoSpace → M := fun x =>
        if h : ∃ o : r₁.Outlet, x ∈ W_o_s o then Φ₂ (Classical.choose h) x else Φ₁ x
      have hΦ_glued_eq_o (o : r₁.Outlet) : EqOn Φ_glued (Φ₂ o) (W_o_s o) := fun x hx => by
        have hex : ∃ o' : r₁.Outlet, x ∈ W_o_s o' := ⟨o, hx⟩
        dsimp only [Φ_glued]; rw [dite_eq_left hex]
        exact h_agree_pair (Classical.choose hex) o (Classical.choose_spec hex) hx
      have hΦ_glued_eq_body : EqOn Φ_glued Φ₁ W_body_s := fun x hx => by
        dsimp only [Φ_glued]; split_ifs with hex
        · exact h_agree_body (Classical.choose hex) (Classical.choose_spec hex) hx
        · rfl
      have hΦ_glued_cd : ContMDiffOn (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞ Φ_glued W_glued := by
        intro x hx
        rcases hx with hxb | hxo
        · have hcd := (hΦ₁_cd.mono hW₁_sub_raw).contMDiffAt (hW₁_o.mem_nhds hxb.1)
          exact (hcd.congr_of_eventuallyEq (Filter.eventually_of_mem (hW_body_s_open.mem_nhds hxb)
            fun _ hy => hΦ_glued_eq_body hy)).contMDiffWithinAt
        · obtain ⟨o, hxo⟩ := mem_iUnion.mp hxo
          have hcd := (hΦ₂_cd o).contMDiffAt ((hW₂_open o).mem_nhds (hWo_s_sub o hxo))
          exact (hcd.congr_of_eventuallyEq (Filter.eventually_of_mem ((hWo_s_open o).mem_nhds hxo)
            fun _ hy => hΦ_glued_eq_o o hy)).contMDiffWithinAt
      have hΦ_glued_bij : ∀ z ∈ W_glued, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_glued z) ∘ Φ_glued) z) := by
        intro z hz
        rcases hz with hzb | hzo
        · have hev : Φ_glued =ᶠ[𝓝 z] Φ₁ :=
            Filter.eventually_of_mem (hW_body_s_open.mem_nhds hzb) fun _ hy => hΦ_glued_eq_body hy
          rw [hev.eq_of_nhds, (hev.fun_comp (chartAt Euc4 (Φ₁ z))).fderiv_eq]
          exact hΦ₁_bij z (hW₁_sub_raw hzb.1)
        · obtain ⟨o, hzo⟩ := mem_iUnion.mp hzo
          have hev : Φ_glued =ᶠ[𝓝 z] Φ₂ o :=
            Filter.eventually_of_mem ((hWo_s_open o).mem_nhds hzo) fun _ hy => hΦ_glued_eq_o o hy
          rw [hev.eq_of_nhds, (hev.fun_comp (chartAt Euc4 (Φ₂ o z))).fderiv_eq]
          exact hΦ₂_bij o z (hWo_s_sub o hzo)
      have hΦ_glued_U : Φ_glued '' W_glued ⊆ U_body := by
        rintro _ ⟨x, hx, rfl⟩
        rcases hx with hxb | hxo
        · rw [hΦ_glued_eq_body hxb]; exact hW₁_img_U (mem_image_of_mem _ hxb.1)
        · obtain ⟨o, hxo⟩ := mem_iUnion.mp hxo
          rw [hΦ_glued_eq_o o hxo]; exact hΦ₂_U o (mem_image_of_mem _ (hWo_s_sub o hxo))
      -- Compact `K_tot := bodyT.support ∪ closedAnnularCollarSet_A8 R_col` + injectivity:
      let K_tot : Set complexTwoSpace := bodyT.support ∪ closedAnnularCollarSet_A8 R_col
      have hbodyT_supp_eq : bodyT.support = r₁.support ∪ ⋃ o : r₁.Outlet, (r₂ o).interiorSupport := by
        rw [← hbodyT_eq, hT_eq, Tower.support]
        ext x; constructor
        · rintro (hx | hx)
          · exact Or.inl hx
          · obtain ⟨o, ho⟩ := mem_iUnion.mp hx
            rw [hkid_supp o, (r₂ o).support_eq_union] at ho
            rcases ho with hoi | hob
            · exact Or.inr (mem_iUnion.mpr ⟨o, hoi⟩)
            · have h := hAdm1.entry o; rw [hkid_eq o] at h
              exact Or.inl ((r₁.tips o).trans r₁.nostrict (h.framedCircle_image_eq ▸ hob))
        · rintro (hx | hx)
          · exact Or.inl hx
          · obtain ⟨o, ho⟩ := mem_iUnion.mp hx
            exact Or.inr (mem_iUnion.mpr ⟨o, hkid_supp o ▸ (r₂ o).nostrict ho⟩)
      have hK_tot_eq : K_tot = K_base ∪ ⋃ o : r₁.Outlet, (r₂ o).interiorSupport := by
        dsimp only [K_tot, K_base]; rw [hbodyT_supp_eq]; exact union_right_comm _ _ _
      have hK_tot_comp : IsCompact K_tot :=
        bodyT.compact_support.union (isCompact_closedAnnularCollarSet_A8 R_col)
      have hK_tot_sub : K_tot ⊆ W_glued := by
        rw [hK_tot_eq]
        refine union_subset (hK_base_sub_Wbs.trans subset_union_left) (iUnion_subset fun o => ?_)
        exact ((r₂ o).nostrict.trans (hr₂_sub_Wos o)).trans ((subset_iUnion W_o_s o).trans subset_union_right)
      -- Also include the incoming product collar compactum `K_in := {(oaiEuc2Iso u, R_in • oaiEuc2Iso v) | t₀_in ≤ ‖u‖ ≤ 1, ‖v‖ ≤ 1}`!
      let K_in : Set complexTwoSpace :=
        {z : complexTwoSpace | t₀_in ≤ ‖z.1‖ ∧ ‖z.1‖ ≤ 1 ∧ ‖z.2‖ ≤ R_in}
      have hK_in_comp : IsCompact K_in := by
        have hsub : K_in ⊆ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) R_in := fun z hz =>
          ⟨mem_closedBall_zero_iff.mpr hz.2.1, mem_closedBall_zero_iff.mpr hz.2.2⟩
        have hcl : IsClosed K_in :=
          (isClosed_le continuous_const (continuous_norm.comp continuous_fst)).inter
            ((isClosed_le (continuous_norm.comp continuous_fst) continuous_const).inter
              (isClosed_le (continuous_norm.comp continuous_snd) continuous_const))
        exact ((isCompact_closedBall 0 1).prod (isCompact_closedBall 0 R_in)).of_isClosed_subset hcl hsub
      -- Wait: make `W_oi o` avoid `K_in` too? Actually `K_in ⊆ W₁` and `K_in ∩ U_mod o` might overlap ONLY if `r₂ o` reaches `‖z.1‖ ≥ t₀_in`,
      -- which is IMPOSSIBLE because `B_std.D_box_sub_half` puts ALL Stage-2 supports inside `ball 0 (1/2) ×ˢ ball 0 1`!
      -- Even better: `K_in ⊆ W_glued`? Wait: we only need `K_in ⊆ W_body_s`! Let's check:
      -- `K_in` is compact and disjoint from `(r₂ o).support` because `r₂ o` is inside `ball 0 (1/2) ×ˢ ball 0 1`?
      -- Actually `B_std.interior_flat_outer` says `15/16 < ‖p.1‖ → p.2 = 0` on `B_std.tower.interiorSupport`, and `hΦ₁_inj_W₁` ALREADY gives injectivity on `K_base ∪ K_in`!
      -- Let's check `InjOn Φ_glued K_tot` first, then shrink `R_in` to fit inside `W_final` (SO MUCH SIMPLER — 5 LINES!!)!
      have hK_tot_inj : InjOn Φ_glued K_tot := by
        intro x hx y hy hEq
        rw [hK_tot_eq] at hx hy
        rcases hx with hxb | hxo <;> rcases hy with hyb | hyo
        · rw [hΦ_glued_eq_body (hK_base_sub_Wbs hxb), hΦ_glued_eq_body (hK_base_sub_Wbs hyb)] at hEq
          exact hΦ₁_inj_W₁ (hK_base_sub_W₁ hxb) (hK_base_sub_W₁ hyb) hEq
        · obtain ⟨o, hyo⟩ := mem_iUnion.mp hyo
          rw [hΦ_glued_eq_body (hK_base_sub_Wbs hxb),
              hΦ_glued_eq_o o (hr₂_sub_Wos o ((r₂ o).nostrict hyo))] at hEq
          exact (Set.disjoint_left.mp (hM_int_disj_base o) (mem_image_of_mem _ hyo)
            (hEq ▸ mem_image_of_mem _ hxb)).elim
        · obtain ⟨o, hxo⟩ := mem_iUnion.mp hxo
          rw [hΦ_glued_eq_o o (hr₂_sub_Wos o ((r₂ o).nostrict hxo)),
              hΦ_glued_eq_body (hK_base_sub_Wbs hyb)] at hEq
          exact (Set.disjoint_left.mp (hM_int_disj_base o) (mem_image_of_mem _ hxo)
            (hEq.symm ▸ mem_image_of_mem _ hyb)).elim
        · obtain ⟨o₁, hxo₁⟩ := mem_iUnion.mp hxo
          obtain ⟨o₂, hyo₂⟩ := mem_iUnion.mp hyo
          rw [hΦ_glued_eq_o o₁ (hr₂_sub_Wos o₁ ((r₂ o₁).nostrict hxo₁)),
              hΦ_glued_eq_o o₂ (hr₂_sub_Wos o₂ ((r₂ o₂).nostrict hyo₂))] at hEq
          by_cases hoeq : o₁ = o₂
          · subst hoeq
            have hs_eq : (r₂ o₁).support = (r₂ o₁).surface.image := (r₂ o₁).support_of_single_sheet (by simp)
            exact hΦ₂_inj o₁ (hs_eq ▸ (r₂ o₁).nostrict hxo₁) (hs_eq ▸ (r₂ o₁).nostrict hyo₂) hEq
          · exact (Set.disjoint_left.mp (hM_int_pw hoeq) (mem_image_of_mem _ hxo₁)
              (hEq ▸ mem_image_of_mem _ hyo₂)).elim
      -- Step 6: Apply `exists_open_diffeo_of_compact_injOn` across `complexTwoToEuc4CLE_A8`!
      let U_euc : Set Euc4 := complexTwoToEuc4CLE_A8.symm ⁻¹' W_glued
      let K_euc : Set Euc4 := complexTwoToEuc4CLE_A8.symm ⁻¹' K_tot
      let F_euc : Euc4 → M := Φ_glued ∘ complexTwoToEuc4CLE_A8.symm
      have hU_euc_open : IsOpen U_euc := hW_glued_open.preimage complexTwoToEuc4CLE_A8.symm.continuous
      have hK_euc_comp : IsCompact K_euc := by
        have heq : K_euc = complexTwoToEuc4CLE_A8 '' K_tot := by
          ext z; constructor
          · intro hz; exact ⟨complexTwoToEuc4CLE_A8.symm z, hz, ContinuousLinearEquiv.apply_symm_apply _ _⟩
          · rintro ⟨x, hx, rfl⟩; simpa [K_euc] using hx
        rw [heq]; exact hK_tot_comp.image complexTwoToEuc4CLE_A8.continuous
      have hF_euc_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ F_euc U_euc :=
        hΦ_glued_cd.comp complexTwoToEuc4CLE_A8.symm.contDiff.contMDiff.contMDiffOn (fun _ hx => hx)
      have hF_euc_bij : ∀ z ∈ U_euc, Function.Bijective (fderiv ℝ (chartAt Euc4 (F_euc z) ∘ F_euc) z) := by
        intro z hz
        have hcd : ContMDiffAt (𝓘(ℝ, complexTwoSpace)) (𝓘(ℝ, Euc4)) ∞
            (chartAt Euc4 (Φ_glued (complexTwoToEuc4CLE_A8.symm z)) ∘ Φ_glued) (complexTwoToEuc4CLE_A8.symm z) :=
          ((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := Φ_glued (complexTwoToEuc4CLE_A8.symm z))).contMDiffAt
            ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source Euc4 _))).comp _
            (hΦ_glued_cd.contMDiffAt (hW_glued_open.mem_nhds hz))
        have hdiff := (contMDiffAt_iff_contDiffAt.mp hcd).differentiableAt (by simp)
        have hcomp := (hdiff.hasFDerivAt.comp z complexTwoToEuc4CLE_A8.symm.hasFDerivAt).fderiv
        have hfn : chartAt Euc4 (F_euc z) ∘ F_euc =
            (chartAt Euc4 (Φ_glued (complexTwoToEuc4CLE_A8.symm z)) ∘ Φ_glued) ∘ ⇑complexTwoToEuc4CLE_A8.symm := rfl
        rw [hfn, hcomp]
        exact (hΦ_glued_bij _ hz).comp complexTwoToEuc4CLE_A8.symm.bijective
      obtain ⟨W_euc, inv_euc, hW_euc_open, hK_sub_Weuc, hWeuc_sub_U, hF_inj_W, hFW_open,
        hinv_cd, hinv_left, hinv_right⟩ :=
        exists_open_diffeo_of_compact_injOn hU_euc_open hK_euc_comp (preimage_mono hK_tot_sub)
          hF_euc_cd hF_euc_bij (fun x hx y hy hEq => complexTwoToEuc4CLE_A8.symm.injective (hK_tot_inj hx hy hEq))
      let W_fin : Set complexTwoSpace := complexTwoToEuc4CLE_A8 ⁻¹' W_euc
      have hW_fin_open : IsOpen W_fin := hW_euc_open.preimage complexTwoToEuc4CLE_A8.continuous
      have hW_fin_sub : W_fin ⊆ W_glued := fun x hx => by simpa [U_euc] using hWeuc_sub_U hx
      have hK_tot_sub_Wfin : K_tot ⊆ W_fin := fun x hx => hK_sub_Weuc (by simpa [K_euc] using hx)
      let Φ_inv_fin : M → complexTwoSpace := complexTwoToEuc4CLE_A8.symm ∘ inv_euc
      have hΦ_inv_left : ∀ z ∈ W_fin, Φ_inv_fin (Φ_glued z) = z := fun z hz => by
        dsimp only [Φ_inv_fin, Function.comp_apply]
        have h1 : inv_euc (F_euc (complexTwoToEuc4CLE_A8 z)) = complexTwoToEuc4CLE_A8 z := hinv_left _ hz
        simp only [F_euc, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply] at h1
        rw [h1, ContinuousLinearEquiv.symm_apply_apply]
      let V_fin : Set M := Φ_glued '' W_fin
      have hV_fin_eq : V_fin = F_euc '' W_euc := by
        ext m; constructor
        · rintro ⟨x, hx, rfl⟩; exact ⟨complexTwoToEuc4CLE_A8 x, hx, by simp [F_euc]⟩
        · rintro ⟨z, hz, rfl⟩; exact ⟨complexTwoToEuc4CLE_A8.symm z, by simpa [W_fin] using hz, rfl⟩
      have hV_fin_open : IsOpen V_fin := hV_fin_eq ▸ hFW_open
      have hinv_cd_fin : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, complexTwoSpace)) ∞ Φ_inv_fin V_fin := by
        rw [hV_fin_eq]
        exact complexTwoToEuc4CLE_A8.symm.contDiff.contMDiff.comp_contMDiffOn hinv_cd
      have hΦ_inv_right : ∀ y ∈ V_fin, Φ_glued (Φ_inv_fin y) = y := by
        rintro _ ⟨z, hz, rfl⟩; rw [hΦ_inv_left z hz]
      have hinv_maps : ∀ y : V_fin, Φ_inv_fin y.1 ∈ W_fin := by
        intro y
        rcases y.2 with ⟨x, hx, hEq⟩
        rw [← hEq, hΦ_inv_left x hx]
        exact hx
      have hf_maps : ∀ z : W_fin, Φ_glued z.1 ∈ V_fin :=
        fun z => mem_image_of_mem _ z.2
      have hinv_cont : Continuous (fun y : V_fin => Φ_inv_fin y.1) :=
        hinv_cd_fin.continuousOn.comp_continuous continuous_subtype_val (fun y : V_fin => y.2)
      have hf_cont : Continuous (fun z : W_fin => Φ_glued z.1) :=
        (hΦ_glued_cd.mono hW_fin_sub).continuousOn.comp_continuous continuous_subtype_val (fun z : W_fin => z.2)
      let chart_fin : V_fin ≃ₜ W_fin :=
        { toFun := fun y => ⟨Φ_inv_fin y.1, hinv_maps y⟩
          invFun := fun z => ⟨Φ_glued z.1, hf_maps z⟩
          left_inv := fun y => Subtype.ext (hΦ_inv_right y.1 y.2)
          right_inv := fun z => Subtype.ext (hΦ_inv_left z.1 z.2)
          continuous_toFun := Continuous.subtype_mk hinv_cont hinv_maps
          continuous_invFun := Continuous.subtype_mk hf_cont hf_maps }
      -- Shrink `(t₀_in', R_in')` so the full incoming product collar lies inside `W_fin ∩ W_body_s`!
      have hAtt_in_Wfin_bs : W_fin ∩ W_body_s ∈ 𝓝ˢ attachingCircle :=
        (hW_fin_open.inter hW_body_s_open).mem_nhdsSet.mpr (fun x hx =>
          have hx_r1 : x ∈ r₁.support :=
            r₁.inlet_subset (by
              rw [← standardFramedCircle_A8_support, ← hAtt_germ_id.framedCircle_image_eq] at hx
              exact hx)
          ⟨hK_tot_sub_Wfin (Or.inl (hbodyT_supp_eq ▸ Or.inl hx_r1)), hK_base_sub_Wbs (Or.inl hx_r1)⟩)
      obtain ⟨δ_f, hδf_pos, _, hAnn_f⟩ :=
        exists_annular_box_of_mem_nhdsSet_ST hAtt_in_Wfin_bs
      let δ_f' : ℝ := min (min δ_f (δ_c / 2)) (1 / 16)
      have hδf'_pos : 0 < δ_f' := lt_min (lt_min hδf_pos (half_pos hδc_pos)) (by norm_num)
      let t₀_fin : ℝ := 1 - δ_f' / 2
      let R_in_fin : ℝ := δ_f' / 2
      have ht₀f_lt : t₀_fin < 1 := by dsimp [t₀_fin]; linarith
      have ht₀f_ge : t₀_in ≤ t₀_fin := by
        dsimp [t₀_in, t₀_fin, δ_f']
        linarith [min_le_left (min δ_f (δ_c / 2)) (1 / 16 : ℝ), min_le_right δ_f (δ_c / 2), hδc_pos]
      have hRinf_pos : 0 < R_in_fin := by dsimp [R_in_fin]; linarith
      have hRinf_le : R_in_fin ≤ R_in := by
        dsimp [R_in_fin, R_in, δ_f']
        linarith [min_le_left δ_f (δ_c / 2), min_le_right δ_f (δ_c / 2), min_le_left (min δ_f (δ_c / 2)) (1 / 16 : ℝ)]
      have hRinf_ltq : R_in_fin < 1 / 4 := lt_of_le_of_lt hRinf_le hRin_ltq
      -- Transport `B_std.D` to `bodyT.Terminal` via `bodyT_transport_ST`:
      obtain ⟨D_out, hDout_dif, hDout_germ, hDout_box_disj, hDout_box_half, hDout_box_pw, hBody_int_box⟩ :=
        bodyT_transport_ST hbodyT_eq B_std.D B_std.δ_o B_std.ε_o
          B_std.D_diffeo B_std.D_germ B_std.D_box_disj_supp B_std.D_box_sub_half
          B_std.D_box_pw_disj B_std.interior_sub_box
      have hSector : ∀ i : Height2CapIndex G, Disjoint (swarmCapSector G i false)
          (Φ_glued '' bodyT.support) := by
        intro i
        rw [Set.disjoint_left]
        rintro y hy ⟨x,hx,rfl⟩
        rw [hbodyT_supp_eq] at hx
        rcases hx with hx1 | hx2
        · rw [hΦ_glued_eq_body (hK_base_sub_Wbs (Or.inl hx1))] at hy
          have hm : Φ₁ x ∈ E₁.Ψ '' C₁.zeroSection :=
            hΦ₁_img_E₁ ▸ mem_image_of_mem _ (hr₁_supp_eq ▸ hx1)
          exact disjoint_left.mp (swarm_capSector_disjoint_stage1 G i) hy
            (E₁_A9.zeroSection_sub_thickening hm)
        · obtain ⟨o, ho⟩ := mem_iUnion.mp hx2
          rw [hΦ_glued_eq_o o (hr₂_sub_Wos o ((r₂ o).nostrict ho))] at hy
          exact disjoint_left.mp (hΦ₂_sector o i) hy
            (mem_image_of_mem _ (((r₂ o).support_of_single_sheet (by simp)) ▸ (r₂ o).nostrict ho))
      refine ⟨{
        r₁ := r₁
        r₂ := r₂
        sites₁_eq := hSites₁
        siteEquiv₁ := siteEquiv₁
        siteEquiv₁_apply := hsiteEquiv₁_apply
        sites₂_eq := hSites₂
        siteEquiv₂ := siteEquiv₂
        siteEquiv₂_apply := fun _ _ _ => rfl
        E₂_s_im := fun j f => stage2OutImSign_ST (match f with | .first => false | .second => true) (E₁.oriPos j) s_im₁
        E₂_atlas := E₂_jf
        stage1_attaching_germ := hAtt_germ_id
        stage2_boundaryMatches := fun o => by
          have h := hAdm1.entry o; rw [hkid_eq o] at h; exact h
        stage2_disjoint_stage1 := fun o => by
          rw [← hkid_int o]; exact hAdm1.interior_disjoint o
        stage2_pw_disjoint := hInt_pw
        W := W_fin
        V := V_fin
        openW := hW_fin_open
        openV := hV_fin_open
        Φ := Φ_glued
        Φ_inv := Φ_inv_fin
        chart := chart_fin
        Φ_eq_chart_symm := fun _ => rfl
        Φ_inv_eq_chart := fun _ => rfl
        Φ_smooth := hΦ_glued_cd.mono hW_fin_sub
        Φ_inv_smooth := hinv_cd_fin
        Φ_bij := fun z hz => hΦ_glued_bij z (hW_fin_sub hz)
        V_sub_U := (image_mono hW_fin_sub).trans hΦ_glued_U
        support_sub_W := subset_union_left.trans hK_tot_sub_Wfin
        body_image_sub := by
          rintro _ ⟨x, hx, rfl⟩
          rw [hbodyT_supp_eq] at hx
          rcases hx with hx1 | hx2
          · rw [hΦ_glued_eq_body (hK_base_sub_Wbs (Or.inl hx1))]
            have hm : Φ₁ x ∈ E₁.Ψ '' C₁.zeroSection :=
              hΦ₁_img_E₁ ▸ mem_image_of_mem _ (hr₁_supp_eq ▸ hx1)
            exact (E₁_A9.zeroSection_sub_thickening.trans (subset_union_left.trans subset_union_left)) hm
          · obtain ⟨o, ho⟩ := mem_iUnion.mp hx2
            rw [hΦ_glued_eq_o o (hr₂_sub_Wos o ((r₂ o).nostrict ho))]
            have hsub := hΦ₂_img_sub o (mem_image_of_mem _ (((r₂ o).support_of_single_sheet (by simp)) ▸ (r₂ o).nostrict ho))
            rcases hsub with hs2 | htor
            · dsimp only [stage2SurfaceOf_ST] at hs2
              cases hf : o.1.2
              · rw [hf] at hs2
                exact Or.inl (Or.inr (mem_iUnion.mpr ⟨siteEquiv₁.symm o.1.1, hs2⟩))
              · rw [hf] at hs2
                exact Or.inr (mem_iUnion.mpr ⟨siteEquiv₁.symm o.1.1, hs2⟩)
            · refine Or.inl (Or.inl ?_)
              rw [G.stage1.thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨siteEquiv₁.symm o.1.1, htor⟩)
        R_col := R_col
        R_col_gt_one := hRcol_gt1
        collar_sub_W := subset_union_right.trans hK_tot_sub_Wfin
        collar_disj_bodyInt := by
          rw [Set.disjoint_left]
          intro p hp_col hp_int
          have hp_box := hBody_int_box hp_int
          have hlt : ‖p.1‖ < 1 := mem_ball_zero_iff.mp hp_box.1
          linarith [hp_col.1]
        collar_image_eq := fun z h1 hR => by
          rw [hΦ_glued_eq_body (hK_base_sub_Wbs (Or.inr ⟨h1, hR, rfl⟩))]
          exact hCol_eq_base z h1 hR
        R_in := R_in_fin
        R_in_pos := hRinf_pos
        R_in_lt_quarter := hRinf_ltq
        t₀_in := t₀_fin
        t₀_in_lt := ht₀f_lt
        incoming_collar_eq := fun u v hlo hhi hv => by
          let z : complexTwoSpace := (oaiEuc2Iso u, R_in_fin • oaiEuc2Iso v)
          have hz1 : ‖z.1‖ = ‖u‖ := LinearIsometryEquiv.norm_map oaiEuc2Iso u
          have hz2 : ‖z.2‖ ≤ R_in_fin := by
            change ‖R_in_fin • oaiEuc2Iso v‖ ≤ R_in_fin
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hRinf_pos, LinearIsometryEquiv.norm_map]
            nlinarith
          have hzf : z ∈ W_fin ∩ W_body_s := by
            apply hAnn_f z
            · rw [hz1]; dsimp [t₀_fin] at hlo; linarith [min_le_left δ_f (δ_c / 2), min_le_left (min δ_f (δ_c / 2)) (1 / 16 : ℝ)]
            · rw [hz1]; linarith
            · exact lt_of_le_of_lt hz2 (by dsimp [R_in_fin]; linarith [min_le_left δ_f (δ_c / 2), min_le_left (min δ_f (δ_c / 2)) (1 / 16 : ℝ)])
          have hb := hbox_mem z (by linarith) (by linarith) (hz2.trans hRinf_le)
          refine ⟨hzf.1, hb.2.2.2.1, ?_⟩
          rw [hΦ_glued_eq_body hzf.2]
          have h1' : Φ₁ z = E₁.Ψ (C₁.thickenedBase z) := by
            have := hb.2.2.2.2.1; rwa [hb.2.2.2.1] at this
          rw [h1']
          have hE := E₁_A9.outer_base_eq z.1 (by linarith) hb.2.1 z.2
            (mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hb.2.2.1).trans_le (min_le_right _ _)))
          have hbridge : stage1NormBridge_ST s_im₁ θ₁ ‖z.1‖ z.2 = (2 * R_in_fin) • v := by
            rw [stage1NormBridge_ST_eq_outer s_im₁ θ₁ (by linarith), hθ₁ z.2]
            change (2 : ℝ) • oaiEuc2Iso.symm (R_in_fin • oaiEuc2Iso v) = (2 * R_in_fin) • v
            rw [map_smul, oaiEuc2Iso.symm_apply_apply, smul_smul]
          rw [hbridge] at hE
          dsimp only [Bool.false_eq_true, ↓reduceIte, id_eq] at hE
          have hsym_u : oaiEuc2Iso.symm z.1 = u := oaiEuc2Iso.symm_apply_apply u
          rw [hsym_u] at hE
          exact hE
        outletDisk := D_out
        outletDisk_diffeo := hDout_dif
        outletDisk_germ := hDout_germ
        outletDisk_disj_body := fun t =>
          (hDout_box_disj t).mono_left
            (image_mono (show zeroSlice (ball (0 : ℂ) 1) ⊆ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) B_std.ε_o from
              fun p hp => ⟨hp.1, by rw [hp.2]; exact mem_ball_self B_std.ε_o_pos⟩))
        outletDisk_disj_collar := fun t => by
          have hhalf := hDout_box_half t
          rw [Set.disjoint_left]
          rintro p ⟨x, hx, rfl⟩ hcol
          have hx_box : x ∈ ball (0 : ℂ) (1 + B_std.δ_o) ×ˢ ball (0 : ℂ) B_std.ε_o :=
            ⟨mem_ball_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp hx.1, B_std.δ_o_pos]),
             by rw [hx.2]; exact mem_ball_self B_std.ε_o_pos⟩
          have hp_lt : ‖(D_out t x).1‖ < 1 / 2 := mem_ball_zero_iff.mp (hhalf ⟨x, hx_box, rfl⟩).1
          linarith [hcol.1]
        outletDisk_pw_disjoint := fun t₁ t₂ hne =>
          (hDout_box_pw hne).mono
            (image_mono (show zeroSlice (ball (0 : ℂ) 1) ⊆ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) B_std.ε_o from
              fun p hp => ⟨hp.1, by rw [hp.2]; exact mem_ball_self B_std.ε_o_pos⟩))
            (image_mono (show zeroSlice (ball (0 : ℂ) 1) ⊆ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) B_std.ε_o from
              fun p hp => ⟨hp.1, by rw [hp.2]; exact mem_ball_self B_std.ε_o_pos⟩))
        outlet_germ_atlas := fun j₁ f₁ j₂ f₂ => by
          intro o₁ o₂ t
          change Φ_glued ∘ ((r₂ o₁).outletCircle o₂).chart =ᶠ[𝓝ˢ attachingCircle] _
          have hΦ_eq_nhd : Φ_glued ∘ ((r₂ o₁).outletCircle o₂).chart =ᶠ[𝓝ˢ attachingCircle]
              Φ₂ o₁ ∘ ((r₂ o₁).outletCircle o₂).chart := by
            have hsub_o : ((r₂ o₁).outletCircle o₂).support ⊆ W_o_s o₁ :=
              (((r₂ o₁).tips o₂).trans (r₂ o₁).nostrict).trans (hr₂_sub_Wos o₁)
            rw [Filter.EventuallyEq, Filter.eventually_iff, mem_nhdsSet_iff_forall]
            intro x hx
            have hcont : ContinuousAt ((r₂ o₁).outletCircle o₂).chart x :=
              (((r₂ o₁).outletCircle o₂).diffeoOn.localDiffeoAt x hx).smoothAt.continuousAt
            have h1 : ((r₂ o₁).outletCircle o₂).chart ⁻¹' W_o_s o₁ ∈ 𝓝 x :=
              hcont.preimage_mem_nhds ((hWo_s_open o₁).mem_nhds (hsub_o (mem_image_of_mem _ hx)))
            filter_upwards [h1] with y hy
            exact hΦ_glued_eq_o o₁ hy
          refine hΦ_eq_nhd.trans ?_
          have htr : ∀ (o' : r₁.Outlet) (j' : Fin g₁) (f' : TorusFactor)
              (hj : siteEquiv₁.symm o'.1.1 = j') (hf : o'.1.2 = f')
              (l : Fin (stage2SurfaceOf_ST G j' f').toThickened.genus)
              (o₂' : (r₂ o').Outlet)
              (ho₂_val : o₂'.1.1.1 = oaiHandleSite_scaled_A9
                (stage2SurfaceOf_ST G j' f').toThickened.genus
                (stage2SurfaceOf_ST G j' f').genus_pos (1 / 8) (by norm_num) l)
              (ho₂_f : o₂'.1.2 = f₂),
              Φ₂ o' ∘ ((r₂ o').outletCircle o₂').chart =ᶠ[𝓝ˢ attachingCircle]
                (E₂_jf j' f').Ψ ∘
                  (oaiHandleSites_scaled_A9 (stage2SurfaceOf_ST G j' f').toThickened.genus
                    (stage2SurfaceOf_ST G j' f').genus_pos (1 / 8) (by norm_num) (by norm_num)).outletChart
                    (oaiHandleSite_scaled_A9 (stage2SurfaceOf_ST G j' f').toThickened.genus
                      (stage2SurfaceOf_ST G j' f').genus_pos (1 / 8) (by norm_num) l) f₂ 1 := by
            intro o' j' f' hj hf l o₂' ho₂_val ho₂_f
            subst hj; subst hf
            have hr := hΦ₂_out o' l f₂
            dsimp only at hr
            have hmem_l : oaiHandleSite_scaled_A9
                (stage2SurfaceOf_ST G (siteEquiv₁.symm o'.1.1) o'.1.2).toThickened.genus
                (stage2SurfaceOf_ST G (siteEquiv₁.symm o'.1.1) o'.1.2).genus_pos
                (1 / 8) (by norm_num) l ∈ (r₂ o').surface.sites.sites :=
              (hSites₂_raw o').symm ▸ (⟨l, rfl⟩ : oaiHandleSite_scaled_A9
                (stage2SurfaceOf_ST G (siteEquiv₁.symm o'.1.1) o'.1.2).toThickened.genus
                (stage2SurfaceOf_ST G (siteEquiv₁.symm o'.1.1) o'.1.2).genus_pos
                (1 / 8) (by norm_num) l ∈
                (oaiHandleSites_scaled_A9
                  (stage2SurfaceOf_ST G (siteEquiv₁.symm o'.1.1) o'.1.2).toThickened.genus
                  (stage2SurfaceOf_ST G (siteEquiv₁.symm o'.1.1) o'.1.2).genus_pos
                  (1 / 8) (by norm_num) (by norm_num)).sites)
            have ho₂_eq : (⟨oaiHandleSite_scaled_A9
                (stage2SurfaceOf_ST G (siteEquiv₁.symm o'.1.1) o'.1.2).toThickened.genus
                (stage2SurfaceOf_ST G (siteEquiv₁.symm o'.1.1) o'.1.2).genus_pos
                (1 / 8) (by norm_num) l, hmem_l⟩, f₂) = o₂'.1 :=
              Prod.ext (Subtype.ext ho₂_val.symm) ho₂_f.symm
            rw [TowerStage.outletCircle, ← ho₂_eq]
            exact hr
          exact htr o₁ j₁ f₁ (siteEquiv₁.symm_apply_apply j₁) rfl j₂ o₂ rfl rfl
      },hSector⟩


#print axioms exists_bodyStagesChart_sector_ST
end Poincare4DModern.Core
