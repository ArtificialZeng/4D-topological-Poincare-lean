import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_SingleStage6Disk4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3 — Module 6A-2b: Global Stage-6 Embedded Model Disk Family

Exports `p1bStep3_stage5_outletCollar_props` and `p1bStep3_stage6_embedded_modelDisk`
(pairwise-disjoint open model rooms `U_priv j`, shrunk `U_mod' t`, and embedded model disks
`D_parent j` for all `(-)`-side Stage-5 outlets of `T6 : P1BDirectRerootedSixLevel D H5.U k`).
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

/-! ## Section 2 — Stage-5 Inward Collar Disjointness & Global `T6` Model Disk Family -/

section GlobalStage6ModelDisks

private lemma isCompact_iUnion_fin {X ι : Type*} [TopologicalSpace X]
    (h : Finite ι) {f : ι → Set X} (hf : ∀ i, IsCompact (f i)) :
    IsCompact (⋃ i, f i) :=
  @isCompact_iUnion _ _ _ _ h hf

/-- For any `.uncapped` Stage-5 surface `r₅`, thin inward collars `g.chart '' ({1 - δ ≤ ‖z‖ < 1} ×ˢ ball 0 δ)`
of `r₅.outletCircle i₅` avoid `r₅.support` AND avoid sibling inward collars (even on the same handle
torus, where `.first` and `.second` have opposite signs of `TorusFactor.signedDistance (1 - ‖z‖)`!). -/
lemma p1bStep3_stage5_outletCollar_props
    (r₅ : TowerStage .uncapped) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < 1 / 4 ∧
      (∀ i₅ : r₅.Outlet, ∀ z w : ℂ, 1 - δ₀ ≤ ‖z‖ → ‖z‖ < 1 → ‖w‖ ≤ δ₀ →
        (r₅.outletCircle i₅).chart (z, w) ∉ r₅.support) ∧
      (∀ i₅ i₅' : r₅.Outlet, i₅ ≠ i₅' →
        Disjoint ((r₅.outletCircle i₅).chart '' (closedUnitAnnulus (1 - δ₀) ×ˢ closedBall (0 : ℂ) δ₀))
          ((r₅.outletCircle i₅').chart '' ({z : ℂ | 1 - δ₀ ≤ ‖z‖ ∧ ‖z‖ < 1} ×ˢ closedBall (0 : ℂ) δ₀))) := by
  classical
  have hr₅_supp : r₅.support = r₅.surface.image := r₅.support_of_single_sheet (by decide)
  obtain ⟨O₅, hO₅_open, hzero_O₅, hO₅_emb⟩ :=
    r₅.surface.diffeoOn.embeddingOn.extends_to_open r₅.surface.sites.isCompact_zeroSection
  have hO₅_inj : InjOn r₅.surface.chart O₅ := hO₅_emb.injOn
  have hper : ∀ i₅ : r₅.Outlet, ∃ δ_i : ℝ, 0 < δ_i ∧ δ_i < 1 / 4 ∧
      ∀ p ∈ closedUnitAnnulus (1 - δ_i) ×ˢ closedBall (0 : ℂ) δ_i,
        let f := r₅.surface.sites.outletChart i₅.1.1 i₅.1.2 (r₅.surface.outletRotation i₅.1)
        f p ∈ O₅ ∧ (i₅.1.2.outletCoordinates (rotateNormal (r₅.surface.outletRotation i₅.1) p)).1 ∈ torusChartSource := by
    intro i₅
    let f := r₅.surface.sites.outletChart i₅.1.1 i₅.1.2 (r₅.surface.outletRotation i₅.1)
    let g_tor : complexTwoSpace → twoTorus := fun p =>
      (i₅.1.2.outletCoordinates (rotateNormal (r₅.surface.outletRotation i₅.1) p)).1
    have hf_att : ∀ x ∈ attachingCircle, ContinuousAt f x ∧ f x ∈ O₅ ∧
        ContinuousAt g_tor x ∧ g_tor x ∈ torusChartSource := by
      rintro x hx
      obtain ⟨v, rfl⟩ := hx
      have hld := (r₅.surface.sites.outletChart_diffeoOn i₅.1.2 i₅.1.1.2 (r₅.surface.smoothTwists _ i₅.1.1.2 i₅.1.2)).localDiffeoAt
        (circleInPlane v) ⟨v, rfl⟩
      have hf_in : f (circleInPlane v) ∈ O₅ := hzero_O₅ (r₅.surface.sites.outletChart_maps i₅.1.2 i₅.1.1.2 ⟨v, rfl⟩)
      have hrot_ld := localDiffeoAt_rotateNormal (r₅.surface.smoothTwists _ i₅.1.1.2 i₅.1.2) (z := circleInPlane v) (unitSphere.ne _)
      have hcoord_ld := i₅.1.2.localDiffeoAt_outletCoordinates v
      have hrb : rotateNormal (r₅.surface.outletRotation i₅.1) (circleInPlane v) = circleInPlane v :=
        rotateNormal_base _ v.1
      have hg_cont : ContinuousAt g_tor (circleInPlane v) := by
        have hcomp := (hrot_ld.join (hrb.symm ▸ hcoord_ld)).smoothAt.continuousAt
        exact continuous_fst.continuousAt.comp hcomp
      have hg_mem : g_tor (circleInPlane v) ∈ torusChartSource := by
        dsimp only [g_tor]; rw [hrb, i₅.1.2.outletCoordinates_coordinateCircle]
        exact puncturedTorus_subset_chart (axes_subset_puncturedTorus (coordinateCircle_axes _ _))
      exact ⟨hld.smoothAt.continuousAt, hf_in, hg_cont, hg_mem⟩
    have hnhd : {p : complexTwoSpace | f p ∈ O₅ ∧ g_tor p ∈ torusChartSource} ∈ 𝓝ˢ attachingCircle := by
      rw [mem_nhdsSet_iff_forall]; intro x hx
      obtain ⟨hfc, hfm, hgc, hgm⟩ := hf_att x hx
      exact Filter.inter_mem (hfc.preimage_mem_nhds (hO₅_open.mem_nhds hfm))
        (hgc.preimage_mem_nhds (open_torusChartSource.mem_nhds hgm))
    obtain ⟨U_i, hUi_open, hatt_Ui, hUi_sub⟩ := _root_.mem_nhdsSet_iff_exists.mp hnhd
    obtain ⟨ε_i, hεi_pos, hεi_thick⟩ := isCompact_attachingCircle.exists_thickening_subset_open hUi_open hatt_Ui
    refine ⟨min (ε_i / 4) (1 / 8), lt_min (by positivity) (by norm_num),
      lt_of_le_of_lt (min_le_right _ _) (by norm_num), fun p hp => hUi_sub (hεi_thick ?_)⟩
    refine Metric.mem_thickening_iff.mpr ⟨((radialDirection p.1).val, 0),
      attachingCircle_iff.mpr ⟨unitSphere.unit _, rfl⟩, ?_⟩
    have hdist1 : dist p.1 (radialDirection p.1).val = |‖p.1‖ - 1| := by
      rw [dist_eq_norm]
      have hsub : p.1 - (radialDirection p.1).val = (‖p.1‖ - 1) • (radialDirection p.1).val := by
        rw [sub_smul, one_smul, scale_radialDirection]
      rw [hsub, norm_smul, Real.norm_eq_abs, unitSphere.unit _, mul_one]
    rw [Prod.dist_eq, hdist1, dist_zero_right, abs_of_nonpos (by linarith [hp.1.2])]
    have hle : min (ε_i / 4) (1 / 8) ≤ ε_i / 4 := min_le_left _ _
    exact max_lt (by linarith [hp.1.1]) (lt_of_le_of_lt (mem_closedBall_zero_iff.mp hp.2) (by linarith))
  choose δ_i hδi_pos hδi_lt hδi_prop using hper
  let _instF : Fintype r₅.Outlet := Fintype.ofFinite r₅.Outlet
  let S_δ : Finset ℝ := insert (1 / 8 : ℝ) (Finset.univ.image δ_i)
  have hSne : S_δ.Nonempty := Finset.insert_nonempty _ _
  let δ₀ : ℝ := S_δ.min' hSne
  have hδ0_pos : 0 < δ₀ := by
    dsimp only [δ₀]; rw [Finset.lt_min'_iff]; intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · norm_num
    · rcases Finset.mem_image.mp hx' with ⟨i, -, rfl⟩; exact hδi_pos i
  have hδ0_le : ∀ i₅ : r₅.Outlet, δ₀ ≤ δ_i i₅ := fun i₅ =>
    Finset.min'_le S_δ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  have hδ0_lt : δ₀ < 1 / 4 := lt_of_le_of_lt (Finset.min'_le S_δ _ (Finset.mem_insert_self _ _)) (by norm_num)
  refine ⟨δ₀, hδ0_pos, hδ0_lt, ?_, ?_⟩
  · intro i₅ z w hlo hlt hw hmem
    rw [hr₅_supp, r₅.surface.image_eq] at hmem
    rcases hmem with ⟨⟨s, w'⟩, ⟨hs, hw'⟩, hEq⟩
    have hw0 : w' = 0 := hw'; subst hw0
    have hp_in := hδi_prop i₅ (z, w) ⟨⟨by linarith [hδ0_le i₅], hlt.le⟩,
      mem_closedBall_zero_iff.mpr (hw.trans (hδ0_le i₅))⟩
    rw [TowerStage.outletCircle, r₅.surface.outgoingBoundary_eq, Function.comp_apply] at hEq
    have hEq2 := congrArg (fun q : r₅.surface.sites.ambientSurface × ℂ => q.2.re)
      (hO₅_inj (hzero_O₅ ⟨hs, rfl⟩) hp_in.1 hEq)
    simp only [HandleSites.outletChart, Function.comp_apply, Prod.map_apply, id_eq,
      TorusFactor.outletCoordinates, toComplex_re, rotateNormal, Complex.zero_re] at hEq2
    have h1 : i₅.1.2.signedDistance (1 - ‖z‖) = 0 := hEq2.symm
    have h2 : 1 - ‖z‖ = 0 := i₅.1.2.injective_signedDistance (h1.trans i₅.1.2.signedDistance_zero.symm)
    linarith
  · intro i₅ i₅' hne
    rw [Set.disjoint_left]
    rintro _ ⟨⟨z, w⟩, ⟨⟨hlo, hhi⟩, hw⟩, rfl⟩ ⟨⟨z', w'⟩, ⟨⟨hlo', hlt'⟩, hw'⟩, hEq⟩
    have hp := hδi_prop i₅ (z, w) ⟨⟨by linarith [hδ0_le i₅], hhi⟩,
      mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp hw).trans (hδ0_le i₅))⟩
    have hp' := hδi_prop i₅' (z', w') ⟨⟨by linarith [hδ0_le i₅'], hlt'.le⟩,
      mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp hw').trans (hδ0_le i₅'))⟩
    rw [TowerStage.outletCircle, r₅.surface.outgoingBoundary_eq,
      TowerStage.outletCircle, r₅.surface.outgoingBoundary_eq,
      Function.comp_apply, Function.comp_apply] at hEq
    have hpair := hO₅_inj hp'.1 hp.1 hEq
    have hfst := congrArg Prod.fst hpair
    simp only [HandleSites.outletChart, Function.comp_apply] at hfst
    have hsite := (r₅.surface.sites.torusInclusion_eq i₅'.1.1.2 i₅.1.1.2 hp'.2 hp.2 hfst).1
    have hfac_ne : i₅'.1.2 ≠ i₅.1.2 := fun h => hne (Subtype.ext (Prod.ext (Subtype.ext hsite.symm) h.symm))
    have hsnd := congrArg (fun q : r₅.surface.sites.ambientSurface × ℂ => q.2.re) hpair
    simp only [HandleSites.outletChart, Function.comp_apply, Prod.map_apply, id_eq,
      TorusFactor.outletCoordinates, toComplex_re, rotateNormal] at hsnd
    have hneg := (TorusFactor.signedDistance_eq i₅'.1.2 hfac_ne).mp hsnd
    linarith

/-- Stage-6 interior disjointness from `dec.body5Support` (public helper for Stage-6 model & grafting). -/
lemma p1bStep3_stage6_disj_body5 {T : Tower} (dec : SixLevelTowerDecomp T) (ha : T.Admissible)
    (j : dec.Stage5Idx) : Disjoint (dec.stage6 j).interiorSupport dec.body5Support := by
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ ha
  have ha₂ (i₁) : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).Admissible := dec.eq₂ i₁ ▸ ha₁.sub i₁
  have ha₃ (i₁ i₂) : (Tower.attach (dec.r₃ i₁ i₂) (dec.h₃ i₁ i₂)).Admissible := dec.eq₃ i₁ i₂ ▸ (ha₂ i₁).sub i₂
  have ha₄ (i₁ i₂ i₃) : (Tower.attach (dec.r₄ i₁ i₂ i₃) (dec.h₄ i₁ i₂ i₃)).Admissible := dec.eq₄ i₁ i₂ i₃ ▸ (ha₃ i₁ i₂).sub i₃
  have ha₅ (i₁ i₂ i₃ i₄) : (Tower.attach (dec.r₅ i₁ i₂ i₃ i₄) (dec.h₅ i₁ i₂ i₃ i₄)).Admissible :=
    dec.eq₅ i₁ i₂ i₃ i₄ ▸ (ha₄ i₁ i₂ i₃).sub i₄
  rcases j with ⟨i₁, i₂, i₃, i₄, i₅⟩
  have hsub5 : (dec.stage6 ⟨i₁, i₂, i₃, i₄, i₅⟩).interiorSupport ⊆ (dec.h₅ i₁ i₂ i₃ i₄ i₅).interiorSupport :=
    congrArg Tower.interiorSupport (dec.eq₆ i₁ i₂ i₃ i₄ i₅) ▸ Tower.stageInterior_subset _
  have hsub4 : (dec.h₅ i₁ i₂ i₃ i₄ i₅).interiorSupport ⊆ (dec.h₄ i₁ i₂ i₃ i₄).interiorSupport :=
    (dec.h₅ _ _ _ _ _).nostrict.trans (congrArg Tower.interiorSupport (dec.eq₅ _ _ _ _) ▸ (ha₅ _ _ _ _).inside _)
  have hsub3 : (dec.h₄ i₁ i₂ i₃ i₄).interiorSupport ⊆ (dec.h₃ i₁ i₂ i₃).interiorSupport :=
    (dec.h₄ _ _ _ _).nostrict.trans (congrArg Tower.interiorSupport (dec.eq₄ _ _ _) ▸ (ha₄ _ _ _).inside _)
  have hsub2 : (dec.h₃ i₁ i₂ i₃).interiorSupport ⊆ (dec.h₂ i₁ i₂).interiorSupport :=
    (dec.h₃ _ _ _).nostrict.trans (congrArg Tower.interiorSupport (dec.eq₃ _ _) ▸ (ha₃ _ _).inside _)
  have hsub1 : (dec.h₂ i₁ i₂).interiorSupport ⊆ (dec.h₁ i₁).interiorSupport :=
    (dec.h₂ _ _).nostrict.trans (congrArg Tower.interiorSupport (dec.eq₂ _) ▸ (ha₂ _).inside _)
  have h4 := hsub5.trans hsub4
  have h3 := h4.trans hsub3
  have h2 := h3.trans hsub2
  have h1 := h2.trans hsub1
  unfold SixLevelTowerDecomp.body5Support
  refine Disjoint.union_right (Disjoint.union_right (Disjoint.union_right (Disjoint.union_right
    ((ha₁.interior_disjoint i₁).mono_left h1)
    (disjoint_iUnion_right.mpr fun k₁ => ?_))
    (disjoint_iUnion_right.mpr fun k₁ => disjoint_iUnion_right.mpr fun k₂ => ?_))
    (disjoint_iUnion_right.mpr fun k₁ => disjoint_iUnion_right.mpr fun k₂ => disjoint_iUnion_right.mpr fun k₃ => ?_))
    (disjoint_iUnion_right.mpr fun k₁ => disjoint_iUnion_right.mpr fun k₂ =>
      disjoint_iUnion_right.mpr fun k₃ => disjoint_iUnion_right.mpr fun k₄ => ?_)
  · by_cases e1 : k₁ = i₁
    · subst k₁; exact ((ha₂ i₁).interior_disjoint i₂).mono_left h2
    · exact (ha₁.sibling_interior_disjoint (Ne.symm e1)).mono h1 (congrArg Tower.support (dec.eq₂ k₁) ▸ Tower.stage _)
  · by_cases e1 : k₁ = i₁
    · subst k₁; by_cases e2 : k₂ = i₂
      · subst k₂; exact ((ha₃ i₁ i₂).interior_disjoint i₃).mono_left h3
      · exact ((ha₂ i₁).sibling_interior_disjoint (Ne.symm e2)).mono h2 (congrArg Tower.support (dec.eq₃ i₁ k₂) ▸ Tower.stage _)
    · exact (ha₁.sibling_interior_disjoint (Ne.symm e1)).mono h1
        ((congrArg Tower.support (dec.eq₃ k₁ k₂) ▸ Tower.stage _).trans (congrArg Tower.support (dec.eq₂ k₁) ▸ Tower.child_subset _ k₂))
  · by_cases e1 : k₁ = i₁
    · subst k₁; by_cases e2 : k₂ = i₂
      · subst k₂; by_cases e3 : k₃ = i₃
        · subst k₃; exact ((ha₄ i₁ i₂ i₃).interior_disjoint i₄).mono_left h4
        · exact ((ha₃ i₁ i₂).sibling_interior_disjoint (Ne.symm e3)).mono h3 (congrArg Tower.support (dec.eq₄ i₁ i₂ k₃) ▸ Tower.stage _)
      · exact ((ha₂ i₁).sibling_interior_disjoint (Ne.symm e2)).mono h2
          ((congrArg Tower.support (dec.eq₄ i₁ k₂ k₃) ▸ Tower.stage _).trans (congrArg Tower.support (dec.eq₃ i₁ k₂) ▸ Tower.child_subset _ k₃))
    · exact (ha₁.sibling_interior_disjoint (Ne.symm e1)).mono h1
        (((congrArg Tower.support (dec.eq₄ k₁ k₂ k₃) ▸ Tower.stage _).trans (congrArg Tower.support (dec.eq₃ k₁ k₂) ▸ Tower.child_subset _ k₃)).trans
          (congrArg Tower.support (dec.eq₂ k₁) ▸ Tower.child_subset _ k₂))
  · by_cases e1 : k₁ = i₁
    · subst k₁; by_cases e2 : k₂ = i₂
      · subst k₂; by_cases e3 : k₃ = i₃
        · subst k₃; by_cases e4 : k₄ = i₄
          · subst k₄; exact ((ha₅ i₁ i₂ i₃ i₄).interior_disjoint i₅).mono_left hsub5
          · exact ((ha₄ i₁ i₂ i₃).sibling_interior_disjoint (Ne.symm e4)).mono h4 (congrArg Tower.support (dec.eq₅ i₁ i₂ i₃ k₄) ▸ Tower.stage _)
        · exact ((ha₃ i₁ i₂).sibling_interior_disjoint (Ne.symm e3)).mono h3
            ((congrArg Tower.support (dec.eq₅ i₁ i₂ k₃ k₄) ▸ Tower.stage _).trans (congrArg Tower.support (dec.eq₄ i₁ i₂ k₃) ▸ Tower.child_subset _ k₄))
      · exact ((ha₂ i₁).sibling_interior_disjoint (Ne.symm e2)).mono h2
          (((congrArg Tower.support (dec.eq₅ i₁ k₂ k₃ k₄) ▸ Tower.stage _).trans (congrArg Tower.support (dec.eq₄ i₁ k₂ k₃) ▸ Tower.child_subset _ k₄)).trans
            (congrArg Tower.support (dec.eq₃ i₁ k₂) ▸ Tower.child_subset _ k₃))
    · exact (ha₁.sibling_interior_disjoint (Ne.symm e1)).mono h1
        ((((congrArg Tower.support (dec.eq₅ k₁ k₂ k₃ k₄) ▸ Tower.stage _).trans (congrArg Tower.support (dec.eq₄ k₁ k₂ k₃) ▸ Tower.child_subset _ k₄)).trans
          (congrArg Tower.support (dec.eq₃ k₁ k₂) ▸ Tower.child_subset _ k₃)).trans (congrArg Tower.support (dec.eq₂ k₁) ▸ Tower.child_subset _ k₂))

/-- Pairwise disjointness of Stage-6 interiors across distinct Stage-5 outlets. -/
lemma p1bStep3_stage6_pw {T : Tower} (dec : SixLevelTowerDecomp T) (ha : T.Admissible) :
    Pairwise fun j₁ j₂ : dec.Stage5Idx =>
      Disjoint (dec.stage6 j₁).interiorSupport (dec.stage6 j₂).interiorSupport := by
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ ha
  have ha₂ (i₁) : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).Admissible := dec.eq₂ i₁ ▸ ha₁.sub i₁
  have ha₃ (i₁ i₂) : (Tower.attach (dec.r₃ i₁ i₂) (dec.h₃ i₁ i₂)).Admissible := dec.eq₃ i₁ i₂ ▸ (ha₂ i₁).sub i₂
  have ha₄ (i₁ i₂ i₃) : (Tower.attach (dec.r₄ i₁ i₂ i₃) (dec.h₄ i₁ i₂ i₃)).Admissible := dec.eq₄ i₁ i₂ i₃ ▸ (ha₃ i₁ i₂).sub i₃
  have ha₅ (i₁ i₂ i₃ i₄) : (Tower.attach (dec.r₅ i₁ i₂ i₃ i₄) (dec.h₅ i₁ i₂ i₃ i₄)).Admissible :=
    dec.eq₅ i₁ i₂ i₃ i₄ ▸ (ha₄ i₁ i₂ i₃).sub i₄
  rintro ⟨a₁, a₂, a₃, a₄, a₅⟩ ⟨b₁, b₂, b₃, b₄, b₅⟩ hne
  have hsub (i₁ i₂ i₃ i₄ i₅) :
      (dec.stage6 ⟨i₁, i₂, i₃, i₄, i₅⟩).interiorSupport ⊆ (dec.h₅ i₁ i₂ i₃ i₄ i₅).interiorSupport :=
    congrArg Tower.interiorSupport (dec.eq₆ i₁ i₂ i₃ i₄ i₅) ▸ Tower.stageInterior_subset _
  have hup4 (i₁ i₂ i₃ i₄ i₅) := (dec.h₅ i₁ i₂ i₃ i₄ i₅).nostrict.trans (congrArg Tower.interiorSupport (dec.eq₅ i₁ i₂ i₃ i₄) ▸ (ha₅ i₁ i₂ i₃ i₄).inside i₅)
  have hup3 (i₁ i₂ i₃ i₄) := (dec.h₄ i₁ i₂ i₃ i₄).nostrict.trans (congrArg Tower.interiorSupport (dec.eq₄ i₁ i₂ i₃) ▸ (ha₄ i₁ i₂ i₃).inside i₄)
  have hup2 (i₁ i₂ i₃) := (dec.h₃ i₁ i₂ i₃).nostrict.trans (congrArg Tower.interiorSupport (dec.eq₃ i₁ i₂) ▸ (ha₃ i₁ i₂).inside i₃)
  have hup1 (i₁ i₂) := (dec.h₂ i₁ i₂).nostrict.trans (congrArg Tower.interiorSupport (dec.eq₂ i₁) ▸ (ha₂ i₁).inside i₂)
  by_cases h1 : a₁ = b₁
  · subst b₁; by_cases h2 : a₂ = b₂
    · subst b₂; by_cases h3 : a₃ = b₃
      · subst b₃; by_cases h4 : a₄ = b₄
        · subst b₄; exact ((ha₅ a₁ a₂ a₃ a₄).apart (fun h => hne (by subst h; rfl))).mono (hsub _ _ _ _ _) (hsub _ _ _ _ _)
        · exact ((ha₄ a₁ a₂ a₃).apart h4).mono ((hsub _ _ _ _ _).trans (hup4 _ _ _ _ _)) ((hsub _ _ _ _ _).trans (hup4 _ _ _ _ _))
      · exact ((ha₃ a₁ a₂).apart h3).mono (((hsub _ _ _ _ _).trans (hup4 _ _ _ _ _)).trans (hup3 _ _ _ _))
          (((hsub _ _ _ _ _).trans (hup4 _ _ _ _ _)).trans (hup3 _ _ _ _))
    · exact ((ha₂ a₁).apart h2).mono ((((hsub _ _ _ _ _).trans (hup4 _ _ _ _ _)).trans (hup3 _ _ _ _)).trans (hup2 _ _ _))
        ((((hsub _ _ _ _ _).trans (hup4 _ _ _ _ _)).trans (hup3 _ _ _ _)).trans (hup2 _ _ _))
  · exact (ha₁.apart h1).mono (((((hsub _ _ _ _ _).trans (hup4 _ _ _ _ _)).trans (hup3 _ _ _ _)).trans (hup2 _ _ _)).trans (hup1 _ _))
      (((((hsub _ _ _ _ _).trans (hup4 _ _ _ _ _)).trans (hup3 _ _ _ _)).trans (hup2 _ _ _)).trans (hup1 _ _))

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

set_option maxHeartbeats 1600000 in
/-- **Global Stage-6 Embedded Model Disk Family (`p1bStep3_stage6_embedded_modelDisk`)**:
Given `T6 : P1BDirectRerootedSixLevel D H5.U k`, `dec : SixLevelTowerDecomp T6.tower`, and
minimal collar `L_min ⊆ T6.L` disjoint from `⋃ i₁, (dec.h₁ i₁).support`, builds:
- pairwise-disjoint open model rooms `U_priv j` for every `(-)`-side Stage-5 outlet `j`,
- shrunk open rooms `U_mod' t ⊆ T6.U_mod t.1` for every `(+)`-side terminal `t`,
- globally embedded model disks `D_parent j` spanning `(dec.stage5OutletCircle j.1).chart` inside `U_priv j`,
all disjoint from `K_keep := dec.body5Support ∪ L_min ∪ ⋃ jP, (dec.stage6 jP).support`! -/
theorem p1bStep3_stage6_embedded_modelDisk
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower)
    {L_min : Set complexTwoSpace}
    (hLmin_cpt : IsCompact L_min) (hLmin_sub : L_min ⊆ T6.L)
    (hLmin_disj : Disjoint L_min (⋃ i₁ : dec.r₁.Outlet, (dec.h₁ i₁).support)) :
    let NegIdx := {j : dec.Stage5Idx // dec.isPlus5 j = false}
    let PosTerm := {t : T6.tower.Terminal // dec.isPlusTerminal t = true}
    let K_keep : Set complexTwoSpace :=
      dec.body5Support ∪ L_min ∪ ⋃ j : {j : dec.Stage5Idx // dec.isPlus5 j = true}, (dec.stage6 j.1).support
    ∃ (U_priv : NegIdx → Set complexTwoSpace)
      (U_mod' : PosTerm → Set complexTwoSpace)
      (D_parent : NegIdx → ambientSelfMap),
      (∀ j, IsOpen (U_priv j)) ∧
      (∀ j, Disjoint (U_priv j) K_keep) ∧
      Pairwise (fun j₁ j₂ => Disjoint (U_priv j₁) (U_priv j₂)) ∧
      (∀ t, IsOpen (U_mod' t)) ∧
      (∀ t, U_mod' t ⊆ T6.U_mod t.1) ∧
      (∀ t, T6.D_o t.1 '' zeroSlice (ball (0 : ℂ) 1) ⊆ U_mod' t) ∧
      (∀ j t, Disjoint (U_priv j) (U_mod' t)) ∧
      (∀ j, DiffeoOn (D_parent j) (zeroSlice closedUnitDisk)) ∧
      (∀ j, SameBoundaryGerm (D_parent j) (dec.stage5OutletCircle j.1).chart) ∧
      (∀ j, D_parent j '' zeroSlice (ball (0 : ℂ) 1) ⊆ U_priv j) := by
  classical
  intro NegIdx PosTerm K_keep
  have : Finite dec.Stage5Idx := dec.finite_stage5Idx
  have : Finite NegIdx := inferInstance
  have : Finite T6.tower.Terminal := Finite.of_equiv _ dec.terminalToSigma.symm
  have : Finite PosTerm := inferInstance
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6.admissible
  have ha₂ (i₁) : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).Admissible := dec.eq₂ i₁ ▸ ha₁.sub i₁
  have ha₃ (i₁ i₂) : (Tower.attach (dec.r₃ i₁ i₂) (dec.h₃ i₁ i₂)).Admissible := dec.eq₃ i₁ i₂ ▸ (ha₂ i₁).sub i₂
  have ha₄ (i₁ i₂ i₃) : (Tower.attach (dec.r₄ i₁ i₂ i₃) (dec.h₄ i₁ i₂ i₃)).Admissible := dec.eq₄ i₁ i₂ i₃ ▸ (ha₃ i₁ i₂).sub i₃
  have ha₅ (i₁ i₂ i₃ i₄) : (Tower.attach (dec.r₅ i₁ i₂ i₃ i₄) (dec.h₅ i₁ i₂ i₃ i₄)).Admissible :=
    dec.eq₅ i₁ i₂ i₃ i₄ ▸ (ha₄ i₁ i₂ i₃).sub i₄
  have ha₆ (j : dec.Stage5Idx) : (Tower.attach (dec.stage6 j) (dec.h₆ j.1 j.2.1 j.2.2.1 j.2.2.2.1 j.2.2.2.2)).Admissible :=
    dec.eq₆ j.1 j.2.1 j.2.2.1 j.2.2.2.1 j.2.2.2.2 ▸ (ha₅ j.1 j.2.1 j.2.2.1 j.2.2.2.1).sub j.2.2.2.2
  have hg_germ (j : dec.Stage5Idx) :
      SameBoundaryGerm (dec.stage6 j).surface.attachingBoundary.chart (dec.stage5OutletCircle j).chart := by
    have h := (ha₅ j.1 j.2.1 j.2.2.1 j.2.2.2.1).entry j.2.2.2.2
    rw [dec.eq₆ j.1 j.2.1 j.2.2.1 j.2.2.2.1 j.2.2.2.2] at h; exact h
  have hr₅_int_in_h₁ (j : dec.Stage5Idx) :
      (dec.r₅ j.1 j.2.1 j.2.2.1 j.2.2.2.1).interiorSupport ⊆ (dec.h₁ j.1).support :=
    ((((dec.r₅ _ _ _ _).nostrict.trans ((congrArg Tower.support (dec.eq₅ _ _ _ _)).symm ▸ Tower.stage _)).trans
      ((congrArg Tower.support (dec.eq₄ _ _ _)).symm ▸ Tower.child_subset (dec.h₄ _ _ _) _)).trans
      ((congrArg Tower.support (dec.eq₃ _ _)).symm ▸ Tower.child_subset (dec.h₃ _ _) _)).trans
      ((congrArg Tower.support (dec.eq₂ _)).symm ▸ Tower.child_subset (dec.h₂ _) _)
  have hg_in_r₅int (j : dec.Stage5Idx) :
      (dec.stage5OutletCircle j).support ⊆ (dec.r₅ j.1 j.2.1 j.2.2.1 j.2.2.2.1).interiorSupport :=
    (dec.r₅ j.1 j.2.1 j.2.2.1 j.2.2.2.1).tips j.2.2.2.2
  have hKkeep_sub : K_keep ⊆ T6.tower.support ∪ T6.L := by
    refine union_subset (union_subset (dec.body5Support_subset.trans subset_union_left)
      (hLmin_sub.trans subset_union_right))
      (iUnion_subset fun j => (dec.stage6_subset j.1).trans subset_union_left)
  have hbody5_cpt : IsCompact dec.body5Support := by
    unfold SixLevelTowerDecomp.body5Support
    have hF1 : Finite dec.r₁.Outlet := inferInstance
    have hF2 : ∀ i₁, Finite (dec.r₂ i₁).Outlet := fun _ => inferInstance
    have hF3 : ∀ i₁ i₂, Finite (dec.r₃ i₁ i₂).Outlet := fun _ _ => inferInstance
    have hF4 : ∀ i₁ i₂ i₃, Finite (dec.r₄ i₁ i₂ i₃).Outlet := fun _ _ _ => inferInstance
    exact (((dec.r₁.compact_support.union (isCompact_iUnion_fin hF1 fun _ => (dec.r₂ _).compact_support)).union
      (isCompact_iUnion_fin hF1 fun k₁ => isCompact_iUnion_fin (hF2 k₁) fun _ => (dec.r₃ _ _).compact_support)).union
      (isCompact_iUnion_fin hF1 fun k₁ => isCompact_iUnion_fin (hF2 k₁) fun k₂ =>
        isCompact_iUnion_fin (hF3 k₁ k₂) fun _ => (dec.r₄ _ _ _).compact_support)).union
      (isCompact_iUnion_fin hF1 fun k₁ => isCompact_iUnion_fin (hF2 k₁) fun k₂ =>
        isCompact_iUnion_fin (hF3 k₁ k₂) fun k₃ => isCompact_iUnion_fin (hF4 k₁ k₂ k₃) fun _ =>
          (dec.r₅ _ _ _ _).compact_support)
  have hKkeep_cpt : IsCompact K_keep :=
    (hbody5_cpt.union hLmin_cpt).union (isCompact_iUnion fun j => (dec.stage6 j.1).compact_support)
  have hst6_disj_body5 : ∀ j : dec.Stage5Idx, Disjoint (dec.stage6 j).interiorSupport dec.body5Support :=
    p1bStep3_stage6_disj_body5 dec T6.admissible
  have hst6_pw : Pairwise fun j₁ j₂ : dec.Stage5Idx =>
      Disjoint (dec.stage6 j₁).interiorSupport (dec.stage6 j₂).interiorSupport :=
    p1bStep3_stage6_pw dec T6.admissible
  -- Stage-5 parent index type and projection:
  let ParIdx := Σ i₁ : dec.r₁.Outlet, Σ i₂ : (dec.r₂ i₁).Outlet, Σ i₃ : (dec.r₃ i₁ i₂).Outlet, (dec.r₄ i₁ i₂ i₃).Outlet
  have hFPar : Finite ParIdx := by
    have : Finite dec.r₁.Outlet := inferInstance
    have : ∀ i₁, Finite (dec.r₂ i₁).Outlet := fun _ => inferInstance
    have : ∀ i₁ i₂, Finite (dec.r₃ i₁ i₂).Outlet := fun _ _ => inferInstance
    have : ∀ i₁ i₂ i₃, Finite (dec.r₄ i₁ i₂ i₃).Outlet := fun _ _ _ => inferInstance
    exact Finite.instSigma
  let parOf (j : dec.Stage5Idx) : ParIdx := ⟨j.1, j.2.1, j.2.2.1, j.2.2.2.1⟩
  -- Helper: for `j : NegIdx`, `(dec.r₅ ...).interiorSupport` is disjoint from EVERY piece of `K_keep`
  -- EXCEPT `(dec.r₅ ...).support`, and disjoint from all `T6.D_o t '' zeroSlice closedUnitDisk` and
  -- all `(dec.stage6 j').support` with a different Stage-5 parent!
  have hr₅_disj_other : ∀ j : NegIdx,
      let R5 := dec.r₅ j.1.1 j.1.2.1 j.1.2.2.1 j.1.2.2.2.1
      ∃ K_other : Set complexTwoSpace, IsCompact K_other ∧
        K_keep ⊆ R5.support ∪ K_other ∧ Disjoint R5.interiorSupport K_other ∧
        (∀ t : T6.tower.Terminal, T6.D_o t '' zeroSlice closedUnitDisk ⊆ K_other) ∧
        (∀ j' : dec.Stage5Idx, parOf j' ≠ parOf j.1 → (dec.stage6 j').support ⊆ K_other) := by
    rintro ⟨⟨i₁, i₂, i₃, i₄, i₅⟩, hj_neg⟩ R5
    have h4 : R5.interiorSupport ⊆ (dec.h₄ i₁ i₂ i₃ i₄).interiorSupport :=
      congrArg Tower.interiorSupport (dec.eq₅ i₁ i₂ i₃ i₄) ▸ Tower.stageInterior_subset _
    have h3 : R5.interiorSupport ⊆ (dec.h₃ i₁ i₂ i₃).interiorSupport :=
      h4.trans ((dec.h₄ _ _ _ _).nostrict.trans (congrArg Tower.interiorSupport (dec.eq₄ _ _ _) ▸ (ha₄ _ _ _).inside _))
    have h2 : R5.interiorSupport ⊆ (dec.h₂ i₁ i₂).interiorSupport :=
      h3.trans ((dec.h₃ _ _ _).nostrict.trans (congrArg Tower.interiorSupport (dec.eq₃ _ _) ▸ (ha₃ _ _).inside _))
    have h1 : R5.interiorSupport ⊆ (dec.h₁ i₁).interiorSupport :=
      h2.trans ((dec.h₂ _ _).nostrict.trans (congrArg Tower.interiorSupport (dec.eq₂ _) ▸ (ha₂ _).inside _))
    have hD_cl_disj : ∀ t : T6.tower.Terminal, Disjoint R5.interiorSupport (T6.D_o t '' zeroSlice closedUnitDisk) := fun t => by
      have hsplit : T6.D_o t '' zeroSlice closedUnitDisk ⊆ T6.U_mod t ∪ (T6.tower.terminalBoundary t).support := by
        rintro _ ⟨⟨z, w⟩, ⟨hz, hw⟩, rfl⟩
        have hw0 : w = 0 := hw; subst hw0
        rcases lt_or_eq_of_le (mem_closedUnitDisk_iff.mp hz) with hlt | heq
        · exact Or.inl (T6.model_disk t ⟨(z, 0), ⟨mem_ball_zero_iff.mpr hlt, rfl⟩, rfl⟩)
        · exact Or.inr ⟨(z, 0), attachingCircle_iff.mpr ⟨heq, rfl⟩,
            (mem_of_mem_nhds (mem_nhdsSet_iff_forall.mp (T6.D_germ t) (z, 0) (attachingCircle_iff.mpr ⟨heq, rfl⟩))).symm⟩
      refine (Disjoint.union_right ?_ ?_).mono_right hsplit
      · exact (T6.model_avoid t).symm.mono_left
          (((R5.nostrict.trans (fun _ hx => Or.inr (mem_iUnion.mpr ⟨i₁, mem_iUnion.mpr ⟨i₂,
            mem_iUnion.mpr ⟨i₃, mem_iUnion.mpr ⟨i₄, hx⟩⟩⟩⟩))).trans dec.body5Support_subset).trans subset_union_left)
      · rcases ht_eq : dec.terminalToSigma t with ⟨j', o'⟩
        have ht_bdy : (T6.tower.terminalBoundary t).support ⊆ (dec.stage6 j').interiorSupport := by
          have ht1 : t = dec.terminalToSigma.symm ⟨j', o'⟩ := by rw [← ht_eq, Equiv.symm_apply_apply]
          rw [ht1, dec.terminalBoundary_symm j' o', (ha₆ j').entry o' |>.framedCircle_image_eq]
          exact (dec.stage6 j').tips o'
        exact (hst6_disj_body5 j').symm.mono
          (R5.nostrict.trans fun _ hx => Or.inr (mem_iUnion.mpr ⟨i₁, mem_iUnion.mpr ⟨i₂,
            mem_iUnion.mpr ⟨i₃, mem_iUnion.mpr ⟨i₄, hx⟩⟩⟩⟩)) ht_bdy
    let K_diff_st6 : Set complexTwoSpace :=
      ⋃ j' : {j' : dec.Stage5Idx // parOf j' ≠ ⟨i₁, i₂, i₃, i₄⟩}, (dec.stage6 j'.1).support
    let K_other : Set complexTwoSpace :=
      dec.r₁.support ∪
      (⋃ k₁, (dec.r₂ k₁).support) ∪
      (⋃ k₁, ⋃ k₂, (dec.r₃ k₁ k₂).support) ∪
      (⋃ k₁, ⋃ k₂, ⋃ k₃, (dec.r₄ k₁ k₂ k₃).support) ∪
      (⋃ s : {s : ParIdx // s ≠ ⟨i₁, i₂, i₃, i₄⟩}, (dec.r₅ s.1.1 s.1.2.1 s.1.2.2.1 s.1.2.2.2).support) ∪
      L_min ∪
      (⋃ t : T6.tower.Terminal, T6.D_o t '' zeroSlice closedUnitDisk) ∪
      K_diff_st6
    have hKother_cpt : IsCompact K_other := by
      have hF1 : Finite dec.r₁.Outlet := inferInstance
      have hF2 : ∀ k₁, Finite (dec.r₂ k₁).Outlet := fun _ => inferInstance
      have hF3 : ∀ k₁ k₂, Finite (dec.r₃ k₁ k₂).Outlet := fun _ _ => inferInstance
      have hF4 : ∀ k₁ k₂ k₃, Finite (dec.r₄ k₁ k₂ k₃).Outlet := fun _ _ _ => inferInstance
      have hFsubPar : Finite {s : ParIdx // s ≠ ⟨i₁, i₂, i₃, i₄⟩} := @Subtype.finite _ hFPar _
      have hFsub5 : Finite {j' : dec.Stage5Idx // parOf j' ≠ ⟨i₁, i₂, i₃, i₄⟩} := Subtype.finite
      have hD_cpt (t : T6.tower.Terminal) : IsCompact (T6.D_o t '' zeroSlice closedUnitDisk) :=
        (isCompact_closedUnitDisk.prod isCompact_singleton).image_of_continuousOn (T6.D_diffeo t).cont
      exact ((((((dec.r₁.compact_support.union (isCompact_iUnion_fin hF1 fun _ => (dec.r₂ _).compact_support)).union
        (isCompact_iUnion_fin hF1 fun k₁ => isCompact_iUnion_fin (hF2 k₁) fun _ => (dec.r₃ _ _).compact_support)).union
        (isCompact_iUnion_fin hF1 fun k₁ => isCompact_iUnion_fin (hF2 k₁) fun k₂ =>
          isCompact_iUnion_fin (hF3 k₁ k₂) fun _ => (dec.r₄ _ _ _).compact_support)).union
        (isCompact_iUnion_fin hFsubPar fun s => (dec.r₅ s.1.1 s.1.2.1 s.1.2.2.1 s.1.2.2.2).compact_support)).union
        hLmin_cpt).union (isCompact_iUnion hD_cpt)).union
        (isCompact_iUnion_fin hFsub5 fun j' => (dec.stage6 j'.1).compact_support)
    have hdisj_st6_diff : ∀ j' : dec.Stage5Idx, parOf j' ≠ ⟨i₁, i₂, i₃, i₄⟩ →
        Disjoint R5.interiorSupport (dec.stage6 j').support := by
      rintro ⟨k₁, k₂, k₃, k₄, k₅⟩ hdiff
      have hst_h4 : (dec.stage6 ⟨k₁, k₂, k₃, k₄, k₅⟩).support ⊆ (dec.h₄ k₁ k₂ k₃ k₄).support :=
        ((congrArg Tower.support (dec.eq₆ _ _ _ _ _)).symm ▸ Tower.stage _).trans
          ((congrArg Tower.support (dec.eq₅ _ _ _ _)).symm ▸ Tower.child_subset (dec.h₅ _ _ _ _) k₅)
      have hh4_h3 : (dec.h₄ k₁ k₂ k₃ k₄).support ⊆ (dec.h₃ k₁ k₂ k₃).support :=
        (congrArg Tower.support (dec.eq₄ _ _ _)).symm ▸ Tower.child_subset (dec.h₄ _ _ _) k₄
      have hh3_h2 : (dec.h₃ k₁ k₂ k₃).support ⊆ (dec.h₂ k₁ k₂).support :=
        (congrArg Tower.support (dec.eq₃ _ _)).symm ▸ Tower.child_subset (dec.h₃ _ _) k₃
      have hh2_h1 : (dec.h₂ k₁ k₂).support ⊆ (dec.h₁ k₁).support :=
        (congrArg Tower.support (dec.eq₂ _)).symm ▸ Tower.child_subset (dec.h₂ _) k₂
      by_cases e1 : k₁ = i₁
      · subst e1; by_cases e2 : k₂ = i₂
        · subst e2; by_cases e3 : k₃ = i₃
          · subst e3; by_cases e4 : k₄ = i₄
            · subst e4; exact (hdiff rfl).elim
            · exact ((ha₄ k₁ k₂ k₃).sibling_interior_disjoint (Ne.symm e4)).mono h4 hst_h4
          · exact ((ha₃ k₁ k₂).sibling_interior_disjoint (Ne.symm e3)).mono h3 (hst_h4.trans hh4_h3)
        · exact ((ha₂ k₁).sibling_interior_disjoint (Ne.symm e2)).mono h2 ((hst_h4.trans hh4_h3).trans hh3_h2)
      · exact (ha₁.sibling_interior_disjoint (Ne.symm e1)).mono h1 (((hst_h4.trans hh4_h3).trans hh3_h2).trans hh2_h1)
    refine ⟨K_other, hKother_cpt, ?_, ?_,
      fun t => (subset_iUnion (fun t : T6.tower.Terminal => T6.D_o t '' zeroSlice closedUnitDisk) t).trans
        (subset_union_right.trans subset_union_left),
      fun j' hj' => (subset_iUnion (fun x : {j' : dec.Stage5Idx // parOf j' ≠ ⟨i₁, i₂, i₃, i₄⟩} => (dec.stage6 x.1).support) ⟨j', hj'⟩).trans subset_union_right⟩
    · rintro x ((((((hx1 | hx2) | hx3) | hx4) | hx5) | hxL) | hxp)
      · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx1)))))))
      · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx2)))))))
      · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx3))))))
      · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx4)))))
      · rcases mem_iUnion.mp hx5 with ⟨k₁, hx5⟩; rcases mem_iUnion.mp hx5 with ⟨k₂, hx5⟩
        rcases mem_iUnion.mp hx5 with ⟨k₃, hx5⟩; rcases mem_iUnion.mp hx5 with ⟨k₄, hx5⟩
        by_cases heq : (⟨k₁, k₂, k₃, k₄⟩ : ParIdx) = ⟨i₁, i₂, i₃, i₄⟩
        · cases heq; exact Or.inl hx5
        · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨⟨k₁, k₂, k₃, k₄⟩, heq⟩, hx5⟩)))))
      · exact Or.inr (Or.inl (Or.inl (Or.inr hxL)))
      · rcases mem_iUnion.mp hxp with ⟨⟨jP, hjP⟩, hx_jP⟩
        have hdiff : parOf jP ≠ ⟨i₁, i₂, i₃, i₄⟩ := by
          intro hpar
          rcases jP with ⟨a₁, a₂, a₃, a₄, a₅⟩
          dsimp only [parOf] at hpar; cases hpar
          change dec.isPlus2 i₂ = true at hjP; change dec.isPlus2 i₂ = false at hj_neg
          rw [hjP] at hj_neg; cases hj_neg
        exact Or.inr (Or.inr (mem_iUnion.mpr ⟨⟨jP, hdiff⟩, hx_jP⟩))
    · refine Disjoint.union_right (Disjoint.union_right (Disjoint.union_right (Disjoint.union_right
        (Disjoint.union_right (Disjoint.union_right (Disjoint.union_right
          ((ha₁.interior_disjoint i₁).mono_left h1)
          (disjoint_iUnion_right.mpr fun k₁ => ?_))
          (disjoint_iUnion_right.mpr fun k₁ => disjoint_iUnion_right.mpr fun k₂ => ?_))
          (disjoint_iUnion_right.mpr fun k₁ => disjoint_iUnion_right.mpr fun k₂ => disjoint_iUnion_right.mpr fun k₃ => ?_))
          (disjoint_iUnion_right.mpr fun s => ?_))
          (hLmin_disj.symm.mono_left ((hr₅_int_in_h₁ ⟨i₁, i₂, i₃, i₄, i₅⟩).trans (subset_iUnion (fun k₁ => (dec.h₁ k₁).support) i₁))))
        (disjoint_iUnion_right.mpr hD_cl_disj))
        (disjoint_iUnion_right.mpr fun j' => hdisj_st6_diff j'.1 j'.2)
      · by_cases e1 : k₁ = i₁
        · subst k₁; exact ((ha₂ i₁).interior_disjoint i₂).mono_left h2
        · exact (ha₁.sibling_interior_disjoint (Ne.symm e1)).mono h1 (congrArg Tower.support (dec.eq₂ k₁) ▸ Tower.stage _)
      · by_cases e1 : k₁ = i₁
        · subst k₁; by_cases e2 : k₂ = i₂
          · subst k₂; exact ((ha₃ i₁ i₂).interior_disjoint i₃).mono_left h3
          · exact ((ha₂ i₁).sibling_interior_disjoint (Ne.symm e2)).mono h2 (congrArg Tower.support (dec.eq₃ i₁ k₂) ▸ Tower.stage _)
        · exact (ha₁.sibling_interior_disjoint (Ne.symm e1)).mono h1
            ((congrArg Tower.support (dec.eq₃ k₁ k₂) ▸ Tower.stage _).trans (congrArg Tower.support (dec.eq₂ k₁) ▸ Tower.child_subset _ k₂))
      · by_cases e1 : k₁ = i₁
        · subst k₁; by_cases e2 : k₂ = i₂
          · subst k₂; by_cases e3 : k₃ = i₃
            · subst k₃; exact ((ha₄ i₁ i₂ i₃).interior_disjoint i₄).mono_left h4
            · exact ((ha₃ i₁ i₂).sibling_interior_disjoint (Ne.symm e3)).mono h3 (congrArg Tower.support (dec.eq₄ i₁ i₂ k₃) ▸ Tower.stage _)
          · exact ((ha₂ i₁).sibling_interior_disjoint (Ne.symm e2)).mono h2
              ((congrArg Tower.support (dec.eq₄ i₁ k₂ k₃) ▸ Tower.stage _).trans (congrArg Tower.support (dec.eq₃ i₁ k₂) ▸ Tower.child_subset _ k₃))
        · exact (ha₁.sibling_interior_disjoint (Ne.symm e1)).mono h1
            (((congrArg Tower.support (dec.eq₄ k₁ k₂ k₃) ▸ Tower.stage _).trans (congrArg Tower.support (dec.eq₃ k₁ k₂) ▸ Tower.child_subset _ k₃)).trans
              (congrArg Tower.support (dec.eq₂ k₁) ▸ Tower.child_subset _ k₂))
      · rcases s with ⟨⟨k₁, k₂, k₃, k₄⟩, hne⟩
        by_cases e1 : k₁ = i₁
        · subst k₁; by_cases e2 : k₂ = i₂
          · subst k₂; by_cases e3 : k₃ = i₃
            · subst k₃; by_cases e4 : k₄ = i₄
              · subst k₄; exact (hne rfl).elim
              · exact ((ha₄ i₁ i₂ i₃).sibling_interior_disjoint (Ne.symm e4)).mono h4 (congrArg Tower.support (dec.eq₅ i₁ i₂ i₃ k₄) ▸ Tower.stage _)
            · exact ((ha₃ i₁ i₂).sibling_interior_disjoint (Ne.symm e3)).mono h3
                ((congrArg Tower.support (dec.eq₅ i₁ i₂ k₃ k₄) ▸ Tower.stage _).trans (congrArg Tower.support (dec.eq₄ i₁ i₂ k₃) ▸ Tower.child_subset _ k₄))
          · exact ((ha₂ i₁).sibling_interior_disjoint (Ne.symm e2)).mono h2
              (((congrArg Tower.support (dec.eq₅ i₁ k₂ k₃ k₄) ▸ Tower.stage _).trans (congrArg Tower.support (dec.eq₄ i₁ k₂ k₃) ▸ Tower.child_subset _ k₄)).trans
                (congrArg Tower.support (dec.eq₃ i₁ k₂) ▸ Tower.child_subset _ k₃))
        · exact (ha₁.sibling_interior_disjoint (Ne.symm e1)).mono h1
            ((((congrArg Tower.support (dec.eq₅ k₁ k₂ k₃ k₄) ▸ Tower.stage _).trans (congrArg Tower.support (dec.eq₄ k₁ k₂ k₃) ▸ Tower.child_subset _ k₄)).trans
              (congrArg Tower.support (dec.eq₃ k₁ k₂) ▸ Tower.child_subset _ k₃)).trans (congrArg Tower.support (dec.eq₂ k₁) ▸ Tower.child_subset _ k₂))
  -- Separate Stage-5 parents into pairwise-disjoint open neighborhoods `N_par s`:
  let C_par (s : ParIdx) : Set complexTwoSpace :=
    ⋃ i₅ : (dec.r₅ s.1 s.2.1 s.2.2.1 s.2.2.2).Outlet, ((dec.r₅ s.1 s.2.1 s.2.2.1 s.2.2.2).outletCircle i₅).support
  have hCpar_cpt (s : ParIdx) : IsCompact (C_par s) :=
    isCompact_iUnion fun i₅ => isCompact_attachingCircle.image_of_continuousOn
      ((dec.r₅ s.1 s.2.1 s.2.2.1 s.2.2.2).outletCircle i₅).diffeoOn.cont
  have hCpar_pw : Pairwise fun s₁ s₂ : ParIdx => Disjoint (C_par s₁) (C_par s₂) := by
    rintro ⟨a₁, a₂, a₃, a₄⟩ ⟨b₁, b₂, b₃, b₄⟩ hne
    have hsub (k₁ k₂ k₃ k₄) : C_par ⟨k₁, k₂, k₃, k₄⟩ ⊆ (dec.r₅ k₁ k₂ k₃ k₄).interiorSupport :=
      iUnion_subset fun i₅ => (dec.r₅ k₁ k₂ k₃ k₄).tips i₅
    have h4 (k₁ k₂ k₃ k₄) : (dec.r₅ k₁ k₂ k₃ k₄).interiorSupport ⊆ (dec.h₄ k₁ k₂ k₃ k₄).interiorSupport :=
      congrArg Tower.interiorSupport (dec.eq₅ k₁ k₂ k₃ k₄) ▸ Tower.stageInterior_subset _
    have h3 (k₁ k₂ k₃ k₄) : (dec.h₄ k₁ k₂ k₃ k₄).interiorSupport ⊆ (dec.h₃ k₁ k₂ k₃).interiorSupport :=
      (dec.h₄ _ _ _ _).nostrict.trans (congrArg Tower.interiorSupport (dec.eq₄ _ _ _) ▸ (ha₄ _ _ _).inside _)
    have h2 (k₁ k₂ k₃) : (dec.h₃ k₁ k₂ k₃).interiorSupport ⊆ (dec.h₂ k₁ k₂).interiorSupport :=
      (dec.h₃ _ _ _).nostrict.trans (congrArg Tower.interiorSupport (dec.eq₃ _ _) ▸ (ha₃ _ _).inside _)
    have h1 (k₁ k₂) : (dec.h₂ k₁ k₂).interiorSupport ⊆ (dec.h₁ k₁).interiorSupport :=
      (dec.h₂ _ _).nostrict.trans (congrArg Tower.interiorSupport (dec.eq₂ _) ▸ (ha₂ _).inside _)
    by_cases e1 : a₁ = b₁
    · subst b₁; by_cases e2 : a₂ = b₂
      · subst b₂; by_cases e3 : a₃ = b₃
        · subst b₃; by_cases e4 : a₄ = b₄
          · subst b₄; exact (hne rfl).elim
          · exact ((ha₄ a₁ a₂ a₃).apart e4).mono ((hsub _ _ _ _).trans (h4 _ _ _ _)) ((hsub _ _ _ _).trans (h4 _ _ _ _))
        · exact ((ha₃ a₁ a₂).apart e3).mono (((hsub _ _ _ _).trans (h4 _ _ _ _)).trans (h3 _ _ _ _))
            (((hsub _ _ _ _).trans (h4 _ _ _ _)).trans (h3 _ _ _ _))
      · exact ((ha₂ a₁).apart e2).mono ((((hsub _ _ _ _).trans (h4 _ _ _ _)).trans (h3 _ _ _ _)).trans (h2 _ _ _))
          ((((hsub _ _ _ _).trans (h4 _ _ _ _)).trans (h3 _ _ _ _)).trans (h2 _ _ _))
    · exact (ha₁.apart e1).mono (((((hsub _ _ _ _).trans (h4 _ _ _ _)).trans (h3 _ _ _ _)).trans (h2 _ _ _)).trans (h1 _ _))
        (((((hsub _ _ _ _).trans (h4 _ _ _ _)).trans (h3 _ _ _ _)).trans (h2 _ _ _)).trans (h1 _ _))
  obtain ⟨N_par, hNpar_open, hCpar_Npar, _, hNpar_pw⟩ :=
    exists_separated_open_nbhds_of_closure_disjoint_A8 isClosed_empty C_par (fun _ => disjoint_empty _)
      (fun s₁ s₂ hne => by rw [(hCpar_cpt s₁).isClosed.closure_eq]; exact hCpar_pw hne)
  -- Per Stage-5 parent `s`, get collar radius `δ_r5 s` from `p1bStep3_stage5_outletCollar_props`:
  have hδr5_ex : ∀ s : ParIdx, ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ < 1 / 4 ∧
      (∀ i₅ : (dec.r₅ s.1 s.2.1 s.2.2.1 s.2.2.2).Outlet, ∀ z w : ℂ, 1 - δ₀ ≤ ‖z‖ → ‖z‖ < 1 → ‖w‖ ≤ δ₀ →
        ((dec.r₅ s.1 s.2.1 s.2.2.1 s.2.2.2).outletCircle i₅).chart (z, w) ∉ (dec.r₅ s.1 s.2.1 s.2.2.1 s.2.2.2).support) ∧
      (∀ i₅ i₅' : (dec.r₅ s.1 s.2.1 s.2.2.1 s.2.2.2).Outlet, i₅ ≠ i₅' →
        Disjoint (((dec.r₅ s.1 s.2.1 s.2.2.1 s.2.2.2).outletCircle i₅).chart '' (closedUnitAnnulus (1 - δ₀) ×ˢ closedBall (0 : ℂ) δ₀))
          (((dec.r₅ s.1 s.2.1 s.2.2.1 s.2.2.2).outletCircle i₅').chart '' ({z : ℂ | 1 - δ₀ ≤ ‖z‖ ∧ ‖z‖ < 1} ×ˢ closedBall (0 : ℂ) δ₀))) :=
    fun s => p1bStep3_stage5_outletCollar_props (dec.r₅ s.1 s.2.1 s.2.2.1 s.2.2.2)
  choose δ_r5 hδr5_pos hδr5_lt hδr5_avoid hδr5_sib using hδr5_ex
  -- For each sibling `j'` of `j` (same Stage-5 parent `s`, different `i₅'`), split `r₆(j').interiorSupport`
  -- into an open collar near `g'.support` (inside `g'.chart '' ({1 - δ_r5 s ≤ ‖z‖ < 1} ×ˢ closedBall 0 (δ_r5 s))`)
  -- plus a compact remainder disjoint from `R5.support`!
  have hsib_split : ∀ (j' : dec.Stage5Idx),
      ∃ K_rem : Set complexTwoSpace, IsCompact K_rem ∧
        Disjoint K_rem (dec.r₅ j'.1 j'.2.1 j'.2.2.1 j'.2.2.2.1).support ∧
        (dec.stage6 j').interiorSupport ⊆ K_rem ∪
          (dec.stage5OutletCircle j').chart ''
            ({z : ℂ | 1 - δ_r5 (parOf j') ≤ ‖z‖ ∧ ‖z‖ < 1} ×ˢ closedBall (0 : ℂ) (δ_r5 (parOf j'))) := by
    intro j'
    let r₆' := dec.stage6 j'
    let g' := dec.stage5OutletCircle j'
    have hbm : BoundaryModel g' r₆'.support closedUnitDisk :=
      r₆'.boundaryModel.congrNear (hg_germ j').symm
    have hloc : ∀ x ∈ attachingCircle, ∃ W_x : Set complexTwoSpace, IsOpen W_x ∧ g'.chart x ∈ W_x ∧
        W_x ∩ r₆'.interiorSupport ⊆ g'.chart ''
          ({z : ℂ | 1 - δ_r5 (parOf j') ≤ ‖z‖ ∧ ‖z‖ < 1} ×ˢ closedBall (0 : ℂ) (δ_r5 (parOf j'))) := by
      intro x hx
      obtain ⟨U_bm, hUbm_iff, hUbm_open, hx_Ubm⟩ := _root_.mem_nhds_iff.mp (hbm x hx)
      let U_rad : Set complexTwoSpace :=
        {p : complexTwoSpace | 1 - δ_r5 (parOf j') < ‖p.1‖ ∧ ‖p.2‖ < δ_r5 (parOf j')}
      have hUrad_open : IsOpen U_rad :=
        (isOpen_lt continuous_const (continuous_norm.comp continuous_fst)).inter
          (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const)
      have hx_Urad : x ∈ U_rad := by
        obtain ⟨hx1, hx2⟩ := attachingCircle_iff.mp hx
        exact ⟨by rw [hx1]; linarith [hδr5_pos (parOf j')], by rw [hx2, norm_zero]; exact hδr5_pos _⟩
      obtain ⟨h_inv, hgerms⟩ := (g'.diffeoOn.localDiffeoAt x hx).inverseGerms
      have hnhd_W : {w : complexTwoSpace | h_inv w ∈ U_bm ∩ U_rad ∧ g'.chart (h_inv w) = w} ∈ 𝓝 (g'.chart x) := by
        have hcont_inv : ContinuousAt h_inv (g'.chart x) := hgerms.inverseSmoothAt.continuousAt
        have hval : h_inv (g'.chart x) = x := hgerms.toLeftInverseGerm.leftInverse_apply
        exact Filter.inter_mem
          (hcont_inv.preimage_mem_nhds ((hUbm_open.inter hUrad_open).mem_nhds (hval.symm ▸ ⟨hx_Ubm, hx_Urad⟩)))
          hgerms.rightInverseNear
      obtain ⟨W_x, hWx_prop, hWx_open, hgx_Wx⟩ := _root_.mem_nhds_iff.mp hnhd_W
      refine ⟨W_x, hWx_open, hgx_Wx, ?_⟩
      rintro w ⟨hw_W, hw_int⟩
      obtain ⟨⟨hy_bm, hy_rad⟩, hgy⟩ := hWx_prop hw_W
      have hy_disk : h_inv w ∈ zeroSlice closedUnitDisk :=
        (hUbm_iff hy_bm).mp (hgy.symm ▸ r₆'.nostrict hw_int)
      have hlt1 : ‖(h_inv w).1‖ < 1 := by
        refine lt_of_le_of_ne (mem_closedUnitDisk_iff.mp hy_disk.1) fun h1 => ?_
        have hatt : h_inv w ∈ attachingCircle := attachingCircle_iff.mpr ⟨h1, hy_disk.2⟩
        have hbdy : w ∈ r₆'.surface.attachingBoundary.support := by
          rw [(hg_germ j').framedCircle_image_eq]; exact ⟨h_inv w, hatt, hgy⟩
        exact (r₆'.interiorSupport_eq ▸ hw_int).2 hbdy
      exact ⟨h_inv w, ⟨⟨hy_rad.1.le, hlt1⟩, mem_closedBall_zero_iff.mpr hy_rad.2.le⟩, hgy⟩
    choose W_x hWx_open hgx_Wx hWx_sub using hloc
    let W_sib : Set complexTwoSpace := ⋃ x : attachingCircle, W_x x.1 x.2
    have hWsib_open : IsOpen W_sib := isOpen_iUnion fun x => hWx_open x.1 x.2
    have hg_sub_Wsib : g'.support ⊆ W_sib := by
      rintro _ ⟨x, hx, rfl⟩; exact mem_iUnion.mpr ⟨⟨x, hx⟩, hgx_Wx x hx⟩
    refine ⟨r₆'.support \ W_sib, r₆'.compact_support.diff hWsib_open, ?_, ?_⟩
    · have hsub_int : r₆'.support \ W_sib ⊆ r₆'.interiorSupport := fun y ⟨hy_s, hy_nW⟩ => by
        rw [r₆'.interiorSupport_eq]
        exact ⟨hy_s, fun hy_b => hy_nW (hg_sub_Wsib ((hg_germ j').framedCircle_image_eq ▸ hy_b))⟩
      exact (hst6_disj_body5 j').mono hsub_int
        (fun _ hx => Or.inr (mem_iUnion.mpr ⟨j'.1, mem_iUnion.mpr ⟨j'.2.1,
          mem_iUnion.mpr ⟨j'.2.2.1, mem_iUnion.mpr ⟨j'.2.2.2.1, hx⟩⟩⟩⟩))
    · intro y hy
      by_cases hyW : y ∈ W_sib
      · rcases mem_iUnion.mp hyW with ⟨x, hxW⟩
        exact Or.inr (hWx_sub x.1 x.2 ⟨hxW, hy⟩)
      · exact Or.inl ⟨r₆'.nostrict hy, hyW⟩
  choose K_rem hKrem_cpt hKrem_disj hKrem_sub using hsib_split
  -- For each `j : NegIdx`, choose `δ_j ∈ (0, δ_r5 (parOf j.1))` so `g.chart '' (closedUnitAnnulus (1 - δ_j) ×ˢ closedBall 0 δ_j)`
  -- is contained in `N_par (parOf j.1)` and avoids `K_other j` AND all sibling `K_rem j'`!
  have hδ_neg_ex : ∀ j : NegIdx, ∃ δ_j : ℝ, 0 < δ_j ∧ δ_j ≤ δ_r5 (parOf j.1) ∧
      let C_cl := (dec.stage5OutletCircle j.1).chart '' (closedUnitAnnulus (1 - δ_j) ×ˢ closedBall (0 : ℂ) δ_j)
      IsCompact C_cl ∧
      C_cl ⊆ N_par (parOf j.1) ∧
      Disjoint C_cl (Classical.choose (hr₅_disj_other j)) ∧
      (∀ j' : dec.Stage5Idx, parOf j' = parOf j.1 → j' ≠ j.1 → Disjoint C_cl (K_rem j')) := by
    intro j
    let g := dec.stage5OutletCircle j.1
    let K_other := Classical.choose (hr₅_disj_other j)
    have hKo := Classical.choose_spec (hr₅_disj_other j)
    let K_bad : Set complexTwoSpace :=
      K_other ∪ ⋃ j' : {j' : dec.Stage5Idx // parOf j' = parOf j.1 ∧ j' ≠ j.1}, K_rem j'.1
    have hKbad_cpt : IsCompact K_bad := hKo.1.union (isCompact_iUnion fun j' => hKrem_cpt j'.1)
    have hg_disj_bad : Disjoint g.support K_bad := by
      refine Disjoint.union_right (hKo.2.2.1.mono_left (hg_in_r₅int j.1))
        (disjoint_iUnion_right.mpr fun ⟨j', hpar, _⟩ => ?_)
      have hsub_r5 : g.support ⊆ (dec.r₅ j'.1 j'.2.1 j'.2.2.1 j'.2.2.2.1).support := by
        have hg_eq : g = dec.stage5OutletCircle j.1 := rfl
        rw [hg_eq]
        rcases j with ⟨⟨a₁, a₂, a₃, a₄, a₅⟩, hj⟩; rcases j' with ⟨b₁, b₂, b₃, b₄, b₅⟩
        dsimp only [parOf] at hpar; cases hpar
        exact (hg_in_r₅int _).trans (dec.r₅ _ _ _ _).nostrict
      exact (hKrem_disj j').symm.mono_left hsub_r5
    obtain ⟨O_g0, hOg0_open, hatt_Og0, _⟩ := g.diffeoOn.embeddingOn.extends_to_open isCompact_attachingCircle
    let O_g : Set complexTwoSpace := {x ∈ O_g0 | LocalDiffeoAt g.chart x}
    have hOg_open : IsOpen O_g := by
      rw [isOpen_iff_mem_nhds]; intro x hx
      filter_upwards [hOg0_open.mem_nhds hx.1, hx.2.near] with y hy hld; exact ⟨hy, hld⟩
    have hg_cont : ContinuousOn g.chart O_g := fun x hx => hx.2.smoothAt.continuousAt.continuousWithinAt
    let U_tgt : Set complexTwoSpace := N_par (parOf j.1) \ K_bad
    have hUtgt_open : IsOpen U_tgt := (hNpar_open (parOf j.1)).sdiff hKbad_cpt.isClosed
    have hatt_pre : attachingCircle ⊆ O_g ∩ g.chart ⁻¹' U_tgt := fun x hx =>
      ⟨⟨hatt_Og0 hx, g.diffeoOn.localDiffeoAt x hx⟩,
       ⟨hCpar_Npar (parOf j.1) (mem_iUnion.mpr ⟨j.1.2.2.2.2, ⟨x, hx, rfl⟩⟩),
        Set.disjoint_left.mp hg_disj_bad ⟨x, hx, rfl⟩⟩⟩
    obtain ⟨ε_j, hεj_pos, hεj_thick⟩ := isCompact_attachingCircle.exists_thickening_subset_open
      (hg_cont.isOpen_inter_preimage hOg_open hUtgt_open) hatt_pre
    let δ_j : ℝ := min (δ_r5 (parOf j.1)) (ε_j / 4)
    have hδj_pos : 0 < δ_j := lt_min (hδr5_pos _) (by positivity)
    have hbox_sub : closedUnitAnnulus (1 - δ_j) ×ˢ closedBall (0 : ℂ) δ_j ⊆ O_g ∩ g.chart ⁻¹' U_tgt := by
      rintro ⟨z, w⟩ ⟨⟨hlo, hhi⟩, hw⟩
      have hdist1 : dist z (radialDirection z).val = |‖z‖ - 1| := by
        rw [dist_eq_norm]
        have hsub : z - (radialDirection z).val = (‖z‖ - 1) • (radialDirection z).val := by
          rw [sub_smul, one_smul, scale_radialDirection]
        rw [hsub, norm_smul, Real.norm_eq_abs, unitSphere.unit _, mul_one]
      refine hεj_thick (Metric.mem_thickening_iff.mpr ⟨((radialDirection z).val, 0),
        attachingCircle_iff.mpr ⟨unitSphere.unit _, rfl⟩, ?_⟩)
      rw [Prod.dist_eq, hdist1, dist_zero_right, abs_of_nonpos (by linarith)]
      have hle : δ_j ≤ ε_j / 4 := min_le_right _ _
      exact max_lt (by linarith) (lt_of_le_of_lt (mem_closedBall_zero_iff.mp hw) (by linarith))
    have hbox_cpt : IsCompact (closedUnitAnnulus (1 - δ_j) ×ˢ closedBall (0 : ℂ) δ_j) :=
      (IsCompact.of_isClosed_subset (isCompact_closedBall (0 : ℂ) 1)
        ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
        (fun z hz => mem_closedBall_zero_iff.mpr hz.2)).prod (isCompact_closedBall _ _)
    refine ⟨δ_j, hδj_pos, min_le_left _ _,
      hbox_cpt.image_of_continuousOn (hg_cont.mono (hbox_sub.trans inter_subset_left)),
      fun _ ⟨p, hp, hEq⟩ => hEq ▸ (hbox_sub hp).2.1,
      Set.disjoint_left.mpr fun _ ⟨p, hp, hEq⟩ hmem => (hbox_sub hp).2.2 (hEq ▸ Or.inl hmem),
      fun j' hpar hne => Set.disjoint_left.mpr fun _ ⟨p, hp, hEq⟩ hmem =>
        (hbox_sub hp).2.2 (hEq ▸ Or.inr (mem_iUnion.mpr ⟨⟨j', hpar, hne⟩, hmem⟩))⟩
  choose δ_j hδj_pos hδj_le hCcl_cpt hCcl_Npar hCcl_Ko hCcl_Krem using hδ_neg_ex
  -- Build the `NegIdx ⊕ PosTerm` separation target `A_all` for `exists_separated_open_nbhds_of_closure_disjoint_A8`:
  let U_col (j : NegIdx) : Set complexTwoSpace :=
    (dec.stage5OutletCircle j.1).chart '' ({z : ℂ | 1 - δ_j j ≤ ‖z‖ ∧ ‖z‖ < 1} ×ˢ ball (0 : ℂ) (δ_j j))
  let C_cl (j : NegIdx) : Set complexTwoSpace :=
    (dec.stage5OutletCircle j.1).chart '' (closedUnitAnnulus (1 - δ_j j) ×ˢ closedBall (0 : ℂ) (δ_j j))
  have hUcol_sub_cl (j : NegIdx) : U_col j ⊆ C_cl j :=
    image_mono (Set.prod_mono (fun _ ⟨h1, h2⟩ => ⟨h1, h2.le⟩) ball_subset_closedBall)
  have hcl_Ucol (j : NegIdx) : closure (U_col j) ⊆ C_cl j :=
    closure_minimal (hUcol_sub_cl j) (hCcl_cpt j).isClosed
  let A_all : NegIdx ⊕ PosTerm → Set complexTwoSpace
    | Sum.inl j =>
        (dec.stage6 j.1).interiorSupport ∪
        (⋃ o : (dec.stage6 j.1).Outlet, T6.D_o (dec.terminalToSigma.symm ⟨j.1, o⟩) '' zeroSlice (ball (0 : ℂ) 1)) ∪
        U_col j
    | Sum.inr t => T6.D_o t.1 '' zeroSlice (ball (0 : ℂ) 1)
  have hAB : ∀ x : NegIdx ⊕ PosTerm, Disjoint (A_all x) K_keep := by
    rintro (j | t)
    · refine Disjoint.union_left (Disjoint.union_left ?_ ?_) ?_
      · refine Disjoint.union_right (Disjoint.union_right (hst6_disj_body5 j.1) ?_)
          (disjoint_iUnion_right.mpr fun jP => ?_)
        · have hsub_h1 : (dec.stage6 j.1).interiorSupport ⊆ (dec.h₁ j.1.1).support :=
            (((((dec.stage6 j.1).nostrict.trans ((congrArg Tower.support (dec.eq₆ _ _ _ _ _)).symm ▸ Tower.stage _)).trans
              ((congrArg Tower.support (dec.eq₅ _ _ _ _)).symm ▸ Tower.child_subset (dec.h₅ _ _ _ _) _)).trans
              ((congrArg Tower.support (dec.eq₄ _ _ _)).symm ▸ Tower.child_subset (dec.h₄ _ _ _) _)).trans
              ((congrArg Tower.support (dec.eq₃ _ _)).symm ▸ Tower.child_subset (dec.h₃ _ _) _)).trans
              ((congrArg Tower.support (dec.eq₂ _)).symm ▸ Tower.child_subset (dec.h₂ _) _)
          exact hLmin_disj.symm.mono_left (hsub_h1.trans (subset_iUnion (fun i₁ => (dec.h₁ i₁).support) j.1.1))
        · have hne : j.1 ≠ jP.1 := fun h => by have hj2 := j.2; rw [h, jP.2] at hj2; cases hj2
          rw [(dec.stage6 jP.1).support_eq_union, (hg_germ jP.1).framedCircle_image_eq]
          exact Disjoint.union_right (hst6_pw hne)
            ((hst6_disj_body5 j.1).mono_right ((hg_in_r₅int jP.1).trans
              ((dec.r₅ _ _ _ _).nostrict.trans fun _ hx => Or.inr (mem_iUnion.mpr ⟨jP.1.1,
                mem_iUnion.mpr ⟨jP.1.2.1, mem_iUnion.mpr ⟨jP.1.2.2.1, mem_iUnion.mpr ⟨jP.1.2.2.2.1, hx⟩⟩⟩⟩))))
      · exact disjoint_iUnion_left.mpr fun o =>
          (T6.model_avoid _).mono (T6.model_disk _) hKkeep_sub
      · have hKo := Classical.choose_spec (hr₅_disj_other j)
        refine (Disjoint.union_right ?_ ((hCcl_Ko j).mono_left (hUcol_sub_cl j))).mono_right hKo.2.1
        rw [Set.disjoint_left]
        rintro _ ⟨⟨z, w⟩, ⟨⟨hlo, hlt⟩, hw⟩, rfl⟩ hmem
        exact hδr5_avoid (parOf j.1) j.1.2.2.2.2 z w (by linarith [hδj_le j]) hlt
          ((mem_ball_zero_iff.mp hw).le.trans (hδj_le j)) hmem
    · exact (T6.model_avoid t.1).mono (T6.model_disk t.1) hKkeep_sub
  -- Closure bounds for `A_all`:
  have hcl_inr (t : PosTerm) : closure (A_all (Sum.inr t)) ⊆ T6.D_o t.1 '' zeroSlice closedUnitDisk :=
    closure_minimal (image_mono (Set.prod_mono ball_subset_closedBall Subset.rfl))
      ((isCompact_closedUnitDisk.prod isCompact_singleton).image_of_continuousOn (T6.D_diffeo t.1).cont).isClosed
  have hcl_inl (j : NegIdx) : closure (A_all (Sum.inl j)) ⊆
      (dec.stage6 j.1).support ∪
      (⋃ o : (dec.stage6 j.1).Outlet, T6.D_o (dec.terminalToSigma.symm ⟨j.1, o⟩) '' zeroSlice closedUnitDisk) ∪
      C_cl j := by
    have hclosed : IsClosed ((dec.stage6 j.1).support ∪
        (⋃ o : (dec.stage6 j.1).Outlet, T6.D_o (dec.terminalToSigma.symm ⟨j.1, o⟩) '' zeroSlice closedUnitDisk) ∪
        C_cl j) :=
      ((dec.stage6 j.1).compact_support.isClosed.union
        (isCompact_iUnion fun o => (isCompact_closedUnitDisk.prod isCompact_singleton).image_of_continuousOn
          (T6.D_diffeo _).cont).isClosed).union (hCcl_cpt j).isClosed
    refine closure_minimal ?_ hclosed
    exact union_subset_union (union_subset_union (dec.stage6 j.1).nostrict
      (iUnion_mono fun o => image_mono (Set.prod_mono ball_subset_closedBall Subset.rfl))) (hUcol_sub_cl j)
  -- Helper: `C_cl j₁` is disjoint from `(dec.stage6 j₂.1).interiorSupport` and `U_col j₂` for `j₁ ≠ j₂`!
  have hCcl_disj_st6 : ∀ j₁ j₂ : NegIdx, j₁ ≠ j₂ → Disjoint (C_cl j₁) (dec.stage6 j₂.1).interiorSupport := by
    intro j₁ j₂ hne
    have hne_val : j₁.1 ≠ j₂.1 := fun h => hne (Subtype.ext h)
    by_cases hpar : parOf j₂.1 = parOf j₁.1
    · refine (Disjoint.union_right (hCcl_Krem j₁ j₂.1 hpar hne_val.symm) ?_).mono_right (hKrem_sub j₂.1)
      have hle1 := hδj_le j₁
      rcases j₁ with ⟨⟨a₁, a₂, a₃, a₄, a₅⟩, hj₁⟩; rcases j₂ with ⟨⟨b₁, b₂, b₃, b₄, b₅⟩, hj₂⟩
      dsimp only [parOf] at hpar; cases hpar
      have hi5_ne : a₅ ≠ b₅ := fun h => hne_val (by subst h; rfl)
      exact (hδr5_sib ⟨a₁, a₂, a₃, a₄⟩ a₅ b₅ hi5_ne).mono
        (image_mono (Set.prod_mono (fun z ⟨h1, h2⟩ => by exact ⟨by linarith, h2⟩)
          (closedBall_subset_closedBall hle1))) Subset.rfl
    · exact (hCcl_Ko j₁).mono_right ((dec.stage6 j₂.1).nostrict.trans ((Classical.choose_spec (hr₅_disj_other j₁)).2.2.2.2 j₂.1 hpar))
  have hCcl_disj_Ucol : ∀ j₁ j₂ : NegIdx, j₁ ≠ j₂ → Disjoint (C_cl j₁) (U_col j₂) := by
    intro j₁ j₂ hne
    by_cases hpar : parOf j₁.1 = parOf j₂.1
    · have hne_val : j₁.1 ≠ j₂.1 := fun h => hne (Subtype.ext h)
      have hle1 := hδj_le j₁; have hle2 := hδj_le j₂
      rcases j₁ with ⟨⟨a₁, a₂, a₃, a₄, a₅⟩, hj₁⟩; rcases j₂ with ⟨⟨b₁, b₂, b₃, b₄, b₅⟩, hj₂⟩
      dsimp only [parOf] at hpar; cases hpar
      have hi5_ne : a₅ ≠ b₅ := fun h => hne_val (by subst h; rfl)
      exact (hδr5_sib ⟨a₁, a₂, a₃, a₄⟩ a₅ b₅ hi5_ne).mono
        (image_mono (Set.prod_mono (fun z ⟨h1, h2⟩ => by exact ⟨by linarith, h2⟩) (closedBall_subset_closedBall hle1)))
        (image_mono (Set.prod_mono (fun z ⟨h1, h2⟩ => by exact ⟨by linarith, h2⟩)
          (ball_subset_closedBall.trans (closedBall_subset_closedBall hle2))))
    · exact (hNpar_pw hpar).mono (hCcl_Npar j₁) ((hUcol_sub_cl j₂).trans (hCcl_Npar j₂))
  have hAA : ∀ x y : NegIdx ⊕ PosTerm, x ≠ y → Disjoint (closure (A_all x)) (A_all y) := by
    rintro (j₁ | t₁) (j₂ | t₂) hne
    · have hjne : j₁ ≠ j₂ := fun h => hne (congrArg Sum.inl h)
      have hval_ne : j₁.1 ≠ j₂.1 := fun h => hjne (Subtype.ext h)
      refine (Disjoint.union_left (Disjoint.union_left ?_ ?_) ?_).mono_left (hcl_inl j₁)
      · refine Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_
        · rw [(dec.stage6 j₁.1).support_eq_union, (hg_germ j₁.1).framedCircle_image_eq]
          exact Disjoint.union_left (hst6_pw hval_ne)
            ((hst6_disj_body5 j₂.1).symm.mono_left ((hg_in_r₅int j₁.1).trans
              ((dec.r₅ _ _ _ _).nostrict.trans fun _ hx => Or.inr (mem_iUnion.mpr ⟨j₁.1.1,
                mem_iUnion.mpr ⟨j₁.1.2.1, mem_iUnion.mpr ⟨j₁.1.2.2.1, mem_iUnion.mpr ⟨j₁.1.2.2.2.1, hx⟩⟩⟩⟩))))
        · exact disjoint_iUnion_right.mpr fun o₂ =>
            (T6.model_avoid _).symm.mono ((dec.stage6_subset j₁.1).trans subset_union_left) (T6.model_disk _)
        · rw [(dec.stage6 j₁.1).support_eq_union, (hg_germ j₁.1).framedCircle_image_eq]
          refine Disjoint.union_left ((hCcl_disj_st6 j₂ j₁ hjne.symm).symm.mono_right (hUcol_sub_cl j₂)) ?_
          exact (hAB (Sum.inl j₂)).symm.mono (((hg_in_r₅int j₁.1).trans
            ((dec.r₅ _ _ _ _).nostrict.trans fun _ hx => Or.inr (mem_iUnion.mpr ⟨j₁.1.1,
              mem_iUnion.mpr ⟨j₁.1.2.1, mem_iUnion.mpr ⟨j₁.1.2.2.1, mem_iUnion.mpr ⟨j₁.1.2.2.2.1, hx⟩⟩⟩⟩))).trans
            (subset_union_left.trans subset_union_left)) subset_union_right
      · refine disjoint_iUnion_left.mpr fun o₁ => ?_
        have hsplit : T6.D_o (dec.terminalToSigma.symm ⟨j₁.1, o₁⟩) '' zeroSlice closedUnitDisk ⊆
            T6.U_mod (dec.terminalToSigma.symm ⟨j₁.1, o₁⟩) ∪ (dec.stage6 j₁.1).support := by
          rintro _ ⟨⟨z, w⟩, ⟨hz, hw⟩, rfl⟩
          have hw0 : w = 0 := hw; subst hw0
          rcases lt_or_eq_of_le (mem_closedUnitDisk_iff.mp hz) with hlt | heq
          · exact Or.inl (T6.model_disk _ ⟨(z, 0), ⟨mem_ball_zero_iff.mpr hlt, rfl⟩, rfl⟩)
          · refine Or.inr ?_
            have hb : T6.D_o (dec.terminalToSigma.symm ⟨j₁.1, o₁⟩) (z, 0) ∈
                (T6.tower.terminalBoundary (dec.terminalToSigma.symm ⟨j₁.1, o₁⟩)).support :=
              ⟨(z, 0), attachingCircle_iff.mpr ⟨heq, rfl⟩,
                (mem_of_mem_nhds (mem_nhdsSet_iff_forall.mp (T6.D_germ _) (z, 0) (attachingCircle_iff.mpr ⟨heq, rfl⟩))).symm⟩
            rw [dec.terminalBoundary_symm j₁.1 o₁, (ha₆ j₁.1).entry o₁ |>.framedCircle_image_eq] at hb
            exact (dec.stage6 j₁.1).nostrict ((dec.stage6 j₁.1).tips o₁ hb)
        refine Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_
        · refine (Disjoint.union_left ((T6.model_avoid _).mono_right
              (((dec.stage6 j₂.1).nostrict.trans (dec.stage6_subset j₂.1)).trans subset_union_left)) ?_).mono_left hsplit
          rw [(dec.stage6 j₁.1).support_eq_union, (hg_germ j₁.1).framedCircle_image_eq]
          exact Disjoint.union_left (hst6_pw hval_ne) ((hst6_disj_body5 j₂.1).symm.mono_left
            ((hg_in_r₅int j₁.1).trans ((dec.r₅ _ _ _ _).nostrict.trans fun _ hx => Or.inr (mem_iUnion.mpr ⟨j₁.1.1,
              mem_iUnion.mpr ⟨j₁.1.2.1, mem_iUnion.mpr ⟨j₁.1.2.2.1, mem_iUnion.mpr ⟨j₁.1.2.2.2.1, hx⟩⟩⟩⟩))))
        · refine disjoint_iUnion_right.mpr fun o₂ => (Disjoint.union_left ?_ ?_).mono_left hsplit
          · exact (T6.model_pair (fun h => hval_ne (congrArg Sigma.fst (dec.terminalToSigma.symm.injective h)))).mono_right (T6.model_disk _)
          · exact (T6.model_avoid _).symm.mono ((dec.stage6_subset j₁.1).trans subset_union_left) (T6.model_disk _)
        · exact ((hCcl_Ko j₂).symm.mono ((Classical.choose_spec (hr₅_disj_other j₂)).2.2.2.1 _) (hUcol_sub_cl j₂))
      · refine Disjoint.union_right (Disjoint.union_right (hCcl_disj_st6 j₁ j₂ hjne) ?_) (hCcl_disj_Ucol j₁ j₂ hjne)
        exact disjoint_iUnion_right.mpr fun o₂ => (hCcl_Ko j₁).mono_right
          ((image_mono (Set.prod_mono ball_subset_closedBall Subset.rfl)).trans
            ((Classical.choose_spec (hr₅_disj_other j₁)).2.2.2.1 _))
    · refine (Disjoint.union_left (Disjoint.union_left ?_ ?_) ?_).mono_left (hcl_inl j₁)
      · exact (T6.model_avoid t₂.1).symm.mono ((dec.stage6_subset j₁.1).trans subset_union_left) (T6.model_disk t₂.1)
      · refine disjoint_iUnion_left.mpr fun o₁ => ?_
        have hsplit : T6.D_o (dec.terminalToSigma.symm ⟨j₁.1, o₁⟩) '' zeroSlice closedUnitDisk ⊆
            T6.U_mod (dec.terminalToSigma.symm ⟨j₁.1, o₁⟩) ∪ T6.tower.support := by
          rintro _ ⟨⟨z, w⟩, ⟨hz, hw⟩, rfl⟩
          have hw0 : w = 0 := hw; subst hw0
          rcases lt_or_eq_of_le (mem_closedUnitDisk_iff.mp hz) with hlt | heq
          · exact Or.inl (T6.model_disk _ ⟨(z, 0), ⟨mem_ball_zero_iff.mpr hlt, rfl⟩, rfl⟩)
          · exact Or.inr (T6.tower.outlet_subset _ ⟨(z, 0), attachingCircle_iff.mpr ⟨heq, rfl⟩,
              (mem_of_mem_nhds (mem_nhdsSet_iff_forall.mp (T6.D_germ _) (z, 0) (attachingCircle_iff.mpr ⟨heq, rfl⟩))).symm⟩)
        have ht_ne : dec.terminalToSigma.symm ⟨j₁.1, o₁⟩ ≠ t₂.1 := fun h => by
          have hp := t₂.2; rw [← h] at hp
          dsimp only [SixLevelTowerDecomp.isPlusTerminal] at hp
          rw [Equiv.apply_symm_apply] at hp; rw [j₁.2] at hp; cases hp
        exact (Disjoint.union_left (T6.model_pair ht_ne)
          ((T6.model_avoid t₂.1).symm.mono_left subset_union_left)).mono hsplit (T6.model_disk t₂.1)
      · exact (hCcl_Ko j₁).mono_right
          ((image_mono (Set.prod_mono ball_subset_closedBall Subset.rfl)).trans
            ((Classical.choose_spec (hr₅_disj_other j₁)).2.2.2.1 t₂.1))
    · have hsplit : T6.D_o t₁.1 '' zeroSlice closedUnitDisk ⊆ T6.U_mod t₁.1 ∪ K_keep := by
        rintro _ ⟨⟨z, w⟩, ⟨hz, hw⟩, rfl⟩
        have hw0 : w = 0 := hw; subst hw0
        rcases lt_or_eq_of_le (mem_closedUnitDisk_iff.mp hz) with hlt | heq
        · exact Or.inl (T6.model_disk t₁.1 ⟨(z, 0), ⟨mem_ball_zero_iff.mpr hlt, rfl⟩, rfl⟩)
        · refine Or.inr (Or.inr ?_)
          rcases ht_eq : dec.terminalToSigma t₁.1 with ⟨jP, oP⟩
          have hjP : dec.isPlus5 jP = true := by
            have := t₁.2; dsimp only [SixLevelTowerDecomp.isPlusTerminal] at this; rwa [ht_eq] at this
          refine mem_iUnion.mpr ⟨⟨jP, hjP⟩, ?_⟩
          have hb : T6.D_o t₁.1 (z, 0) ∈ (T6.tower.terminalBoundary t₁.1).support :=
            ⟨(z, 0), attachingCircle_iff.mpr ⟨heq, rfl⟩,
              (mem_of_mem_nhds (mem_nhdsSet_iff_forall.mp (T6.D_germ t₁.1) (z, 0) (attachingCircle_iff.mpr ⟨heq, rfl⟩))).symm⟩
          have ht1 : t₁.1 = dec.terminalToSigma.symm ⟨jP, oP⟩ := by rw [← ht_eq, Equiv.symm_apply_apply]
          rw [ht1, dec.terminalBoundary_symm jP oP, (ha₆ jP).entry oP |>.framedCircle_image_eq] at hb
          exact (dec.stage6 jP).nostrict ((dec.stage6 jP).tips oP (ht1 ▸ hb))
      refine Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_
      · exact ((Disjoint.union_left ((T6.model_avoid t₁.1).mono_right
          (((dec.stage6 j₂.1).nostrict.trans (dec.stage6_subset j₂.1)).trans subset_union_left))
          ((hAB (Sum.inl j₂)).symm.mono_right (subset_union_left.trans subset_union_left))).mono_left
          ((hcl_inr t₁).trans hsplit))
      · refine disjoint_iUnion_right.mpr fun o₂ => ?_
        have ht_ne : t₁.1 ≠ dec.terminalToSigma.symm ⟨j₂.1, o₂⟩ := fun h => by
          have hp := t₁.2; rw [h] at hp; dsimp only [SixLevelTowerDecomp.isPlusTerminal] at hp
          rw [Equiv.apply_symm_apply] at hp; rw [j₂.2] at hp; cases hp
        exact (Disjoint.union_left (T6.model_pair ht_ne)
          ((T6.model_avoid _).symm.mono_left hKkeep_sub)).mono ((hcl_inr t₁).trans hsplit) (T6.model_disk _)
      · exact ((hCcl_Ko j₂).symm.mono ((hcl_inr t₁).trans ((Classical.choose_spec (hr₅_disj_other j₂)).2.2.2.1 t₁.1))
          (hUcol_sub_cl j₂))
    · have htne : t₁.1 ≠ t₂.1 := fun h => hne (congrArg Sum.inr (Subtype.ext h))
      have hsplit : T6.D_o t₁.1 '' zeroSlice closedUnitDisk ⊆ T6.U_mod t₁.1 ∪ T6.tower.support := by
        rintro _ ⟨⟨z, w⟩, ⟨hz, hw⟩, rfl⟩
        have hw0 : w = 0 := hw; subst hw0
        rcases lt_or_eq_of_le (mem_closedUnitDisk_iff.mp hz) with hlt | heq
        · exact Or.inl (T6.model_disk t₁.1 ⟨(z, 0), ⟨mem_ball_zero_iff.mpr hlt, rfl⟩, rfl⟩)
        · exact Or.inr (T6.tower.outlet_subset t₁.1 ⟨(z, 0), attachingCircle_iff.mpr ⟨heq, rfl⟩,
            (mem_of_mem_nhds (mem_nhdsSet_iff_forall.mp (T6.D_germ t₁.1) (z, 0) (attachingCircle_iff.mpr ⟨heq, rfl⟩))).symm⟩)
      exact (Disjoint.union_left (T6.model_pair htne)
        ((T6.model_avoid t₂.1).symm.mono_left subset_union_left)).mono ((hcl_inr t₁).trans hsplit) (T6.model_disk t₂.1)
  obtain ⟨U_all, hUall_open, hA_sub_U, hUall_disj, hUall_pw⟩ :=
    exists_separated_open_nbhds_of_closure_disjoint_A8 hKkeep_cpt.isClosed A_all hAB hAA
  let U_priv (j : NegIdx) : Set complexTwoSpace := U_all (Sum.inl j)
  let U_mod' (t : PosTerm) : Set complexTwoSpace := U_all (Sum.inr t) ∩ T6.U_mod t.1
  -- Build embedded model disk `D_parent j` inside `U_priv j` for every `j : NegIdx`!
  have hDpar_ex : ∀ j : NegIdx, ∃ D_parent : ambientSelfMap,
      DiffeoOn D_parent (zeroSlice closedUnitDisk) ∧
      SameBoundaryGerm D_parent (dec.stage5OutletCircle j.1).chart ∧
      D_parent '' zeroSlice (ball (0 : ℂ) 1) ⊆ U_priv j := fun j => by
    refine p1bStep3_single_stage6_embedded_modelDisk (dec.stage6 j.1) (dec.stage5OutletCircle j.1) (hg_germ j.1)
      (fun o => T6.D_o (dec.terminalToSigma.symm ⟨j.1, o⟩))
      (fun o => T6.U_mod (dec.terminalToSigma.symm ⟨j.1, o⟩))
      (fun o => T6.D_diffeo _)
      (fun o => by
        have h1 := T6.D_germ (dec.terminalToSigma.symm ⟨j.1, o⟩)
        rw [dec.terminalBoundary_symm j.1 o] at h1
        exact h1.trans ((ha₆ j.1).entry o))
      (fun o => T6.model_open _)
      (fun o => T6.model_disk _)
      (fun o => (T6.model_avoid _).mono_right ((dec.stage6_subset j.1).trans subset_union_left))
      (fun o₁ o₂ hne => T6.model_pair (fun h => hne (by
        have hinv := dec.terminalToSigma.symm.injective h
        exact eq_of_heq (Sigma.mk.inj hinv).2)))
      (hUall_open (Sum.inl j))
      ((subset_union_left.trans subset_union_left).trans (hA_sub_U (Sum.inl j)))
      (fun o => ((subset_iUnion _ o).trans (subset_union_right.trans subset_union_left)).trans (hA_sub_U (Sum.inl j)))
      (hδj_pos j)
      (subset_union_right.trans (hA_sub_U (Sum.inl j)))
  choose D_parent hDpar_dif hDpar_germ hDpar_in using hDpar_ex
  exact ⟨U_priv, U_mod', D_parent,
    fun j => hUall_open (Sum.inl j),
    fun j => hUall_disj (Sum.inl j),
    fun j₁ j₂ hne => hUall_pw (fun h => hne (Sum.inl.inj h)),
    fun t => (hUall_open (Sum.inr t)).inter (T6.model_open t.1),
    fun t => inter_subset_right,
    fun t => subset_inter (hA_sub_U (Sum.inr t)) (T6.model_disk t.1),
    fun j t => (hUall_pw Sum.inl_ne_inr).mono_right inter_subset_left,
    hDpar_dif, hDpar_germ, hDpar_in⟩

end GlobalStage6ModelDisks

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.p1bStep3_stage5_outletCollar_props
#print axioms Poincare4DModern.Core.p1bStep3_stage6_embedded_modelDisk
