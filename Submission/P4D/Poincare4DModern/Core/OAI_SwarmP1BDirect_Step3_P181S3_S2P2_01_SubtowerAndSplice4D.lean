import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1BCClose_05A1_P2CapHelpers4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_Sub1BCClose_05_Step2Assembly4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step2_PushDownTower4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step2_InnerGlue4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct V2 Step 3 — Prop. 18.1 Step 2 Phase B (`P2`) Helpers
(`OAI_SwarmP1BDirect_Step3_P181S3_S2P2_01_SubtowerAndSplice4D`)

Modular, fast-compiling helpers for closing `P1BStep3Step2_P2_SpliceClearFinalizeOnTwisted`:
1. Six-level tower interior/support/compactness lemmas (`s2p2_stage6_int_eq_h5_int`,
   `s2p2_K_rest_T_isCompact`, `s2p2_child_interior_sub`, `s2p2_activeAboveRoot_sub_interior`,
   `s2p2_goodSurfaceHits_of_disjoint`, `s2p2_goodTowerHits_of_disjoint`).
2. `s2p2_restrict_and_transfer`: selects `r_in' ∈ [r_in, 1)` off `S.closedCarrier`, calls
   compiled `sub1BC05A_restrict_smoothCap_inner_avoid` to build `(b_in, C_in)`, and transfers
   `P1BStep2GenericCap`, `discSelfInterSignSum = 0`, and `P1BStep2GoodSurfaceHits` on `st.surface`.
3. `s2p2_subtower_clearances`: builds the admissible single-branch `(-)`-side Stage-2 subtower
   `T_sub`, proving `T6₁.Φ '' T_sub.support ⊆ Ω_star`, `Disjoint (closure Z_ext) activeAboveRoot`,
   and `P1BStep2GoodTowerHits P.orient C_in T_sub T6₁.Φ`.

Zero `sorry`, zero `admit`, zero custom axioms.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Function Filter Topology Metric
open Poincare4DModern.DiffTop
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology ContDiff Manifold BigOperators Real

/-! ## Section 1 — Six-Level Tower Support, Interior & Good-Hits Helpers -/

section S2P2TowerHelpers

lemma s2p2_surf_int_sub_image (S : FramedSurface) : S.interiorImage ⊆ S.image := by
  intro _ h; rw [S.interiorImage_eq_image] at h; rcases h with ⟨u, hu, rfl⟩; exact mem_image_of_mem _ hu.1

lemma s2p2_child_interior_sub {m : StageType} {r : TowerStage m} {h : r.Outlet → Tower}
    (ha : (Tower.attach r h).Admissible) (o : r.Outlet) :
    (h o).interiorSupport ⊆ (Tower.attach r h).interiorSupport := fun _ hx =>
  ⟨Tower.child_subset h o ((h o).nostrict hx), fun hb =>
    disjoint_left.mp (ha.interior_disjoint o) hx (r.body (r.surface.attachingBoundary_subset_image hb))⟩

lemma s2p2_r1_sub {T : Tower} (dec : SixLevelTowerDecomp T) : dec.r₁.support ⊆ T.support := by
  rw [congrArg Tower.support dec.eq₁]; exact Tower.stage _

lemma s2p2_h1_sub {T : Tower} (dec : SixLevelTowerDecomp T) (b₁ : dec.r₁.Outlet) :
    (dec.h₁ b₁).support ⊆ T.support := by
  rw [congrArg Tower.support dec.eq₁]; exact Tower.child_subset _ b₁

lemma s2p2_r2_sub_h1 {T : Tower} (dec : SixLevelTowerDecomp T) (a₁ : dec.r₁.Outlet) :
    (dec.r₂ a₁).support ⊆ (dec.h₁ a₁).support := by
  rw [congrArg Tower.support (dec.eq₂ a₁)]; exact Tower.stage _

lemma s2p2_h2_sub_h1 {T : Tower} (dec : SixLevelTowerDecomp T) (a₁ : dec.r₁.Outlet)
    (b₂ : (dec.r₂ a₁).Outlet) : (dec.h₂ a₁ b₂).support ⊆ (dec.h₁ a₁).support := by
  rw [congrArg Tower.support (dec.eq₂ a₁)]; exact Tower.child_subset _ b₂

lemma s2p2_r3_sub_h2 {T : Tower} (dec : SixLevelTowerDecomp T) (a₁ : dec.r₁.Outlet)
    (a₂ : (dec.r₂ a₁).Outlet) : (dec.r₃ a₁ a₂).support ⊆ (dec.h₂ a₁ a₂).support := by
  rw [congrArg Tower.support (dec.eq₃ a₁ a₂)]; exact Tower.stage _

lemma s2p2_h3_sub_h2 {T : Tower} (dec : SixLevelTowerDecomp T) (a₁ : dec.r₁.Outlet)
    (a₂ : (dec.r₂ a₁).Outlet) (b₃ : (dec.r₃ a₁ a₂).Outlet) :
    (dec.h₃ a₁ a₂ b₃).support ⊆ (dec.h₂ a₁ a₂).support := by
  rw [congrArg Tower.support (dec.eq₃ a₁ a₂)]; exact Tower.child_subset _ b₃

lemma s2p2_r4_sub_h3 {T : Tower} (dec : SixLevelTowerDecomp T) (a₁ : dec.r₁.Outlet)
    (a₂ : (dec.r₂ a₁).Outlet) (a₃ : (dec.r₃ a₁ a₂).Outlet) :
    (dec.r₄ a₁ a₂ a₃).support ⊆ (dec.h₃ a₁ a₂ a₃).support := by
  rw [congrArg Tower.support (dec.eq₄ a₁ a₂ a₃)]; exact Tower.stage _

lemma s2p2_h4_sub_h3 {T : Tower} (dec : SixLevelTowerDecomp T) (a₁ : dec.r₁.Outlet)
    (a₂ : (dec.r₂ a₁).Outlet) (a₃ : (dec.r₃ a₁ a₂).Outlet) (b₄ : (dec.r₄ a₁ a₂ a₃).Outlet) :
    (dec.h₄ a₁ a₂ a₃ b₄).support ⊆ (dec.h₃ a₁ a₂ a₃).support := by
  rw [congrArg Tower.support (dec.eq₄ a₁ a₂ a₃)]; exact Tower.child_subset _ b₄

lemma s2p2_r5_sub_h4 {T : Tower} (dec : SixLevelTowerDecomp T) (a₁ : dec.r₁.Outlet)
    (a₂ : (dec.r₂ a₁).Outlet) (a₃ : (dec.r₃ a₁ a₂).Outlet) (a₄ : (dec.r₄ a₁ a₂ a₃).Outlet) :
    (dec.r₅ a₁ a₂ a₃ a₄).support ⊆ (dec.h₄ a₁ a₂ a₃ a₄).support := by
  rw [congrArg Tower.support (dec.eq₅ a₁ a₂ a₃ a₄)]; exact Tower.stage _

lemma s2p2_h5_sub_h4 {T : Tower} (dec : SixLevelTowerDecomp T) (a₁ : dec.r₁.Outlet)
    (a₂ : (dec.r₂ a₁).Outlet) (a₃ : (dec.r₃ a₁ a₂).Outlet) (a₄ : (dec.r₄ a₁ a₂ a₃).Outlet)
    (b₅ : (dec.r₅ a₁ a₂ a₃ a₄).Outlet) :
    (dec.h₅ a₁ a₂ a₃ a₄ b₅).support ⊆ (dec.h₄ a₁ a₂ a₃ a₄).support := by
  rw [congrArg Tower.support (dec.eq₅ a₁ a₂ a₃ a₄)]; exact Tower.child_subset _ b₅

lemma s2p2_r6_sub_h5 {T : Tower} (dec : SixLevelTowerDecomp T) (a₁ : dec.r₁.Outlet)
    (a₂ : (dec.r₂ a₁).Outlet) (a₃ : (dec.r₃ a₁ a₂).Outlet) (a₄ : (dec.r₄ a₁ a₂ a₃).Outlet)
    (a₅ : (dec.r₅ a₁ a₂ a₃ a₄).Outlet) :
    (dec.r₆ a₁ a₂ a₃ a₄ a₅).support ⊆ (dec.h₅ a₁ a₂ a₃ a₄ a₅).support := by
  rw [congrArg Tower.support (dec.eq₆ a₁ a₂ a₃ a₄ a₅)]; exact Tower.stage _

lemma s2p2_stage6_int_eq_h5_int {T : Tower} (dec : SixLevelTowerDecomp T)
    (hAdm : T.Admissible) (a₁ : dec.r₁.Outlet) (a₂ : (dec.r₂ a₁).Outlet)
    (a₃ : (dec.r₃ a₁ a₂).Outlet) (a₄ : (dec.r₄ a₁ a₂ a₃).Outlet)
    (a₅ : (dec.r₅ a₁ a₂ a₃ a₄).Outlet) :
    (dec.r₆ a₁ a₂ a₃ a₄ a₅).interiorSupport = (dec.h₅ a₁ a₂ a₃ a₄ a₅).interiorSupport := by
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ hAdm
  have ha₂ : (Tower.attach (dec.r₂ a₁) (dec.h₂ a₁)).Admissible := dec.eq₂ a₁ ▸ ha₁.sub a₁
  have ha₃ : (Tower.attach (dec.r₃ a₁ a₂) (dec.h₃ a₁ a₂)).Admissible := dec.eq₃ a₁ a₂ ▸ ha₂.sub a₂
  have ha₄ : (Tower.attach (dec.r₄ a₁ a₂ a₃) (dec.h₄ a₁ a₂ a₃)).Admissible := dec.eq₄ a₁ a₂ a₃ ▸ ha₃.sub a₃
  have ha₅ : (Tower.attach (dec.r₅ a₁ a₂ a₃ a₄) (dec.h₅ a₁ a₂ a₃ a₄)).Admissible := dec.eq₅ a₁ a₂ a₃ a₄ ▸ ha₄.sub a₄
  have ha₆ : (Tower.attach (dec.r₆ a₁ a₂ a₃ a₄ a₅) (dec.h₆ a₁ a₂ a₃ a₄ a₅)).Admissible := dec.eq₆ a₁ a₂ a₃ a₄ a₅ ▸ ha₅.sub a₅
  have hst_sup : (dec.h₅ a₁ a₂ a₃ a₄ a₅).support = (dec.r₆ a₁ a₂ a₃ a₄ a₅).support := by
    rw [congrArg Tower.support (dec.eq₆ a₁ a₂ a₃ a₄ a₅), Tower.support]
    refine subset_antisymm (union_subset Subset.rfl (iUnion_subset fun o => ?_)) subset_union_left
    rw [congrArg Tower.support (dec.leaf₆ a₁ a₂ a₃ a₄ a₅ o)]
    change (dec.h₆ a₁ a₂ a₃ a₄ a₅ o).attachingBoundary.support ⊆ _
    rw [(ha₆.entry o).framedCircle_image_eq]
    exact ((dec.r₆ a₁ a₂ a₃ a₄ a₅).tips o).trans (dec.r₆ a₁ a₂ a₃ a₄ a₅).nostrict
  have hatt : (dec.h₅ a₁ a₂ a₃ a₄ a₅).attachingBoundary = (dec.r₆ a₁ a₂ a₃ a₄ a₅).surface.attachingBoundary := by
    rw [congrArg Tower.attachingBoundary (dec.eq₆ a₁ a₂ a₃ a₄ a₅)]; rfl
  rw [(dec.r₆ a₁ a₂ a₃ a₄ a₅).interiorSupport_eq, Tower.interiorSupport, hst_sup, hatt]

lemma s2p2_stage6_int_chain {T : Tower} (dec : SixLevelTowerDecomp T)
    (hAdm : T.Admissible) (a₁ : dec.r₁.Outlet) (a₂ : (dec.r₂ a₁).Outlet)
    (a₃ : (dec.r₃ a₁ a₂).Outlet) (a₄ : (dec.r₄ a₁ a₂ a₃).Outlet)
    (a₅ : (dec.r₅ a₁ a₂ a₃ a₄).Outlet) :
    (dec.r₆ a₁ a₂ a₃ a₄ a₅).interiorSupport ⊆ (dec.h₄ a₁ a₂ a₃ a₄).interiorSupport ∧
    (dec.r₆ a₁ a₂ a₃ a₄ a₅).interiorSupport ⊆ (dec.h₃ a₁ a₂ a₃).interiorSupport ∧
    (dec.r₆ a₁ a₂ a₃ a₄ a₅).interiorSupport ⊆ (dec.h₂ a₁ a₂).interiorSupport ∧
    (dec.r₆ a₁ a₂ a₃ a₄ a₅).interiorSupport ⊆ (dec.h₁ a₁).interiorSupport := by
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ hAdm
  have ha₂ : (Tower.attach (dec.r₂ a₁) (dec.h₂ a₁)).Admissible := dec.eq₂ a₁ ▸ ha₁.sub a₁
  have ha₃ : (Tower.attach (dec.r₃ a₁ a₂) (dec.h₃ a₁ a₂)).Admissible := dec.eq₃ a₁ a₂ ▸ ha₂.sub a₂
  have ha₄ : (Tower.attach (dec.r₄ a₁ a₂ a₃) (dec.h₄ a₁ a₂ a₃)).Admissible := dec.eq₄ a₁ a₂ a₃ ▸ ha₃.sub a₃
  have ha₅ : (Tower.attach (dec.r₅ a₁ a₂ a₃ a₄) (dec.h₅ a₁ a₂ a₃ a₄)).Admissible := dec.eq₅ a₁ a₂ a₃ a₄ ▸ ha₄.sub a₄
  have h54 : (dec.h₅ a₁ a₂ a₃ a₄ a₅).interiorSupport ⊆ (dec.h₄ a₁ a₂ a₃ a₄).interiorSupport := by
    rw [congrArg Tower.interiorSupport (dec.eq₅ a₁ a₂ a₃ a₄)]; exact s2p2_child_interior_sub ha₅ a₅
  have h43 : (dec.h₄ a₁ a₂ a₃ a₄).interiorSupport ⊆ (dec.h₃ a₁ a₂ a₃).interiorSupport := by
    rw [congrArg Tower.interiorSupport (dec.eq₄ a₁ a₂ a₃)]; exact s2p2_child_interior_sub ha₄ a₄
  have h32 : (dec.h₃ a₁ a₂ a₃).interiorSupport ⊆ (dec.h₂ a₁ a₂).interiorSupport := by
    rw [congrArg Tower.interiorSupport (dec.eq₃ a₁ a₂)]; exact s2p2_child_interior_sub ha₃ a₃
  have h21 : (dec.h₂ a₁ a₂).interiorSupport ⊆ (dec.h₁ a₁).interiorSupport := by
    rw [congrArg Tower.interiorSupport (dec.eq₂ a₁)]; exact s2p2_child_interior_sub ha₂ a₂
  have h65 := s2p2_stage6_int_eq_h5_int dec hAdm a₁ a₂ a₃ a₄ a₅
  have hi4 : (dec.r₆ a₁ a₂ a₃ a₄ a₅).interiorSupport ⊆ (dec.h₄ a₁ a₂ a₃ a₄).interiorSupport := h65 ▸ h54
  have hi3 := hi4.trans h43
  have hi2 := hi3.trans h32
  exact ⟨hi4, hi3, hi2, hi2.trans h21⟩

private lemma s2p2_attach_sdiff_compact {m : StageType} {r : TowerStage m} {h : r.Outlet → Tower}
    (ha : (Tower.attach r h).Admissible) (o : r.Outlet) {A : Set complexTwoSpace}
    (hA_sub : A ⊆ (h o).interiorSupport) (hComp : IsCompact ((h o).support \ A)) :
    IsCompact ((Tower.attach r h).support \ A) := by
  classical
  have hEq : (Tower.attach r h).support \ A =
      r.support ∪ (⋃ b : r.Outlet, if b = o then (∅ : Set complexTwoSpace) else (h b).support) ∪ ((h o).support \ A) := by
    ext x; constructor
    · rintro ⟨hT, hnA⟩
      rw [Tower.support] at hT
      rcases hT with hr | hh
      · exact Or.inl (Or.inl hr)
      · rcases mem_iUnion.mp hh with ⟨b, hb⟩
        by_cases hbo : b = o
        · subst hbo; exact Or.inr ⟨hb, hnA⟩
        · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨b, by rwa [ite_eq_right hbo]⟩))
    · rintro ((hr | hs) | ⟨ho, hnA⟩)
      · exact ⟨Tower.stage h hr, fun hxA => disjoint_left.mp (ha.interior_disjoint o) (hA_sub hxA) hr⟩
      · rcases mem_iUnion.mp hs with ⟨b, hb⟩
        by_cases hbo : b = o
        · rw [ite_eq_left hbo] at hb; exact hb.elim
        · rw [ite_eq_right hbo] at hb
          exact ⟨Tower.child_subset h b hb,
            fun hxA => disjoint_left.mp (ha.sibling_interior_disjoint (Ne.symm hbo)) (hA_sub hxA) hb⟩
      · exact ⟨Tower.child_subset h o ho, hnA⟩
  rw [hEq]
  refine (r.compact_support.union (isCompact_iUnion fun b => ?_)).union hComp
  split_ifs
  · exact isCompact_empty
  · exact (h b).compact_support

/-- Compactness of `T.support \ (dec.stage6 j).interiorSupport` for any admissible 6-level tower. -/
lemma s2p2_K_rest_T_isCompact {T : Tower} (dec : SixLevelTowerDecomp T)
    (hAdm : T.Admissible) (j : dec.Stage5Idx) :
    IsCompact (T.support \ (dec.stage6 j).interiorSupport) := by
  rcases j with ⟨a₁, a₂, a₃, a₄, a₅⟩
  let st := dec.r₆ a₁ a₂ a₃ a₄ a₅
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ hAdm
  have ha₂ : (Tower.attach (dec.r₂ a₁) (dec.h₂ a₁)).Admissible := dec.eq₂ a₁ ▸ ha₁.sub a₁
  have ha₃ : (Tower.attach (dec.r₃ a₁ a₂) (dec.h₃ a₁ a₂)).Admissible := dec.eq₃ a₁ a₂ ▸ ha₂.sub a₂
  have ha₄ : (Tower.attach (dec.r₄ a₁ a₂ a₃) (dec.h₄ a₁ a₂ a₃)).Admissible := dec.eq₄ a₁ a₂ a₃ ▸ ha₃.sub a₃
  have ha₅ : (Tower.attach (dec.r₅ a₁ a₂ a₃ a₄) (dec.h₅ a₁ a₂ a₃ a₄)).Admissible := dec.eq₅ a₁ a₂ a₃ a₄ ▸ ha₄.sub a₄
  have hst_int : st.interiorSupport = (dec.h₅ a₁ a₂ a₃ a₄ a₅).interiorSupport :=
    s2p2_stage6_int_eq_h5_int dec hAdm a₁ a₂ a₃ a₄ a₅
  obtain ⟨hst_i4, hst_i3, hst_i2, hst_i1⟩ := s2p2_stage6_int_chain dec hAdm a₁ a₂ a₃ a₄ a₅
  have hc5 : IsCompact ((dec.h₅ a₁ a₂ a₃ a₄ a₅).support \ st.interiorSupport) := by
    have hatt_sub : (dec.h₅ a₁ a₂ a₃ a₄ a₅).attachingBoundary.support ⊆ (dec.h₅ a₁ a₂ a₃ a₄ a₅).support := by
      rw [congrArg Tower.attachingBoundary (dec.eq₆ a₁ a₂ a₃ a₄ a₅),
          congrArg Tower.support (dec.eq₆ a₁ a₂ a₃ a₄ a₅)]
      exact (st.surface.attachingBoundary_subset_image.trans st.body).trans (Tower.stage _)
    rw [hst_int, Tower.interiorSupport, sdiff_sdiff_eq_self hatt_sub]
    exact isCompact_attachingCircle.image_of_continuousOn
      (dec.h₅ a₁ a₂ a₃ a₄ a₅).attachingBoundary.diffeoOn.cont
  have hc4 : IsCompact ((dec.h₄ a₁ a₂ a₃ a₄).support \ st.interiorSupport) := by
    rw [congrArg Tower.support (dec.eq₅ a₁ a₂ a₃ a₄)]
    exact s2p2_attach_sdiff_compact ha₅ a₅ hst_int.subset hc5
  have hc3 : IsCompact ((dec.h₃ a₁ a₂ a₃).support \ st.interiorSupport) := by
    rw [congrArg Tower.support (dec.eq₄ a₁ a₂ a₃)]
    exact s2p2_attach_sdiff_compact ha₄ a₄ hst_i4 hc4
  have hc2 : IsCompact ((dec.h₂ a₁ a₂).support \ st.interiorSupport) := by
    rw [congrArg Tower.support (dec.eq₃ a₁ a₂)]
    exact s2p2_attach_sdiff_compact ha₃ a₃ hst_i3 hc3
  have hc1 : IsCompact ((dec.h₁ a₁).support \ st.interiorSupport) := by
    rw [congrArg Tower.support (dec.eq₂ a₁)]
    exact s2p2_attach_sdiff_compact ha₂ a₂ hst_i2 hc2
  change IsCompact (T.support \ st.interiorSupport)
  rw [congrArg Tower.support dec.eq₁]
  exact s2p2_attach_sdiff_compact ha₁ a₁ hst_i1 hc1

lemma s2p2_goodSurfaceHits_of_disjoint
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (C : SmoothCap4D b) (S : FramedSurface) (Φ : complexTwoSpace → M)
    (hDisj : Disjoint (range C.disc.core) (Φ '' S.image)) :
    P1BStep2GoodSurfaceHits orient C S Φ :=
  ⟨(finite_empty.subset fun u hu => False.elim (disjoint_left.mp hDisj (mem_range_self u) hu)),
   fun u hu => False.elim (disjoint_left.mp hDisj (mem_range_self u) hu)⟩

lemma s2p2_goodTowerHits_of_disjoint
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M) {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    (C : SmoothCap4D b) (T : Tower) (Φ : complexTwoSpace → M)
    (hDisj : Disjoint (range C.disc.core) (Φ '' T.support)) :
    P1BStep2GoodTowerHits orient C T Φ := by
  induction T with
  | terminal g => exact hDisj
  | @attach m r h ih =>
    refine ⟨s2p2_goodSurfaceHits_of_disjoint orient C r.surface Φ
        (hDisj.mono_right (image_mono (r.body.trans (Tower.stage h)))),
      fun hm p hp => s2p2_goodSurfaceHits_of_disjoint orient C (r.cap p) Φ
        (hDisj.mono_right (image_mono (((r.caps hm hp).trans r.nostrict).trans (Tower.stage h)))),
      fun i => ih i (hDisj.mono_right (image_mono (Tower.child_subset h i)))⟩

lemma s2p2_activeAboveRoot_sub_interior {T : Tower} (hAdm : T.Admissible) :
    p1bStep2_towerActiveAboveRoot T ⊆ T.interiorSupport := by
  induction T with
  | terminal _ => exact empty_subset _
  | @attach m r h ih =>
    rw [p1bStep2_towerActiveAboveRoot]
    refine union_subset (iUnion_subset fun i => union_subset ?_ ?_) ?_
    · cases hhi : h i with
      | terminal _ => exact empty_subset _
      | attach r_i h_i =>
        refine union_subset ?_ ?_
        · rintro _ ⟨u, hu, rfl⟩
          have h1 : r_i.surface.parametrization u ∈ r_i.surface.interiorImage := by
            rw [r_i.surface.interiorImage_eq_image]; exact mem_image_of_mem _ hu.1
          exact s2p2_child_interior_sub hAdm i (hhi.symm ▸ Tower.stageInterior_subset h_i (Or.inl h1))
        · rw [singleton_subset_iff]
          have hout : r.surface.parametrization (r.surface.sites.generatingCircle i.1.1.1 i.1.2 p1bStep2_unitI) ∈
              (r.outletCircle i).support := by
            rw [(r.outletCircle i).image_eq_range_circle]
            exact ⟨p1bStep2_unitI, by rw [TowerStage.outletCircle, r.surface.circle_outgoingBoundary i.1]; rfl⟩
          exact Tower.stageInterior_subset h (r.tips i hout)
    · exact (ih i (hAdm.sub i)).trans (s2p2_child_interior_sub hAdm i)
    · split_ifs with hm
      · refine iUnion₂_subset fun p hp => union_subset ?_ ?_
        · rintro _ ⟨u, hu, rfl⟩
          exact Tower.stageInterior_subset h (r.caps hm hp (mem_image_of_mem _ hu.1.1))
        · rw [singleton_subset_iff]
          have hout : r.surface.parametrization (r.surface.sites.generatingCircle p .first p1bStep2_unitI) ∈
              (r.surface.outgoingBoundary (⟨p, hp⟩, .first)).support := by
            rw [(r.surface.outgoingBoundary (⟨p, hp⟩, .first)).image_eq_range_circle]
            exact ⟨p1bStep2_unitI, by rw [r.surface.circle_outgoingBoundary (⟨p, hp⟩, .first)]; rfl⟩
          exact Tower.stageInterior_subset h (Or.inl (r.surface.outgoingBoundary_subset_interior _ hout))
      · exact empty_subset _

end S2P2TowerHelpers

/-! ## Section 2 — Inner Restriction at `r_in'` & Generic / Balance / Good-Hit Transfer -/

section S2P2InnerTransfer

variable {M : Type} [MetricSpace M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

set_option maxHeartbeats 400000 in
/-- Given Rodrigues-spliced `C_rod` on `[r_in, 1)`, picks `r_in' ∈ [r_in, 1)` so `A_out'` avoids
compact `K_S`, restricts `C_rod` to `(b_in, C_in)` avoiding `K_S ∪ K_base` on `b_in`, and
transfers `P1BStep2GenericCap`, `discSelfInterSignSum = 0`, and `P1BStep2GoodSurfaceHits`! -/
theorem s2p2_restrict_and_transfer
    (orient : SmoothOrientation4D M) {K_obs : Set M}
    {b_rod : FramedDiskBoundary M K_obs} (C_rod : SmoothCap4D b_rod)
    {raw : Euc2 → M} {d_t r_in R_t : ℝ}
    (hdt0 : 0 < d_t) (hdt_rin : d_t < r_in) (hrin_lt1 : r_in < 1) (h1Rt : 1 < R_t)
    (hCrod_gen : P1BStep2GenericCap orient C_rod)
    (hCrod_bal : discSelfInterSignSum orient C_rod.disc = 0)
    (hCrod_col : ∀ u : Euc2, d_t < ‖u‖ → ‖u‖ < R_t → C_rod.disc.extMap (euc2ProdToEuc4 (u, 0)) = raw u)
    (hCrod_reg : ∀ u : Euc2, d_t < ‖u‖ → ‖u‖ < R_t →
      Function.Bijective (fderiv ℝ (chartAt Euc4 (C_rod.disc.extMap (euc2ProdToEuc4 (u, 0))) ∘
        C_rod.disc.extMap) (euc2ProdToEuc4 (u, 0))))
    (hRaw_inj : InjOn raw {u : Euc2 | d_t < ‖u‖ ∧ ‖u‖ < R_t})
    (hCrod_in_out : Disjoint (C_rod.disc.core '' {u : ClosedD2 | ‖u.1‖ < r_in})
      (C_rod.disc.core '' {u : ClosedD2 | r_in ≤ ‖u.1‖}))
    {K_S K_base : Set M} (hKS_cl : IsClosed K_S) (hKbase_cl : IsClosed K_base)
    (hS1_disj_KS : Disjoint (discCoreMap4D C_rod.disc '' Metric.sphere (0 : Euc2) 1) K_S)
    (hOuter_disj_base : ∀ u : Euc2, r_in ≤ ‖u‖ → ‖u‖ < 1 → discCoreMap4D C_rod.disc u ∉ K_base)
    (surf : FramedSurface) (Φ : complexTwoSpace → M)
    (hCrod_outSt : Disjoint (C_rod.disc.core '' {u : ClosedD2 | r_in ≤ ‖u.1‖ ∧ ‖u.1‖ < 1}) (Φ '' surf.image))
    (hCrod_finSt : {u : ClosedD2 | ‖u.1‖ < r_in ∧ C_rod.disc.core u ∈ Φ '' surf.image}.Finite)
    (hCrod_goodSt : ∀ u : ClosedD2, ‖u.1‖ < r_in → C_rod.disc.core u ∈ Φ '' surf.image →
      (∀ v : ClosedD2, C_rod.disc.core v = C_rod.disc.core u → v = u) ∧
      ∃ x ∈ surf.sites.regularInterior,
        Φ (surf.parametrization x) = C_rod.disc.core u ∧
        p1bStep2_surfaceOrientedSign4D orient surf Φ
          (fun z : Euc2 => discCoreMap4D C_rod.disc (r_in • z)) (r_in⁻¹ • u.1) x ≠ 0) :
    ∃ (r_in' ρ_t : ℝ) (b_in : FramedDiskBoundary M K_obs) (C_in : SmoothCap4D b_in),
      r_in ≤ r_in' ∧ r_in' < 1 ∧ d_t < r_in' ∧ 0 < r_in' ∧ 0 < ρ_t ∧ ρ_t ≤ 1 ∧
      IsCompact (C_rod.disc.core '' {w : ClosedD2 | r_in' ≤ ‖w.1‖}) ∧
      Disjoint (C_rod.disc.core '' {w : ClosedD2 | r_in' ≤ ‖w.1‖}) K_S ∧
      Disjoint (C_rod.disc.core '' {u : ClosedD2 | ‖u.1‖ < r_in'})
        (C_rod.disc.core '' {w : ClosedD2 | r_in' ≤ ‖w.1‖}) ∧
      (∀ z : Euc4, C_in.disc.extMap z =
        C_rod.disc.extMap (euc2ProdToEuc4 (r_in' • (euc4ToEuc2Prod z).1, ρ_t • (euc4ToEuc2Prod z).2))) ∧
      range C_in.disc.framing ⊆ range C_rod.disc.framing ∧
      Disjoint (C_in.disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2})
        (C_rod.disc.core '' {w : ClosedD2 | r_in' ≤ ‖w.1‖}) ∧
      Disjoint (range b_in.map) (K_S ∪ K_base) ∧
      P1BStep2GenericCap orient C_in ∧
      discSelfInterSignSum orient C_in.disc = 0 ∧
      P1BStep2GoodSurfaceHits orient C_in surf Φ := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc2) 1)
  have hrin_pos : 0 < r_in := hdt0.trans hdt_rin
  have hCrod_core_cont : Continuous (discCoreMap4D C_rod.disc) :=
    C_rod.disc.contMDiff_extMap.continuous.comp (continuous_euc2ProdToEuc4.comp (continuous_id.prodMk continuous_const))
  obtain ⟨δ_S, hδS_pos, hδS_sub⟩ :=
    (isCompact_sphere (0 : Euc2) 1).exists_thickening_subset_open
      (hKS_cl.isOpen_compl.preimage hCrod_core_cont)
      (fun u hu => disjoint_left.mp hS1_disj_KS ⟨u, hu, rfl⟩)
  let r_in' : ℝ := max r_in (1 - min (δ_S / 2) ((1 - r_in) / 2))
  have hrin_le_rin' : r_in ≤ r_in' := le_max_left _ _
  have hrin'_lt1 : r_in' < 1 := max_lt hrin_lt1 (by linarith only [lt_min (half_pos hδS_pos) (half_pos (sub_pos.mpr hrin_lt1))])
  have hdt_rin' : d_t < r_in' := hdt_rin.trans_le hrin_le_rin'
  have hrin'_pos : 0 < r_in' := hdt0.trans hdt_rin'
  let A_out' : Set M := C_rod.disc.core '' {w : ClosedD2 | r_in' ≤ ‖w.1‖}
  have hAout'_cpt : IsCompact A_out' :=
    (isClosed_le continuous_const (continuous_norm.comp continuous_subtype_val)).isCompact.image C_rod.disc.core.continuous
  have hAout'_disj_S : Disjoint A_out' K_S := by
    rw [disjoint_left]; rintro _ ⟨w, hw, rfl⟩ hyS
    have hw' : r_in' ≤ ‖w.1‖ := hw
    have hw_ne : w.1 ≠ 0 := norm_pos_iff.mp (hrin'_pos.trans_le hw')
    have hnorm_unit : ‖‖w.1‖⁻¹ • w.1‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne)]
    have hdist_w : dist w.1 (‖w.1‖⁻¹ • w.1) < δ_S := by
      rw [dist_eq_norm]
      have hsub : w.1 - ‖w.1‖⁻¹ • w.1 = (1 - ‖w.1‖⁻¹) • w.1 := by rw [sub_smul, one_smul]
      rw [hsub, norm_smul, Real.norm_eq_abs]
      have hw_le1 : ‖w.1‖ ≤ 1 := mem_closedBall_zero_iff.mp w.2
      have hpos_w : 0 < ‖w.1‖ := hrin'_pos.trans_le hw'
      have h1 : |1 - ‖w.1‖⁻¹| * ‖w.1‖ = 1 - ‖w.1‖ := by
        rw [abs_of_nonpos (sub_nonpos.mpr ((one_le_inv₀ hpos_w).mpr hw_le1))]
        field_simp [hpos_w.ne']; ring
      rw [h1]
      have hge : 1 - min (δ_S / 2) ((1 - r_in) / 2) ≤ ‖w.1‖ := (le_max_right _ _).trans hw'
      have hmin : min (δ_S / 2) ((1 - r_in) / 2) ≤ δ_S / 2 := min_le_left _ _
      linarith only [hge, hmin, hδS_pos]
    exact hδS_sub (Metric.mem_thickening_iff.mpr ⟨‖w.1‖⁻¹ • w.1, mem_sphere_zero_iff_norm.mpr hnorm_unit, hdist_w⟩)
      (by rwa [discCoreMap4D_eq_core C_rod.disc w])
  have hCrod_in_out' : Disjoint (C_rod.disc.core '' {u : ClosedD2 | ‖u.1‖ < r_in'}) A_out' := by
    rw [disjoint_left]; rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, hvEq⟩
    have hu' : ‖u.1‖ < r_in' := hu
    have hv' : r_in' ≤ ‖v.1‖ := hv
    by_cases hu0 : ‖u.1‖ < r_in
    · exact disjoint_left.mp hCrod_in_out ⟨u, hu0, rfl⟩ ⟨v, hrin_le_rin'.trans hv', hvEq⟩
    · have hu_ge : r_in ≤ ‖u.1‖ := not_lt.mp hu0
      have hu_col : C_rod.disc.core u = raw u.1 := by
        rw [← discCoreMap4D_eq_core]; exact hCrod_col u.1 (hdt_rin.trans_le hu_ge) ((mem_closedBall_zero_iff.mp u.2).trans_lt h1Rt)
      have hv_col : C_rod.disc.core v = raw v.1 := by
        rw [← discCoreMap4D_eq_core]; exact hCrod_col v.1 (hdt_rin'.trans_le hv') ((mem_closedBall_zero_iff.mp v.2).trans_lt h1Rt)
      have huv := hRaw_inj ⟨hdt_rin.trans_le hu_ge, (mem_closedBall_zero_iff.mp u.2).trans_lt h1Rt⟩
        ⟨hdt_rin'.trans_le hv', (mem_closedBall_zero_iff.mp v.2).trans_lt h1Rt⟩ (hu_col.symm.trans (hvEq.symm.trans hv_col))
      have hneq : ‖u.1‖ = ‖v.1‖ := congrArg norm huv
      linarith only [hu', hv', hneq]
  have hSr_disj_Kbdy : Disjoint (discCoreMap4D C_rod.disc '' Metric.sphere (0 : Euc2) r_in') (K_S ∪ K_base) := by
    rw [disjoint_left]; rintro _ ⟨u, hu, rfl⟩ (hyS | hyB)
    · have hu1 : ‖u‖ = r_in' := mem_sphere_zero_iff_norm.mp hu
      have huD : u ∈ ClosedD2 := mem_closedBall_zero_iff.mpr (hu1.le.trans hrin'_lt1.le)
      exact disjoint_left.mp hAout'_disj_S ⟨⟨u, huD⟩, hu1.ge, (discCoreMap4D_eq_core C_rod.disc ⟨u, huD⟩).symm⟩ hyS
    · have hu1 : ‖u‖ = r_in' := mem_sphere_zero_iff_norm.mp hu
      exact hOuter_disj_base u (hrin_le_rin'.trans hu1.ge) (hu1.trans_lt hrin'_lt1) hyB
  obtain ⟨b_in, C_in, ρ_t, hρt0, hρt1, hCin_ext, hCin_sub_rod, hCin_open_disj_Aout', hb_in_disj_Kbdy⟩ :=
    sub1BC05A_restrict_smoothCap_inner_avoid C_rod hdt0 hdt_rin' hrin'_lt1 h1Rt hCrod_col hRaw_inj
      hCrod_in_out' (hKS_cl.union hKbase_cl) hSr_disj_Kbdy
  have hCin_core_eq (u : Euc2) : discCoreMap4D C_in.disc u = discCoreMap4D C_rod.disc (r_in' • u) := by
    change C_in.disc.extMap (euc2ProdToEuc4 (u, 0)) = C_rod.disc.extMap (euc2ProdToEuc4 (r_in' • u, 0))
    rw [hCin_ext]; simp [euc4ToEuc2Prod_euc2ProdToEuc4]
  have hCin_core_lt1 (u : ClosedD2) : ‖r_in' • u.1‖ < 1 := by
    rw [norm_smul, Real.norm_of_nonneg hrin'_pos.le]; nlinarith only [hrin'_pos, hrin'_lt1, mem_closedBall_zero_iff.mp u.2, norm_nonneg u.1]
  have hCin_core_pt (u : ClosedD2) :
      C_in.disc.core u = C_rod.disc.core ⟨r_in' • u.1, mem_closedBall_zero_iff.mpr (hCin_core_lt1 u).le⟩ := by
    rw [← discCoreMap4D_eq_core, hCin_core_eq]
    exact discCoreMap4D_eq_core C_rod.disc ⟨r_in' • u.1, mem_closedBall_zero_iff.mpr (hCin_core_lt1 u).le⟩
  have hCin_gen : P1BStep2GenericCap orient C_in := by
    have hdp_open : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
        discCoreMap4D C_in.disc u = discCoreMap4D C_in.disc v → ‖u‖ < 1 ∧ ‖v‖ < 1 := by
      intro u hu v hv hne hEq
      rw [hCin_core_eq, hCin_core_eq] at hEq
      have hne' : r_in' • u ≠ r_in' • v := fun h => hne (smul_right_injective Euc2 hrin'_pos.ne' h)
      have hle_u : ‖r_in' • u‖ ≤ r_in' := by rw [norm_smul, Real.norm_of_nonneg hrin'_pos.le]; nlinarith only [hrin'_pos, mem_closedBall_zero_iff.mp hu]
      have hle_v : ‖r_in' • v‖ ≤ r_in' := by rw [norm_smul, Real.norm_of_nonneg hrin'_pos.le]; nlinarith only [hrin'_pos, mem_closedBall_zero_iff.mp hv]
      have hEqC : C_rod.disc.core ⟨r_in' • u, mem_closedBall_zero_iff.mpr (hle_u.trans hrin'_lt1.le)⟩ =
          C_rod.disc.core ⟨r_in' • v, mem_closedBall_zero_iff.mpr (hle_v.trans hrin'_lt1.le)⟩ := by
        rw [← discCoreMap4D_eq_core, ← discCoreMap4D_eq_core]; exact hEq
      by_contra hnot
      have hnorm : ‖r_in' • u‖ = r_in' ∨ ‖r_in' • v‖ = r_in' := by
        by_cases hu1 : ‖u‖ < 1
        · have hv1 : ‖v‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp hv) (not_lt.mp fun h => hnot ⟨hu1, h⟩)
          exact Or.inr (by rw [norm_smul, Real.norm_of_nonneg hrin'_pos.le, hv1, mul_one])
        · have hu1' : ‖u‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp hu) (not_lt.mp hu1)
          exact Or.inl (by rw [norm_smul, Real.norm_of_nonneg hrin'_pos.le, hu1', mul_one])
      rcases hnorm with hru | hrv
      · by_cases hlt : ‖r_in' • v‖ < r_in'
        · exact disjoint_left.mp hCrod_in_out'
            ⟨⟨r_in' • v, mem_closedBall_zero_iff.mpr (hle_v.trans hrin'_lt1.le)⟩, hlt, rfl⟩
            ⟨⟨r_in' • u, mem_closedBall_zero_iff.mpr (hle_u.trans hrin'_lt1.le)⟩, hru.ge, hEqC⟩
        · have hrv' : ‖r_in' • v‖ = r_in' := le_antisymm hle_v (not_lt.mp hlt)
          exact hne' (hRaw_inj ⟨hru.symm ▸ hdt_rin', hru.symm ▸ (hrin'_lt1.trans h1Rt)⟩
            ⟨hrv'.symm ▸ hdt_rin', hrv'.symm ▸ (hrin'_lt1.trans h1Rt)⟩
            ((hCrod_col _ (hru.symm ▸ hdt_rin') (hru.symm ▸ (hrin'_lt1.trans h1Rt))).symm.trans
              (hEq.trans (hCrod_col _ (hrv'.symm ▸ hdt_rin') (hrv'.symm ▸ (hrin'_lt1.trans h1Rt))))))
      · by_cases hlt : ‖r_in' • u‖ < r_in'
        · exact disjoint_left.mp hCrod_in_out'
            ⟨⟨r_in' • u, mem_closedBall_zero_iff.mpr (hle_u.trans hrin'_lt1.le)⟩, hlt, rfl⟩
            ⟨⟨r_in' • v, mem_closedBall_zero_iff.mpr (hle_v.trans hrin'_lt1.le)⟩, hrv.ge, hEqC.symm⟩
        · have hru' : ‖r_in' • u‖ = r_in' := le_antisymm hle_u (not_lt.mp hlt)
          exact hne' (hRaw_inj ⟨hru'.symm ▸ hdt_rin', hru'.symm ▸ (hrin'_lt1.trans h1Rt)⟩
            ⟨hrv.symm ▸ hdt_rin', hrv.symm ▸ (hrin'_lt1.trans h1Rt)⟩
            ((hCrod_col _ (hru'.symm ▸ hdt_rin') (hru'.symm ▸ (hrin'_lt1.trans h1Rt))).symm.trans
              (hEq.trans (hCrod_col _ (hrv.symm ▸ hdt_rin') (hrv.symm ▸ (hrin'_lt1.trans h1Rt))))))
    have htr : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
        discCoreMap4D C_in.disc u = discCoreMap4D C_in.disc v →
        IsManifoldTransverseAt 4 (discCoreMap4D C_in.disc) (discCoreMap4D C_in.disc) u v := by
      intro u hu v hv hne hEq
      have hcdR : ContMDiff (𝓘(ℝ, Euc2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D C_rod.disc) :=
        C_rod.disc.contMDiff_extMap.comp (euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)).contMDiff
      have hfun : discCoreMap4D C_in.disc = fun w => discCoreMap4D C_rod.disc (r_in' • w) := funext hCin_core_eq
      rw [hfun]
      exact p1bStep2_transverse_smul hrin'_pos.ne' hcdR
        (hCrod_gen.transverse (r_in' • u) (mem_closedBall_zero_iff.mpr (hCin_core_lt1 ⟨u, hu⟩).le)
          (r_in' • v) (mem_closedBall_zero_iff.mpr (hCin_core_lt1 ⟨v, hv⟩).le)
          (fun h => hne (smul_right_injective Euc2 hrin'_pos.ne' h)) (by simpa only [hCin_core_eq] using hEq))
    have hnt : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, ∀ w_p ∈ ClosedD2,
        discCoreMap4D C_in.disc u = discCoreMap4D C_in.disc v →
        discCoreMap4D C_in.disc u = discCoreMap4D C_in.disc w_p → u = v ∨ u = w_p ∨ v = w_p := by
      intro u hu v hv w_p hw h12 h13
      rw [hCin_core_eq, hCin_core_eq] at h12 h13
      rcases hCrod_gen.no_triple (r_in' • u) (mem_closedBall_zero_iff.mpr (hCin_core_lt1 ⟨u, hu⟩).le)
          (r_in' • v) (mem_closedBall_zero_iff.mpr (hCin_core_lt1 ⟨v, hv⟩).le)
          (r_in' • w_p) (mem_closedBall_zero_iff.mpr (hCin_core_lt1 ⟨w_p, hw⟩).le) h12 h13 with h | h | h
      · exact Or.inl (smul_right_injective Euc2 hrin'_pos.ne' h)
      · exact Or.inr (Or.inl (smul_right_injective Euc2 hrin'_pos.ne' h))
      · exact Or.inr (Or.inr (smul_right_injective Euc2 hrin'_pos.ne' h))
    have hfin : {q : ClosedD2 × ClosedD2 | q.1 ≠ q.2 ∧ C_in.disc.core q.1 = C_in.disc.core q.2}.Finite := by
      let mapP : ClosedD2 × ClosedD2 → ClosedD2 × ClosedD2 := fun q =>
        (⟨r_in' • q.1.1, mem_closedBall_zero_iff.mpr (hCin_core_lt1 q.1).le⟩,
         ⟨r_in' • q.2.1, mem_closedBall_zero_iff.mpr (hCin_core_lt1 q.2).le⟩)
      have hmap_inj : Injective mapP := fun a b hEq => Prod.ext
        (Subtype.ext (smul_right_injective Euc2 hrin'_pos.ne' (congrArg (fun p : ClosedD2 × ClosedD2 => p.1.1) hEq)))
        (Subtype.ext (smul_right_injective Euc2 hrin'_pos.ne' (congrArg (fun p : ClosedD2 × ClosedD2 => p.2.1) hEq)))
      refine (hCrod_gen.dp_fin.preimage hmap_inj.injOn).subset fun q ⟨hne, hEq⟩ => ⟨?_, ?_⟩
      · intro h; exact hne (Subtype.ext (smul_right_injective Euc2 hrin'_pos.ne' (congrArg Subtype.val h)))
      · simpa only [mapP, hCin_core_pt] using hEq
    exact ⟨hdp_open, htr, hnt, hfin⟩
  have hCin_bal : discSelfInterSignSum orient C_in.disc = 0 := by
    have hEq_bal : discSelfInterSignSum orient C_in.disc = discSelfInterSignSum orient C_rod.disc := by
      obtain ⟨_, C_gl0, _, _, _, _, hL, hR, _, _, _, _, hsi_gl⟩ :=
        p1bStep2_glue_inner_smoothCap orient C_rod hdt0 hdt_rin' hrin'_lt1 h1Rt hρt0 hρt1
          hCrod_col hCrod_reg hRaw_inj C_in C_in hCin_ext EventuallyEq.rfl
          (fun u hu hmem => by
            rw [hCin_core_pt] at hmem
            have hlt : ‖r_in' • u.1‖ < r_in' := by rw [norm_smul, Real.norm_of_nonneg hrin'_pos.le]; nlinarith only [hrin'_pos, hu]
            exact disjoint_left.mp hCrod_in_out'
              ⟨⟨r_in' • u.1, mem_closedBall_zero_iff.mpr (hCin_core_lt1 u).le⟩, hlt, rfl⟩ hmem) hCin_gen
      have hCore_gl : ∀ u ∈ ClosedD2, discCoreMap4D C_gl0.disc u = discCoreMap4D C_rod.disc u := fun u _ => by
        change C_gl0.disc.extMap (euc2ProdToEuc4 (u, 0)) = C_rod.disc.extMap (euc2ProdToEuc4 (u, 0))
        by_cases hle : ‖u‖ ≤ r_in'
        · rw [hL u hle, hCin_ext]; simp [euc4ToEuc2Prod_euc2ProdToEuc4, smul_smul, mul_inv_cancel₀ hrin'_pos.ne']
        · exact hR u (le_of_not_ge hle)
      exact hsi_gl.symm.trans (l4Disk_preserve_dp_invariants_of_eqCore orient C_rod C_gl0 hCore_gl
        hCrod_gen.dp_open hCrod_gen.transverse hCrod_gen.no_triple).2.2.2
    exact hEq_bal.trans hCrod_bal
  have hGood_st_in : P1BStep2GoodSurfaceHits orient C_in surf Φ := by
    have hFin_in : {u : ClosedD2 | C_in.disc.core u ∈ Φ '' surf.image}.Finite := by
      let mapR : ClosedD2 → ClosedD2 := fun u => ⟨r_in' • u.1, mem_closedBall_zero_iff.mpr (hCin_core_lt1 u).le⟩
      have hmap_inj : Injective mapR := fun a b hEq =>
        Subtype.ext (smul_right_injective Euc2 hrin'_pos.ne' (congrArg Subtype.val hEq))
      refine (hCrod_finSt.preimage hmap_inj.injOn).subset fun u hu => ?_
      change C_in.disc.core u ∈ Φ '' surf.image at hu
      rw [hCin_core_pt] at hu
      refine ⟨?_, hu⟩
      change ‖r_in' • u.1‖ < r_in
      by_contra hge
      exact disjoint_left.mp hCrod_outSt ⟨mapR u, ⟨not_lt.mp hge, hCin_core_lt1 u⟩, rfl⟩ hu
    refine ⟨hFin_in, fun u hu => ?_⟩
    rw [hCin_core_pt] at hu
    have hlt_rin : ‖r_in' • u.1‖ < r_in := by
      by_contra hge
      exact disjoint_left.mp hCrod_outSt ⟨⟨r_in' • u.1, mem_closedBall_zero_iff.mpr (hCin_core_lt1 u).le⟩,
        ⟨not_lt.mp hge, hCin_core_lt1 u⟩, rfl⟩ hu
    have hu_open : u.1 ∈ OpenD2 := by
      rw [mem_ball_zero_iff]
      have h1 : r_in' * ‖u.1‖ < r_in := by simpa [norm_smul, Real.norm_of_nonneg hrin'_pos.le] using hlt_rin
      nlinarith only [h1, hrin_le_rin', hrin'_pos]
    obtain ⟨huniqR, x, hx_reg, hx_eq, hx_sign⟩ := hCrod_goodSt
      ⟨r_in' • u.1, mem_closedBall_zero_iff.mpr (hCin_core_lt1 u).le⟩ hlt_rin hu
    refine ⟨hu_open, fun v hv => ?_, x, hx_reg, hx_eq.trans (hCin_core_pt u).symm, ?_⟩
    · rw [hCin_core_pt v, hCin_core_pt u] at hv
      exact Subtype.ext (smul_right_injective Euc2 hrin'_pos.ne' (congrArg Subtype.val (huniqR _ hv)))
    · have hfun : discCoreMap4D C_in.disc = fun z : Euc2 => discCoreMap4D C_rod.disc (r_in' • z) :=
        funext hCin_core_eq
      rw [hfun, sub1BC05A_surfSign_scale_cap orient C_rod surf Φ hrin'_pos u.1 x]
      have hsc2 := sub1BC05A_surfSign_scale_cap orient C_rod surf Φ hrin_pos (r_in⁻¹ • (r_in' • u.1)) x
      have hpt : r_in • (r_in⁻¹ • (r_in' • u.1)) = r_in' • u.1 := by
        rw [smul_smul, mul_inv_cancel₀ hrin_pos.ne', one_smul]
      rw [hpt] at hsc2
      rw [← hsc2]; exact hx_sign
  exact ⟨r_in', ρ_t, b_in, C_in, hrin_le_rin', hrin'_lt1, hdt_rin', hrin'_pos, hρt0, hρt1,
    hAout'_cpt, hAout'_disj_S, hCrod_in_out', hCin_ext, hCin_sub_rod,
    hCin_open_disj_Aout', hb_in_disj_Kbdy, hCin_gen, hCin_bal, hGood_st_in⟩

end S2P2InnerTransfer

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.s2p2_K_rest_T_isCompact
#print axioms Poincare4DModern.Core.s2p2_restrict_and_transfer
