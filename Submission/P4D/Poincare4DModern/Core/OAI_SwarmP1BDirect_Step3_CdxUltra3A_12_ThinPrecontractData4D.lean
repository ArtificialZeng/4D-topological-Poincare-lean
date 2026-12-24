import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_11_RichPatchClearance4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniEng_P181_04A1_Stage2ThinAndPolarCollar4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS1_01_ProtectedStage2_4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Global far-torus thinning for Step 1

The stage-two plane patch can meet the torus seam. The base lift needs
only the far torus, not that whole handle torus. The existing local
thinning theorem is assembled below across the full index family.
-/
set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real BigOperators Classical
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

section Thin

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
  {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
  {S0 : P1BStep3Stage0Data C1}

/-- The far torus sections at a stage-one outlet. -/
def cdxUltra3A_farTori {k : OG.κ}
    (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower) (i₁ : dec.r₁.Outlet) : Set M :=
    ⋃ p ∈ (dec.r₂ i₁).surface.sites.sites,
      T6.Φ '' ((dec.r₂ i₁).surface.chart ''
        (((dec.r₂ i₁).surface.sites.torusInclusion p ''
          (diskInTorus '' ball (0 : ℂ) (4 / 3))ᶜ) ×ˢ ({(0 : ℂ)} : Set ℂ)))

private theorem ultra_farTori_interior {k : OG.κ}
    (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower) (i₁ : dec.r₁.Outlet) :
    cdxUltra3A_farTori T6 dec i₁ ⊆ T6.Φ '' (dec.h₁ i₁).interiorSupport := by
  intro y hy
  rcases mem_iUnion₂.mp hy with ⟨p, hp, ⟨_, ⟨⟨s, w⟩, ⟨⟨t, ht, rfl⟩, hw⟩, rfl⟩, rfl⟩⟩
  have hw0 : w = 0 := hw
  subst w
  have ht_pt : t ∈ puncturedTorus := by
    intro ht'
    exact ht (image_mono (ball_subset_ball (by norm_num : (1 : ℝ) ≤ 4 / 3)) ht')
  have h_int : (dec.r₂ i₁).surface.sites.torusInclusion p t ∈ (dec.r₂ i₁).surface.sites.interior :=
    (dec.r₂ i₁).surface.sites.torusInclusion_mem_interior hp (puncturedTorus_subset_chart ht_pt)
  have h_r2 : (dec.r₂ i₁).surface.chart ((dec.r₂ i₁).surface.sites.torusInclusion p t, 0) ∈
      (dec.r₂ i₁).interiorSupport :=
    Or.inl ((dec.r₂ i₁).surface.interiorImage_eq_image ▸ mem_image_of_mem _ h_int)
  have h_h1 : (dec.r₂ i₁).surface.chart ((dec.r₂ i₁).surface.sites.torusInclusion p t, 0) ∈
      (dec.h₁ i₁).interiorSupport := by
    rw [congrArg Tower.interiorSupport (dec.eq₂ i₁)]
    exact Tower.stageInterior_subset _ h_r2
  exact ⟨_, h_h1, rfl⟩

theorem cdxUltra3A_farTori_sub_base {k : OG.κ}
    (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower) (i₁ : dec.r₁.Outlet) :
    cdxUltra3A_farTori T6 dec i₁ ⊆ T6.baseCarrier := by
  refine (ultra_farTori_interior T6 dec i₁).trans ?_
  apply (image_mono ?_).trans (subset_union_left : T6.Φ '' (T6.tower.support ∪ T6.L) ⊆ T6.baseCarrier)
  have h : (dec.h₁ i₁).support ⊆ T6.tower.support := by
    exact congrArg Tower.support dec.eq₁ ▸ Tower.child_subset dec.h₁ i₁
  exact ((dec.h₁ i₁).nostrict.trans h).trans subset_union_left

theorem cdxUltra3A_farTori_disj_other_r2 {k : OG.κ}
    (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower) {i₁ j₁ : dec.r₁.Outlet} (hne : i₁ ≠ j₁) :
    Disjoint (cdxUltra3A_farTori T6 dec i₁) (T6.Φ '' (dec.r₂ j₁).surface.image) := by
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ T6.admissible
  have h1 (i : dec.r₁.Outlet) : (dec.h₁ i).support ⊆ T6.W := by
    have hs : (dec.h₁ i).support ⊆ T6.tower.support := by
      exact congrArg Tower.support dec.eq₁ ▸ Tower.child_subset dec.h₁ i
    exact hs.trans (subset_union_left.trans T6.base_sub)
  have h2 : (dec.r₂ j₁).surface.image ⊆ (dec.h₁ j₁).support :=
    (dec.r₂ j₁).body.trans (dec.eq₂ j₁ ▸ Tower.stage _)
  rw [Set.disjoint_left]
  intro y hy₁ hy₂
  rcases ultra_farTori_interior T6 dec i₁ hy₁ with ⟨a, ha, rfl⟩
  rcases hy₂ with ⟨b, hb, heq⟩
  have hab : b = a := T6.injective (h1 j₁ (h2 hb)) (h1 i₁ ((dec.h₁ i₁).nostrict ha)) heq
  exact Set.disjoint_left.mp (ha₁.sibling_interior_disjoint hne) ha (hab ▸ h2 hb)

/-- A sphere whose base contacts are restricted to one Stage-2 image
is already disjoint from the far tori of every other Stage-2 image. -/
theorem cdxUltra3A_dual_disj_foreign_farTori {k : OG.κ}
    (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower) {i₁ j₁ : dec.r₁.Outlet} (hne : i₁ ≠ j₁)
    (S : P1BStep3Stage2DualSphere T6 dec i₁) :
    Disjoint S.closedCarrier (cdxUltra3A_farTori T6 dec j₁) := by
  have hB := cdxUltra3A_farTori_sub_base T6 dec j₁
  have hsub : cdxUltra3A_farTori T6 dec j₁ ⊆ T6.baseCarrier \ T6.Φ '' (dec.r₂ i₁).surface.image := by
    intro y hy
    exact ⟨hB hy, Set.disjoint_left.mp (cdxUltra3A_farTori_disj_other_r2 T6 dec (Ne.symm hne)) hy⟩
  have hF : Disjoint (range S.F_patch.framing) (cdxUltra3A_farTori T6 dec j₁) :=
    S.F_disj_other_base.mono_right hsub
  refine Disjoint.union_left (Disjoint.union_left (Disjoint.union_left
    ((S.Δ_clV_disj_base.mono_left subset_union_left).mono_right hB) ?_)
    ((S.Δ_clV_disj_base.mono_left subset_union_right).mono_right hB)) hF
  rw [Set.disjoint_left]
  rintro y ⟨p, rfl⟩ hy
  obtain ⟨u, _, hu⟩ := S.M_base_loc p (hB hy)
  exact Set.disjoint_left.mp hF (S.F_patch.range_core_subset ⟨u, hu⟩) hy

set_option maxHeartbeats 1800000 in
/-- Replace all raw spheres by normal-thinned ones while preserving every
Step-0 hypothesis, and arrange clearance from the far torus of every
Stage-2 handle, simultaneously. -/
theorem cdxUltra3A_thin_precontractData (P0 : P1BStep3Prop181Step0Data C1 S0) :
    ∃ P0' : P1BStep3Prop181Step0Data C1 S0,
      (∀ k i₁, (P0'.S_raw k i₁).closedCarrier ⊆ (P0.S_raw k i₁).closedCarrier) ∧
      (∀ k i₁, (P0'.S_raw k i₁).mvfClosedCarrier ⊆ (P0.S_raw k i₁).mvfClosedCarrier) ∧
      (∀ k i₁ l j₁, Disjoint (P0'.S_raw k i₁).closedCarrier
        (cdxUltra3A_farTori (C1.T6 l) (S0.dec l) j₁)) ∧
      P0'.U_clean = P0.U_clean ∧ P0'.W_pi1_clean = P0.W_pi1_clean := by
  have hThin : ∀ k i₁, ∃ S' : P1BStep3Stage2DualSphere (C1.T6 k) (S0.dec k) i₁,
      S'.closedCarrier ⊆ (P0.S_raw k i₁).closedCarrier ∧
      S'.mvfClosedCarrier ⊆ (P0.S_raw k i₁).mvfClosedCarrier ∧
      Disjoint S'.closedCarrier (cdxUltra3A_farTori (C1.T6 k) (S0.dec k) i₁) := fun k i₁ => by
    obtain ⟨S', hC, hM, hD, _⟩ := p1bStep3_uniEng_stage2DualSphere_avoid_r2Tori (P0.S_raw k i₁)
    exact ⟨S', hC, hM, hD⟩
  choose S' hC hM hD using hThin
  let P0' : P1BStep3Prop181Step0Data C1 S0 :=
    { P0 with
      S_raw := S'
      S_raw_foreign_base := fun k i₁ l hne => (P0.S_raw_foreign_base k i₁ l hne).mono_left (hC k i₁)
      S_raw_MVF_disj_cap7 := fun k i₁ l t => (P0.S_raw_MVF_disj_cap7 k i₁ l t).mono_left (hM k i₁)
      S_raw_MVF_disj_h2 := fun k i₁ i₁' i₂ => (P0.S_raw_MVF_disj_h2 k i₁ i₁' i₂).mono_left (hM k i₁)
      S_raw_mixed := fun k i₁ x hx => P0.S_raw_mixed k i₁ x (hC k i₁ hx)
      U_clean_disj_Sraw := fun k i₁ l j₁ => (P0.U_clean_disj_Sraw k i₁ l j₁).mono_right (hC l j₁) }
  refine ⟨P0', hC, hM, ?_, rfl, rfl⟩
  intro k i₁ l j₁
  by_cases hk : k = l
  · subst l
    by_cases hi : i₁ = j₁
    · subst j₁
      exact hD k i₁
    · exact cdxUltra3A_dual_disj_foreign_farTori (C1.T6 k) (S0.dec k) hi (S' k i₁)
  · exact ((P0.S_raw_foreign_base k i₁ l hk).mono_left (hC k i₁)).mono_right
      (cdxUltra3A_farTori_sub_base (C1.T6 l) (S0.dec l) j₁)

end Thin
end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.cdxUltra3A_farTori_sub_base
#print axioms Poincare4DModern.Core.cdxUltra3A_farTori_disj_other_r2
#print axioms Poincare4DModern.Core.cdxUltra3A_dual_disj_foreign_farTori
#print axioms Poincare4DModern.Core.cdxUltra3A_thin_precontractData
