import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_01_LocalizedBase4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDual_03B1_DualCoreRooms4D
import Batteries.Tactic.OpenPrivate

set_option maxSynthPendingDepth 3


set_option autoImplicit false
set_option linter.unusedVariables true

noncomputable section
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real BigOperators
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

open private uniDual_03B1_dualCore_pre_sub_h1_int
  uniDual_03B1_dualCore_pre_disj_same_r2 from
  Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_UniDual_03B1_DualCoreRooms4D

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
  {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
  {S0 : P1BStep3Stage0Data C1}

abbrev CdxUltra3AHandleIdx (S0 : P1BStep3Stage0Data C1) :=
  Σ k : OG.κ, Σ i₁ : (S0.dec k).r₁.Outlet,
    {i₂ : ((S0.dec k).r₂ i₁).Outlet // (S0.dec k).isPlus2 i₂ = true}

def cdxUltra3A_torusModel {T : Tower} (dec : SixLevelTowerDecomp T)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet) : Set complexTwoSpace :=
  (dec.r₂ i₁).surface.chart ''
    (((dec.r₂ i₁).surface.sites.torusInclusion i₂.1.1.1 '' puncturedTorus) ×ˢ ({(0 : ℂ)} : Set ℂ))

def cdxUltra3A_handleModel {T : Tower} (dec : SixLevelTowerDecomp T)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet) : Set complexTwoSpace :=
  (dec.r₃ i₁ i₂).surface.image ∪
  (dec.h₂ i₁ (p1bStep3_dualStage2Outlet dec i₂)).support ∪
  cdxUltra3A_torusModel dec i₁ i₂

def cdxUltra3A_handleCore (S0 : P1BStep3Stage0Data C1) (h : CdxUltra3AHandleIdx S0) : Set M :=
  (C1.T6 h.1).Φ '' cdxUltra3A_handleModel (S0.dec h.1) h.2.1 h.2.2.1

theorem cdxUltra3A_handleModel_sub_tower
    (k : OG.κ) (i₁ : (S0.dec k).r₁.Outlet) (i₂ : ((S0.dec k).r₂ i₁).Outlet) :
    cdxUltra3A_handleModel (S0.dec k) i₁ i₂ ⊆ (C1.T6 k).tower.support := by
  have h := uniDual_03B1_dualCore_pre_sub_h1_int (C1.T6 k) (S0.dec k) i₁ i₂
  exact h.trans (fun _ hx => ((S0.dec k).eq₁.symm ▸ Tower.child_subset (S0.dec k).h₁ i₁) hx.1)

theorem cdxUltra3A_handleCore_base (h : CdxUltra3AHandleIdx S0) :
    cdxUltra3A_handleCore S0 h ⊆ (C1.T6 h.1).baseCarrier :=
  (image_mono ((cdxUltra3A_handleModel_sub_tower (S0 := S0) h.1 h.2.1 h.2.2.1).trans
    subset_union_left)).trans subset_union_left

theorem cdxUltra3A_handleCore_chart (h : CdxUltra3AHandleIdx S0) :
    cdxUltra3A_handleCore S0 h ⊆ (C1.T6 h.1).Φ '' (C1.T6 h.1).W :=
  image_mono ((cdxUltra3A_handleModel_sub_tower (S0 := S0) h.1 h.2.1 h.2.2.1).trans
    (subset_union_left.trans (C1.T6 h.1).base_sub))

theorem cdxUltra3A_handleCore_compact (h : CdxUltra3AHandleIdx S0) :
    IsCompact (cdxUltra3A_handleCore S0 h) := by
  let dec := S0.dec h.1
  let i₁ := h.2.1
  let i₂ := h.2.2.1
  let r₂ := dec.r₂ i₁
  have hKtor : IsCompact (cdxUltra3A_torusModel dec i₁ i₂) := by
    have h1 : IsCompact (r₂.surface.sites.torusInclusion i₂.1.1.1 '' puncturedTorus) :=
      isCompact_puncturedTorus.image_of_continuousOn
        ((r₂.surface.sites.diffeoOn_torusInclusion i₂.1.1.2).cont.mono puncturedTorus_subset_chart)
    exact (h1.prod isCompact_singleton).image_of_continuousOn
      (r₂.surface.diffeoOn.cont.mono fun ⟨a, w⟩ ⟨⟨t, ht, ha⟩, hw⟩ =>
        ⟨ha ▸ r₂.surface.sites.torus_mem_surface i₂.1.1.2 t ht, hw⟩)
  have hCpt := (((dec.r₃ i₁ i₂).surface.isCompact_image).union
    (dec.h₂ i₁ (p1bStep3_dualStage2Outlet dec i₂)).compact_support).union hKtor
  exact hCpt.image_of_continuousOn ((C1.T6 h.1).smooth.continuousOn.mono
    ((cdxUltra3A_handleModel_sub_tower (S0 := S0) h.1 i₁ i₂).trans
      (subset_union_left.trans (C1.T6 h.1).base_sub)))

theorem cdxUltra3A_handleCore_disj (S0 : P1BStep3Stage0Data C1) :
    Pairwise (fun h₁ h₂ : CdxUltra3AHandleIdx S0 =>
      Disjoint (cdxUltra3A_handleCore S0 h₁) (cdxUltra3A_handleCore S0 h₂)) := by
  intro h₁ h₂ hne
  by_cases hl : h₁.1 = h₂.1
  · rcases h₁ with ⟨l₁, i₁, i₂⟩; rcases h₂ with ⟨l₂, j₁, j₂⟩
    dsimp only at hl; subst hl
    rw [Set.disjoint_left]
    rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hEq⟩
    have hxEq : x₁ = x₂ := (C1.T6 l₁).injective
      ((cdxUltra3A_handleModel_sub_tower (S0 := S0) l₁ i₁ i₂.1 hx₁) |>
        (subset_union_left.trans (C1.T6 l₁).base_sub))
      ((cdxUltra3A_handleModel_sub_tower (S0 := S0) l₁ j₁ j₂.1 hx₂) |>
        (subset_union_left.trans (C1.T6 l₁).base_sub)) hEq.symm
    subst hxEq
    by_cases hi1 : i₁ = j₁
    · subst hi1
      have hi2_ne : i₂.1 ≠ j₂.1 := fun he => hne (by congr 1; congr 1; exact Subtype.ext he)
      have hfac : i₂.1.1.2 = j₂.1.1.2 := by
        have h1 := i₂.2; have h2 := j₂.2
        dsimp only [SixLevelTowerDecomp.isPlus2] at h1 h2
        cases hf1 : i₂.1.1.2 <;> cases hf2 : j₂.1.1.2 <;> simp [hf1, hf2] at h1 h2 ⊢
      exact Set.disjoint_left.mp (uniDual_03B1_dualCore_pre_disj_same_r2
        (C1.T6 l₁) (S0.dec l₁) i₁ (fun hp => hi2_ne (Subtype.ext (Prod.ext hp hfac)))) hx₁ hx₂
    · have ha₁ : (Tower.attach (S0.dec l₁).r₁ (S0.dec l₁).h₁).Admissible :=
        (S0.dec l₁).eq₁ ▸ (C1.T6 l₁).admissible
      exact Set.disjoint_left.mp (ha₁.2.2.2 hi1)
        (uniDual_03B1_dualCore_pre_sub_h1_int (C1.T6 l₁) (S0.dec l₁) i₁ i₂.1 hx₁)
        (uniDual_03B1_dualCore_pre_sub_h1_int (C1.T6 l₁) (S0.dec l₁) j₁ j₂.1 hx₂)
  · exact (p1bStep3_t6_baseCarrier_pairwise_disjoint C1.T6 hl).mono
      (cdxUltra3A_handleCore_base h₁) (cdxUltra3A_handleCore_base h₂)

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.cdxUltra3A_handleModel_sub_tower
#print axioms Poincare4DModern.Core.cdxUltra3A_handleCore_base
#print axioms Poincare4DModern.Core.cdxUltra3A_handleCore_chart
#print axioms Poincare4DModern.Core.cdxUltra3A_handleCore_compact
#print axioms Poincare4DModern.Core.cdxUltra3A_handleCore_disj
