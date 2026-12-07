import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_P181S3_S1_03_SrawThinRoomsAndSlotSplit4D

/-!
# Pure post-graft environment fields

The Stage-3 axis curves are already in the child supports by tower
admissibility. The enlarged base-rest set therefore gives all the three
tower-only fields of the live handle environment independently of the
exterior meridian transport.
-/
set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section
namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff Topology Real BigOperators Classical
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

theorem cdxUltra3A_axisCircles_sub_h3 {T : Tower} (dec : SixLevelTowerDecomp T)
    (ha : T.Admissible) (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet) :
    (dec.r₃ i₁ i₂).surface.parametrization '' (dec.r₃ i₁ i₂).surface.sites.axisCircles ⊆
      ⋃ i₃ : (dec.r₃ i₁ i₂).Outlet, (dec.h₃ i₁ i₂ i₃).support := by
  have ha₁ : (Tower.attach dec.r₁ dec.h₁).Admissible := dec.eq₁ ▸ ha
  have ha₂ : (Tower.attach (dec.r₂ i₁) (dec.h₂ i₁)).Admissible := dec.eq₂ i₁ ▸ ha₁.sub i₁
  have ha₃ : (Tower.attach (dec.r₃ i₁ i₂) (dec.h₃ i₁ i₂)).Admissible := dec.eq₃ i₁ i₂ ▸ ha₂.sub i₂
  rintro _ ⟨s, hs, rfl⟩
  obtain ⟨p, hp, f, u, rfl⟩ := (dec.r₃ i₁ i₂).surface.sites.axisCircles_iff.mp hs
  let i₃ : (dec.r₃ i₁ i₂).Outlet := ⟨(⟨p, hp⟩, f), Or.inl rfl⟩
  refine mem_iUnion.mpr ⟨i₃, (dec.h₃ i₁ i₂ i₃).inlet_subset ?_⟩
  rw [(ha₃.entry i₃).framedCircle_image_eq, TowerStage.outletCircle,
    FramedCircle.image_eq_range_circle, (dec.r₃ i₁ i₂).surface.circle_outgoingBoundary]
  exact ⟨u, rfl⟩

variable {ε : ControlRadius}
  {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}

set_option maxHeartbeats 1200000 in
theorem cdxUltra3A_env_baseRest_fields
    {k : OG.κ} (T6 : P1BDirectRerootedSixLevel D H5.U k)
    (dec : SixLevelTowerDecomp T6.tower)
    (i₁ : dec.r₁.Outlet) (i₂ : (dec.r₂ i₁).Outlet)
    (hColL : Disjoint (Set.range T6.collar.collarMap ∪ T6.Φ '' T6.L)
      (T6.Φ '' (dec.h₁ i₁).support)) :
    (dec.r₃ i₁ i₂).surface.image ⊆ T6.W ∧
    (T6.baseCarrier \ T6.Φ '' (dec.r₃ i₁ i₂).surface.image ⊆
      uniDual_baseRest T6 dec i₁ i₂ ∪
        (T6.Φ '' (dec.h₂ i₁ (p1bStep3_dualStage2Outlet dec i₂)).support ∪
          T6.Φ '' (dec.r₂ i₁).surface.image)) ∧
    ((⋃ i₃ : (dec.r₃ i₁ i₂).Outlet, T6.Φ '' (dec.h₃ i₁ i₂ i₃).support) ∪
      T6.Φ '' ((dec.r₃ i₁ i₂).surface.parametrization '' (dec.r₃ i₁ i₂).surface.sites.axisCircles) ⊆
      uniDual_baseRest T6 dec i₁ i₂) := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 : (dec.r₃ i₁ i₂).surface.image ⊆ (dec.h₂ i₁ i₂).support :=
      (dec.r₃ i₁ i₂).body.trans (congrArg Tower.support (dec.eq₃ i₁ i₂) ▸ Tower.stage _)
    have h2 : (dec.h₂ i₁ i₂).support ⊆ (dec.h₁ i₁).support :=
      congrArg Tower.support (dec.eq₂ i₁) ▸ Tower.child_subset _ i₂
    have h3 : (dec.h₁ i₁).support ⊆ T6.tower.support :=
      congrArg Tower.support dec.eq₁ ▸ Tower.child_subset _ i₁
    exact ((h1.trans h2).trans h3).trans (subset_union_left.trans T6.base_sub)
  · rintro y ⟨hyB,hnr3⟩
    have hpart := (uniDual_baseRest_props T6 dec i₁ i₂ hColL).2.2.2 hyB
    rcases hpart with ((hR | hh) | hr2) | hr3
    · exact Or.inl hR
    · exact Or.inr (Or.inl hh)
    · exact Or.inr (Or.inr hr2)
    · exact (hnr3 hr3).elim
  · have hH3_sub : (⋃ i₃ : (dec.r₃ i₁ i₂).Outlet, T6.Φ '' (dec.h₃ i₁ i₂ i₃).support) ⊆
        uniDual_baseRest T6 dec i₁ i₂ := by
      refine iUnion_subset fun i₃ => ?_
      rintro _ ⟨x,hx,rfl⟩
      exact Or.inr ⟨x,Or.inr (mem_iUnion.mpr ⟨i₃,hx⟩),rfl⟩
    refine union_subset hH3_sub ?_
    have hAx := cdxUltra3A_axisCircles_sub_h3 dec T6.admissible i₁ i₂
    rintro _ ⟨x,hx,rfl⟩
    exact Or.inr ⟨x,Or.inr (hAx hx),rfl⟩

end Poincare4DModern.Core
#print axioms Poincare4DModern.Core.cdxUltra3A_axisCircles_sub_h3
#print axioms Poincare4DModern.Core.cdxUltra3A_env_baseRest_fields
