import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS1_17_HandlewiseGraftInput4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3A_RouteB_07C1_ResolveOutletsAndCollar4D
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxUltra3A_06_PreparedLifts4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Ambient kept-body clearance of the resolved negative outlet charts

All old retained Stages 1–5, all positive Stage-6 supports, and the
collar are avoided by the private ambient construction rooms. This is
distinct from the virtual source-domain guard.
-/
set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1600000
noncomputable section
namespace Poincare4DModern.Core
open Set Function Metric Topology Filter
open scoped ContDiff Manifold Topology Real BigOperators
open OAI OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open Poincare4DModern.DiffTop

section Body5

variable {T : Tower}

theorem cdxS1_routeBody5_eq (dec : SixLevelTowerDecomp T)
    (i : dec.r₁.Outlet) (o : (dec.r₂ i).Outlet) :
    routeB07C1_h2Body5 dec i o = cdxS1_h2Body5 dec i o := by
  ext x
  simp only [routeB07C1_h2Body5, cdxS1_h2Body5, mem_union, mem_iUnion]
  constructor
  · rintro (h | ⟨a,h | ⟨b,h⟩⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨a,h⟩)
    · exact Or.inr ⟨a,b,h⟩
  · rintro ((h | ⟨a,h⟩) | ⟨a,b,h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨a,Or.inl h⟩
    · exact Or.inr ⟨a,Or.inr ⟨b,h⟩⟩

theorem cdxS1_body5_nested (dec : SixLevelTowerDecomp T) :
    dec.body5Support =
      dec.r₁.support ∪ ⋃ i, ((dec.r₂ i).support ∪ ⋃ o, routeB07C1_h2Body5 dec i o) := by
  ext x
  simp only [SixLevelTowerDecomp.body5Support, routeB07C1_h2Body5, mem_union, mem_iUnion]
  constructor
  · rintro ((((h | ⟨i,h⟩) | ⟨i,o,h⟩) | ⟨i,o,a,h⟩) | ⟨i,o,a,b,h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨i,Or.inl h⟩
    · exact Or.inr ⟨i,Or.inr ⟨o,Or.inl h⟩⟩
    · exact Or.inr ⟨i,Or.inr ⟨o,Or.inr ⟨a,Or.inl h⟩⟩⟩
    · exact Or.inr ⟨i,Or.inr ⟨o,Or.inr ⟨a,Or.inr ⟨b,h⟩⟩⟩⟩
  · rintro (h | ⟨i,h | ⟨o,h | ⟨a,h | ⟨b,h⟩⟩⟩⟩)
    · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨i,h⟩)))
    · exact Or.inl (Or.inl (Or.inr ⟨i,o,h⟩))
    · exact Or.inl (Or.inr ⟨i,o,a,h⟩)
    · exact Or.inr ⟨i,o,a,b,h⟩

theorem cdxS1_routeBody5_sub_h2 (dec : SixLevelTowerDecomp T)
    (i : dec.r₁.Outlet) (o : (dec.r₂ i).Outlet) :
    routeB07C1_h2Body5 dec i o ⊆ (dec.h₂ i o).support := by
  refine union_subset (dec.eq₃ i o ▸ Tower.stage _) (iUnion_subset fun a => ?_)
  have h3 : (dec.h₃ i o a).support ⊆ (dec.h₂ i o).support :=
    dec.eq₃ i o ▸ Tower.child_subset _ a
  refine (union_subset (dec.eq₄ i o a ▸ Tower.stage _) (iUnion_subset fun b => ?_)).trans h3
  exact (dec.eq₅ i o a b ▸ Tower.stage _).trans (dec.eq₄ i o a ▸ Tower.child_subset _ b)

end Body5

section GlobalKeep

variable {ε : ControlRadius} {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}
  {OG : TwoScaleProp16_1Output P (p1bDeltaOut ε) (p1bEtaFill ε)}
  {D : P1BDirectPreparedData ε P OG} {H5 : P1BDirectHeight5GropeFamily D}
  {C1 : P1BDirectOneStoreyCappedTowerV2 D H5}
  {S0 : P1BStep3Stage0Data C1}

/-- The kept global 1--5 carrier splits into the base rest, the two
surviving root surfaces and the local negative 3--5 body. -/
theorem cdxS1_body5_ambient_split (k : OG.κ)
    (i : (S0.dec k).r₁.Outlet) (o : ((S0.dec k).r₂ i).Outlet) :
    (C1.T6 k).Φ '' (S0.dec k).body5Support ⊆
      uniDual_baseRest (C1.T6 k) (S0.dec k) i o ∪
      (C1.T6 k).Φ '' ((S0.dec k).r₂ i).surface.image ∪
      (C1.T6 k).Φ '' ((S0.dec k).r₃ i o).surface.image ∪
      (C1.T6 k).Φ '' routeB07C1_h2Body5 (S0.dec k) i (p1bStep3_dualStage2Outlet (S0.dec k) o) := by
  classical
  let T6 := C1.T6 k
  let dec := S0.dec k
  let d := p1bStep3_dualStage2Outlet dec o
  have hR1 : T6.Φ '' dec.r₁.support ⊆ uniDual_baseRest T6 dec i o := by
    apply Subset.trans (image_mono ?_) subset_union_right
    exact subset_union_left.trans (subset_union_left.trans subset_union_left)
  have hRest1 (j : dec.r₁.Outlet) (hj : j ≠ i) :
      T6.Φ '' (dec.h₁ j).support ⊆ uniDual_baseRest T6 dec i o := by
    apply Subset.trans (image_mono ?_) subset_union_right
    intro x hx
    exact Or.inl (Or.inl (Or.inr (mem_iUnion₂.mpr ⟨j,hj,hx⟩)))
  have hRest2 (p : (dec.r₂ i).Outlet) (hp : p ≠ o ∧ p ≠ d) :
      T6.Φ '' (dec.h₂ i p).support ⊆ uniDual_baseRest T6 dec i o := by
    apply Subset.trans (image_mono ?_) subset_union_right
    intro x hx
    exact Or.inl (Or.inr (mem_iUnion₂.mpr ⟨p,hp,hx⟩))
  have hRest3 (a : (dec.r₃ i o).Outlet) :
      T6.Φ '' (dec.h₃ i o a).support ⊆ uniDual_baseRest T6 dec i o := by
    apply Subset.trans (image_mono ?_) subset_union_right
    exact (subset_iUnion (fun a => (dec.h₃ i o a).support) a).trans subset_union_right
  change T6.Φ '' dec.body5Support ⊆ _
  rw [cdxS1_body5_nested]
  rintro _ ⟨x,hx,rfl⟩
  rcases hx with hr | hx
  · exact Or.inl (Or.inl (Or.inl (hR1 ⟨x,hr,rfl⟩)))
  · obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    by_cases he : j = i
    · subst j
      rcases hj with h2 | h2
      · exact Or.inl (Or.inl (Or.inr
          ⟨x,(dec.r₂ i).support_of_single_sheet (by decide) ▸ h2,rfl⟩))
      · obtain ⟨p,hp⟩ := mem_iUnion.mp h2
        by_cases hed : p = d
        · subst p
          exact Or.inr ⟨x,hp,rfl⟩
        · by_cases hep : p = o
          · subst p
            rcases hp with h3 | h45
            · exact Or.inl (Or.inr ⟨x,(dec.r₃ i o).support_of_single_sheet (by decide) ▸ h3,rfl⟩)
            · obtain ⟨a,ha⟩ := mem_iUnion.mp h45
              have h3 : x ∈ (dec.h₃ i o a).support := by
                rcases ha with h4 | h5
                · exact (dec.eq₄ i o a ▸ Tower.stage _) h4
                · obtain ⟨b,hb⟩ := mem_iUnion.mp h5
                  exact (dec.eq₄ i o a ▸ Tower.child_subset _ b) ((dec.eq₅ i o a b ▸ Tower.stage _) hb)
              exact Or.inl (Or.inl (Or.inl (hRest3 a ⟨x,h3,rfl⟩)))
          · exact Or.inl (Or.inl (Or.inl (hRest2 p ⟨hep,hed⟩
              ⟨x,cdxS1_routeBody5_sub_h2 dec i p hp,rfl⟩)))
    · have hsub : x ∈ (dec.h₁ j).support := by
        rcases hj with h2 | h2
        · exact (dec.eq₂ j ▸ Tower.stage _) h2
        · obtain ⟨p,hp⟩ := mem_iUnion.mp h2
          exact (dec.eq₂ j ▸ Tower.child_subset _ p) (cdxS1_routeBody5_sub_h2 dec j p hp)
      exact Or.inl (Or.inl (Or.inl (hRest1 j he ⟨x,hsub,rfl⟩)))

/-- Global ambient clearance follows from local clearances plus membership
in the Step-0 clean room. No model-domain separation is inferred here. -/
theorem cdxS1_ambient_keep_of_local (P0 : P1BStep3Prop181Step0Data C1 S0) (k : OG.κ)
    (i : (S0.dec k).r₁.Outlet) (o : ((S0.dec k).r₂ i).Outlet)
    {V : Set M} (hV : V ⊆ P0.U_clean k i)
    (hR : Disjoint V (uniDual_baseRest (C1.T6 k) (S0.dec k) i o))
    (h2 : Disjoint V ((C1.T6 k).Φ '' ((S0.dec k).r₂ i).surface.image))
    (h3 : Disjoint V ((C1.T6 k).Φ '' ((S0.dec k).r₃ i o).surface.image))
    (h345 : Disjoint V ((C1.T6 k).Φ '' routeB07C1_h2Body5 (S0.dec k) i
      (p1bStep3_dualStage2Outlet (S0.dec k) o))) :
    Disjoint V ((C1.T6 k).Φ '' (S0.K_keep k) ∪ range (C1.T6 k).collar.collarMap) := by
  have hb := (((hR.union_right h2).union_right h3).union_right h345).mono_right
    (cdxS1_body5_ambient_split (S0 := S0) k i o)
  have hCL := (P0.U_clean_disj_r1_L_col k i).mono_left (hV.trans subset_closure)
  have hL : Disjoint V ((C1.T6 k).Φ '' S0.L_min k) :=
    hCL.mono_right ((image_mono ((S0.L_min_sub k).trans subset_union_right)).trans subset_union_left)
  have hC : Disjoint V (range (C1.T6 k).collar.collarMap) :=
    hCL.mono_right subset_union_right
  have hP : Disjoint V ((C1.T6 k).Φ '' (⋃ j : {j : (S0.dec k).Stage5Idx // (S0.dec k).isPlus5 j = true},
      ((S0.dec k).stage6 j.1).support)) := by
    rw [image_iUnion]
    exact disjoint_iUnion_right.mpr fun j =>
      (P0.U_clean_disj_plus_stage6 k i j).mono_left (hV.trans subset_closure)
  unfold P1BStep3Stage0Data.K_keep
  rw [image_union,image_union]
  exact ((hb.union_right hL).union_right hP).union_right hC

end GlobalKeep
end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.cdxS1_routeBody5_eq
#print axioms Poincare4DModern.Core.cdxS1_body5_nested
#print axioms Poincare4DModern.Core.cdxS1_routeBody5_sub_h2
#print axioms Poincare4DModern.Core.cdxS1_body5_ambient_split
#print axioms Poincare4DModern.Core.cdxS1_ambient_keep_of_local
