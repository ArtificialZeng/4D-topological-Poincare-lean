import SameHPlumbingMain

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualSameHNonlinearPlumbing
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualDoublePointNormalForm ActualImmersionNormalFrame ActualImmersionSelfPairs
open ActualImmersedNormalThickening ActualDoublePointPlumbing
open ActualFinitePlumbingRooms OriginalRawGenericWhitneyFilling
open ActualGlobalPlumbingCompatibility ActualPrescribedThickeningNextSpec

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {d : ℂ→X} {S O : Set ℂ} {u : ∀ z:ℂ,TangentSpace JFour (d z)}

open ActualPrescribedPlumbingNextSpec ActualEmbeddedNormalNeighborhood
set_option linter.style.haveILetI false

/-- Literal expanded unchanged original raw telescope/output. -/
theorem same_h_prescribed_finite_plumbing_expanded_raw_consumer :
∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ→X) (_hd : ContMDiff IPlane JFour ∞ d)
    (S : Set ℂ) (_hS : IsCompact S) (_hi : ∀ z∈S,JFour.IsInteriorPoint (d z))
    (O : Set ℂ) (u : ∀ z:ℂ,TangentSpace JFour (d z))
    (_hu : ContMDiffOn IPlane JFour.tangent ∞
      (fun z=>(⟨d z,u z⟩ : TangentBundle JFour X)) O)
    (Tn : PrescribedThickening d S O u) (P : IsolatedDoublePointPacket d S)
    (_hcenters : ∀ i:P.representatives,i.val.val.1∈interior S ∧ i.val.val.2∈interior S),
    ∃ δ ρ : ℝ,0<δ ∧ 0<ρ ∧ ρ<Tn.radius ∧
      (∀ i:P.representatives,sourceClosedBall i.val.val.1 δ⊆interior S ∧
        sourceClosedBall i.val.val.2 δ⊆interior S) ∧
      ∀ i:P.representatives,Nonempty (SameHPairNormalization Tn P i δ ρ) := sameHPrescribedFinitePlumbingTarget_holds

/-- Exact per-pair field exposure from the actual raw SAME-H producer.
The partial maps, open source/target sets and collision equivalence are outputs. -/
theorem same_h_actual_pair_fields_consumer
    (hd : ContMDiff IPlane JFour ∞ d)
    (hi : ∀ z∈S,JFour.IsInteriorPoint (d z))
    (hu : ContMDiffOn IPlane JFour.tangent ∞ (fun z=>(⟨d z,u z⟩ : TangentBundle JFour X)) O)
    (Tn : PrescribedThickening d S O u) (P : IsolatedDoublePointPacket d S)
    (i : P.representatives) (hxi : i.val.val.1∈interior S) (hyi : i.val.val.2∈interior S) :
    ∃ b:ℝ,0<b ∧ ∃ J : SameHPairNormalization Tn P i b b,
      IsOpen J.left.source ∧ IsOpen J.left.target ∧ IsOpen J.right.source ∧ IsOpen J.right.target ∧
      (ball (0:ℂ) b ×ˢ ball (0:ℂ) b⊆J.left.source) ∧
      (ball (0:ℂ) b ×ˢ ball (0:ℂ) b⊆J.right.source) ∧
      (∀ a∈ball (0:ℂ) b,J.left (a,0)=(a,0)) ∧
      (∀ a∈ball (0:ℂ) b,J.right (a,0)=(a,0)) ∧
      fderiv ℝ J.left (0,0)=ContinuousLinearMap.id ℝ Ambient ∧
      fderiv ℝ J.right (0,0)=ContinuousLinearMap.id ℝ Ambient ∧
      (∀ p∈J.left.source,
        i.val.val.1+(J.left p).1∈Tn.omega∩interior S ∧ (J.left p).2∈ball (0:ℂ) Tn.radius) ∧
      (∀ p∈J.right.source,
        i.val.val.2+(J.right p).1∈Tn.omega∩interior S ∧ (J.right p).2∈ball (0:ℂ) Tn.radius) ∧
      MapsTo J.left_jet.change.Lambda J.left.source (P.normal_form i).chart.target ∧
      MapsTo (fun p=>((J.right_jet.change.Lambda p).2,(J.right_jet.change.Lambda p).1))
        J.right.source (P.normal_form i).chart.target ∧
      (∀ p∈J.left.source,centeredH Tn.H i.val.val.1 (J.left p)=H0 (P.normal_form i) (J.left_jet.change.Lambda p)) ∧
      (∀ p∈J.right.source,centeredH Tn.H i.val.val.2 (J.right p)=H1 (P.normal_form i) (J.right_jet.change.Lambda p)) ∧
      IsOpenEmbedding (fun p:J.left.target=>centeredH Tn.H i.val.val.1 p.val) ∧
      IsOpenEmbedding (fun p:J.right.target=>centeredH Tn.H i.val.val.2 p.val) ∧
      ∀ p∈J.left.target,∀ q∈J.right.target,
        (centeredH Tn.H i.val.val.1 p=centeredH Tn.H i.val.val.2 q ↔
          plumbingTransition J.left_jet.change J.right_jet.change (J.left.symm p)∈J.right.source ∧
          q=conjugatedTransition J.left J.right J.left_jet.change J.right_jet.change p) := by
  obtain ⟨b,hb,⟨J⟩⟩ := same_h_pair_room hd hi hu Tn P i hxi hyi
  exact ⟨b,hb,J,J.left.open_source,J.left.open_target,J.right.open_source,J.right.open_target,
    J.left_domain,J.right_domain,J.left_axis,J.right_axis,J.left_center_jet,J.right_center_jet,
    J.left_room,J.right_room,J.left_chart,J.right_chart,J.left_matches,J.right_matches,
    J.left_open_embedding,J.right_open_embedding,J.actual_collision⟩

end Poincare4D.ActualSameHNonlinearPlumbing
