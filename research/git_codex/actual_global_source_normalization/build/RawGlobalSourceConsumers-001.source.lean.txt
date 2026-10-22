import OrientedGlobalConsumer
noncomputable section
set_option autoImplicit false
open Set Function
open scoped ContDiff Manifold
namespace Poincare4D.ActualGlobalSourceNormalization
open ActualGlobalPlumbingCompatibility ActualGlobalPlumbingPasting ActualSupportedPlumbingIsotopy
open ActualTriangularPlumbingIsotopy ManifoldRelativeImmersion OriginalRawGenericWhitneyFilling
open ActualDoublePointPlumbing

theorem rawGlobalSourceNormalizationConsumer :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (S : Set ℂ) (P : IsolatedDoublePointPacket d S)
    (G : CompatiblePlumbingData d S P),
    ∃ ε > 0, ∃ N : ∀ k : BranchLabel P,
      SourceNormalization (branchChange G k) (originalRoom G) ε,
      Nonempty (GlobalNormalization G ε N) := actualGlobalSourceNormalizationTarget_holds

theorem rawOrientedGlobalSourceConsumer :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (S : Set ℂ) [ContractibleSpace S]
    (P : IsolatedDoublePointPacket d S) (G : CompatiblePlumbingData d S P)
    (oX : DifferentialGeometry.ManifoldOrientation JFour X 4),
    ∃ ε > 0, ∃ N : ∀ k : BranchLabel P,
      SourceNormalization (branchChange G k) (originalRoom G) ε,
      ∃ Z : GlobalNormalization G ε N,
      (∀ i : P.representatives, ∀ p ∈ ActualSupportedPlumbingIsotopy.closedPolydisk ε,
        movedMap G Z.K 1 (i.val.val.1+p.1,p.2) =
          H0 (P.normal_form i) (p.1,KinkyPlumbing.planeTwist
            (decide (normalDet (G.jets.left i).change < 0)) p.2)) ∧
      (∀ i : P.representatives, ∀ p ∈ ActualSupportedPlumbingIsotopy.closedPolydisk ε,
        movedMap G Z.K 1 (i.val.val.2+p.1,p.2) =
          H1 (P.normal_form i) (p.1,KinkyPlumbing.planeTwist
            (decide (normalDet (G.jets.left i).change < 0)) p.2)) ∧
      (∀ i : P.representatives, ∀ u w : ℂ,
        (reflection (G.jets.left i).change w,reflection (G.jets.right i).change u) =
          KinkyPlumbing.signedSwap (decide (normalDet (G.jets.left i).change < 0)) (u,w)) := actualOrientedGlobalSourceNormalizationTarget_holds

end Poincare4D.ActualGlobalSourceNormalization
