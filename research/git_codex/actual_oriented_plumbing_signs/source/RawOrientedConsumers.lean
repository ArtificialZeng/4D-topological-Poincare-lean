import OrientedSupported
noncomputable section
set_option autoImplicit false
open Set Function
open scoped ContDiff Manifold
namespace Poincare4D.ActualOrientedPlumbingSigns
open ActualGlobalPlumbingCompatibility ActualTriangularPlumbingIsotopy ActualSupportedPlumbingIsotopy
open ManifoldRelativeImmersion ActualImmersionSelfPairs OriginalRawGenericWhitneyFilling
open ActualDoublePointPlumbing

theorem rawActualOrientedSignsConsumer :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (S : Set ℂ) [ContractibleSpace S]
    (P : IsolatedDoublePointPacket d S)
    (G : CompatiblePlumbingData d S P)
    (oX : DifferentialGeometry.ManifoldOrientation JFour X 4),
    ∀ i : P.representatives,
      0 < normalDet (G.jets.left i).change * normalDet (G.jets.right i).change := actualOrientedPlumbingSignsTarget_holds

theorem rawOrientedSupportedConsumer :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (S : Set ℂ) [ContractibleSpace S]
    (P : IsolatedDoublePointPacket d S) (G : CompatiblePlumbingData d S P)
    (oX : DifferentialGeometry.ManifoldOrientation JFour X 4),
  ∃ ε > 0, ∀ i : P.representatives,
    ∃ NL : SourceNormalization (G.jets.left i).change
      (Metric.ball (0:ℂ) G.delta ×ˢ Metric.ball (0:ℂ) G.rho) ε,
    ∃ NR : SourceNormalization (G.jets.right i).change
      (Metric.ball (0:ℂ) G.delta ×ˢ Metric.ball (0:ℂ) G.rho) ε,
    (∀ t ∈ Icc (0:ℝ) 1, ∀ p ∈ NL.V,
      G.H (i.val.val.1 + (NL.Psi t p).1,(NL.Psi t p).2) =
        H0 (P.normal_form i) (triangularPath (G.jets.left i).change t p)) ∧
    (∀ t ∈ Icc (0:ℝ) 1, ∀ p ∈ NR.V,
      G.H (i.val.val.2 + (NR.Psi t p).1,(NR.Psi t p).2) =
        H1 (P.normal_form i) (triangularPath (G.jets.right i).change t p)) ∧
    (∀ p ∈ ActualSupportedPlumbingIsotopy.closedPolydisk ε,
      G.H (i.val.val.1 + (NL.Psi 1 p).1,(NL.Psi 1 p).2) =
        H0 (P.normal_form i) (p.1,KinkyPlumbing.planeTwist
          (decide (normalDet (G.jets.left i).change < 0)) p.2)) ∧
    (∀ p ∈ ActualSupportedPlumbingIsotopy.closedPolydisk ε,
      G.H (i.val.val.2 + (NR.Psi 1 p).1,(NR.Psi 1 p).2) =
        H1 (P.normal_form i) (p.1,KinkyPlumbing.planeTwist
          (decide (normalDet (G.jets.left i).change < 0)) p.2)) ∧
    (∀ u w : ℂ, (reflection (G.jets.left i).change w,reflection (G.jets.right i).change u) =
      KinkyPlumbing.signedSwap (decide (normalDet (G.jets.left i).change < 0)) (u,w)) := actualOrientedSupportedTarget_holds

end Poincare4D.ActualOrientedPlumbingSigns
