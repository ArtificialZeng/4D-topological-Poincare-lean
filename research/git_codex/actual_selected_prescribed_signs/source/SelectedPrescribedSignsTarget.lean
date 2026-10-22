import SameHAdapter
import SameSignedSwap

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualSelectedPrescribedSigns
open ManifoldRelativeImmersion ActualDoublePointNormalForm ActualImmersionNormalFrame
open ActualImmersionSelfPairs ActualDoublePointPlumbing ActualFinitePlumbingRooms
open OriginalRawGenericWhitneyFilling ActualGlobalPlumbingCompatibility
open ActualPrescribedThickeningNextSpec ActualPrescribedPlumbingNextSpec
open ActualSameHNonlinearPlumbing ActualTriangularPlumbingIsotopy
open ActualOrientedPlumbingSigns

/-- Same original prescribed thickening and same caller-selected nonlinear
normalizations. Signs are computed, not chosen or assumed compatible. The
connected source and actual ambient orientation are explicit original data. -/
def selectedPrescribedSignsTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ→X) (hd : ContMDiff IPlane JFour ∞ d)
    (S : Set ℂ) [PreconnectedSpace S]
    (hi : ∀ z∈S,JFour.IsInteriorPoint (d z))
    (O : Set ℂ) (u : ∀ z:ℂ,TangentSpace JFour (d z))
    (hu : ContMDiffOn IPlane JFour.tangent ∞
      (fun z=>(⟨d z,u z⟩ : TangentBundle JFour X)) O)
    (Tn : PrescribedThickening d S O u) (P : IsolatedDoublePointPacket d S)
    (δ ρ:ℝ) (J : ∀ i:P.representatives,SameHPairNormalization Tn P i δ ρ)
    (oX : DifferentialGeometry.ManifoldOrientation JFour X 4) (i : P.representatives),
    0<normalDet (J i).left_jet.change * normalDet (J i).right_jet.change ∧
    reflection (J i).left_jet.change=reflection (J i).right_jet.change ∧
    ∀ a w:ℂ,(reflection (J i).left_jet.change w,reflection (J i).right_jet.change a)=
      KinkyPlumbing.signedSwap (decide (normalDet (J i).left_jet.change<0)) (a,w)

end Poincare4D.ActualSelectedPrescribedSigns
