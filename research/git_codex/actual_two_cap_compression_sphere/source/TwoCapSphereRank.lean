import TwoCapSphereTarget

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualTwoCapCompressionSphere
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open ActualIncomingJointCollar ActualRoundedCompressionProfiles ActualIncomingImmersedCap
open ActualPhaseLiftCompression ActualCompressionWholeImage

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold JFour ∞ X]

/-- SAME fixed old numerical profiles and ONE honest supplied cap. No successful
joint smoothness or branch rank is an input. Both phase lifts retain the SAME source. -/
def fixedProfileCapRankTarget : Prop :=
  ∀ (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    (R ε : ℝ) (_hR : 0<R) (_hε : 0<ε) (_hεR : ε<R) (_hsmall : ε<1/4)
    (_hsrc : NativeImmersedCap.annulus R⊆c.source)
    (β : Circle) (δ a b : ℝ) (_hδ : 0<δ) (_hδπ : δ<Real.pi)
    (_hprofiles : fixedProfileFacts ε δ a b)
    (d : ℂ → X) (_hd : ContMDiff IPlane JFour ∞ d)
    (_hrank : ∀ z∈closedBall (0:ℂ) 1,Injective (mfderiv IPlane JFour d z))
    (_hcol : ∀ z : ℂ,|‖z‖-1|<ε → d z=c (z,(β:ℂ))),
    ContMDiff ((𝓘(ℝ,ℝ)).prod IPlane) JFour ∞ (jointCap c d ε β) ∧
    (∀ p : CellBoundary 3,Injective (mfderiv 𝓘(ℝ,EuclideanSpace ℝ (Fin 2)) JFour
      (roundedCompressionMap c d ε β (phaseClock δ b) (radialProfile a b)) p)) ∧
    (∀ p : CellBoundary 3,Injective (mfderiv 𝓘(ℝ,EuclideanSpace ℝ (Fin 2)) JFour
      (roundedCompressionMap c d ε β (fun h=>phaseClock δ b h-2*Real.pi)
        (radialProfile a b)) p))

end Poincare4D.ActualTwoCapCompressionSphere
#print axioms Poincare4D.ActualTwoCapCompressionSphere.fixedProfileCapRankTarget
