import TwoCapSphereFamily
import TwoCapSphereContracts

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualTwoCapCompressionSphere
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open ActualIncomingJointCollar ActualRoundedCompressionProfiles ActualIncomingImmersedCap
open ActualPhaseLiftCompression ActualCompressionWholeImage

/-- Genuine joint-family theorem, explicitly closed over the intended ambient manifold. -/
theorem actual_two_cap_compression_joint_family : closedTwoCapFamilyTarget := by
  intro X _ _ _
  exact actual_two_cap_compression_family

/-- Entire joint continuity contract, including all numeric, source and genuine
joint family inputs, without a pre-proved jointCap or sphere premise. -/
theorem actual_two_cap_compression_joint_family_literal :
  ∀ (X : Type) [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    [IsManifold JFour ∞ X],
∀ (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    (R ε b : ℝ) (_hR : 0<R) (_hε : 0<ε) (_hεR : ε<R) (_hsmall : ε<1/4)
    (_hb : 0<b) (_hsrc : NativeImmersedCap.annulus R⊆c.source)
    (β : Circle) (θ ell : ℝ → ℝ) (_hθ : ContDiff ℝ ∞ θ) (_hell : ContDiff ℝ ∞ ell)
    (_hm : ∀ p : CellBoundary 3,|CompressionSphere.sh p|≤b →
      |‖ell (CompressionSphere.sh p) • CompressionSphere.sxy p‖-1|<ε/4)
    (A : Type) [TopologicalSpace A] (dl du : A → ℂ → X)
    (_hld : Continuous (fun p : A × ℂ=>dl p.1 p.2))
    (_hud : Continuous (fun p : A × ℂ=>du p.1 p.2))
    (_hcl : ∀ t z,|‖z‖-1|<ε → dl t z=c (z,(β:ℂ)))
    (_hcu : ∀ t z,|‖z‖-1|<ε → du t z=c (z,(β:ℂ))),
    Continuous (fun p : A × CellBoundary 3=>twoCapCompressionMap c (dl p.1) (du p.1) ε β θ ell p.2) := actual_two_cap_compression_joint_family

end Poincare4D.ActualTwoCapCompressionSphere
#print axioms Poincare4D.ActualTwoCapCompressionSphere.actual_two_cap_compression_joint_family
#print axioms Poincare4D.ActualTwoCapCompressionSphere.actual_two_cap_compression_joint_family_literal
