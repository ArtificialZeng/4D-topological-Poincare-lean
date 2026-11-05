import TwoCapSphereCore

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualTwoCapCompressionSphere
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open ActualIncomingJointCollar ActualRoundedCompressionProfiles ActualIncomingImmersedCap
open ActualPhaseLiftCompression ActualCompressionWholeImage

/-- Explicit intended ambient context is part of the closed public type. -/
theorem actual_two_cap_compression_sphere : closedTwoCapSphereTarget := by
  intro X _ _ _
  exact twoCapCompressionSphereTarget_holds

theorem actual_two_cap_compression_shouldered : closedTwoCapShoulderedTarget := by
  intro X _ _ _
  exact twoCapCompressionShoulderedTarget_holds

/-- Whole output literal, including the actual fixed numerical data and
ALL lower/upper cap inputs and native/spherical/cylindrical outputs. -/
theorem actual_two_cap_compression_sphere_literal :
  ∀ (X : Type) [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    [IsManifold JFour ∞ X],
∀ (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    (R ε : ℝ) (_hR : 0<R) (_hε : 0<ε) (_hεR : ε<R) (_hsmall : ε<1/4)
    (_hsrc : NativeImmersedCap.annulus R⊆c.source)
    (β : Circle) (δ : ℝ) (_hδ : 0<δ) (_hδπ : δ<Real.pi),
    ∃ a b : ℝ,(
0<a ∧ a<b ∧ b<1/2 ∧
  ContDiff ℝ ∞ (phaseClock δ b) ∧ ContDiff ℝ ∞ (radialProfile a b) ∧
  (∀ h,0<radialProfile a b h) ∧
  (∀ h,h≤-b → phaseClock δ b h=δ) ∧
  (∀ h,b≤h → phaseClock δ b h=2*Real.pi-δ) ∧
  (∀ h,|h|<b → 0<deriv (phaseClock δ b) h) ∧
  (∀ h,b≤|h| → radialProfile a b h=2/Real.sqrt 3) ∧
  (∀ h,|h|≤a → radialProfile a b h=(Real.sqrt (1-h^2))⁻¹) ∧
  (∀ p : CellBoundary 3,|CompressionSphere.sh p|≤b →
    |‖radialProfile a b (CompressionSphere.sh p) • CompressionSphere.sxy p‖-1|<ε/4)
) ∧
      ∀ (dl du : ℂ → X)
        (_hdl : ContMDiff IPlane JFour ∞ dl) (_hdu : ContMDiff IPlane JFour ∞ du)
        (_hrl : ∀ z∈closedBall (0:ℂ) 1,Injective (mfderiv IPlane JFour dl z))
        (_hru : ∀ z∈closedBall (0:ℂ) 1,Injective (mfderiv IPlane JFour du z))
        (_hcl : ∀ z : ℂ,|‖z‖-1|<ε → dl z=c (z,(β:ℂ)))
        (_hcu : ∀ z : ℂ,|‖z‖-1|<ε → du z=c (z,(β:ℂ))),
        ContMDiff 𝓘(ℝ,EuclideanSpace ℝ (Fin 2)) JFour ∞
          (twoCapCompressionMap c dl du ε β (phaseClock δ b) (radialProfile a b)) ∧
        (∀ p : CellBoundary 3,Injective (mfderiv 𝓘(ℝ,EuclideanSpace ℝ (Fin 2)) JFour
          (twoCapCompressionMap c dl du ε β (phaseClock δ b) (radialProfile a b)) p)) ∧
        (∀ p : CellBoundary 3,CompressionSphere.sh p≤-b →
          twoCapCompressionMap c dl du ε β (phaseClock δ b) (radialProfile a b) p=
            jointCap c dl ε β (δ,CompressionSphere.capCoord p)) ∧
        (∀ p : CellBoundary 3,b≤CompressionSphere.sh p →
          twoCapCompressionMap c dl du ε β (phaseClock δ b) (radialProfile a b) p=
            jointCap c du ε β (-δ,CompressionSphere.capCoord p)) ∧
        (∀ p : CellBoundary 3,|CompressionSphere.sh p|≤a →
          twoCapCompressionMap c dl du ε β (phaseClock δ b) (radialProfile a b) p=
            c ((CompressionSphere.cylDir p:ℂ),(β:ℂ)*phase (phaseClock δ b (CompressionSphere.sh p)))) := actual_two_cap_compression_sphere

theorem actual_two_cap_compression_shouldered_literal :
  ∀ (X : Type) [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    [IsManifold JFour ∞ X],
∀ (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    (R ε : ℝ) (_hR : 0<R) (_hε : 0<ε) (_hεR : ε<R) (_hsmall : ε<1/4)
    (_hsrc : NativeImmersedCap.annulus R⊆c.source)
    (β : Circle) (δ : ℝ) (_hδ : 0<δ) (_hδπ : δ<Real.pi),
    ∃ a b : ℝ,(
0<a ∧ a<b ∧ b<1/2 ∧
  ContDiff ℝ ∞ (phaseClock δ b) ∧ ContDiff ℝ ∞ (radialProfile a b) ∧
  (∀ h,0<radialProfile a b h) ∧
  (∀ h,h≤-b → phaseClock δ b h=δ) ∧
  (∀ h,b≤h → phaseClock δ b h=2*Real.pi-δ) ∧
  (∀ h,|h|<b → 0<deriv (phaseClock δ b) h) ∧
  (∀ h,b≤|h| → radialProfile a b h=2/Real.sqrt 3) ∧
  (∀ h,|h|≤a → radialProfile a b h=(Real.sqrt (1-h^2))⁻¹) ∧
  (∀ p : CellBoundary 3,|CompressionSphere.sh p|≤b →
    |‖radialProfile a b (CompressionSphere.sh p) • CompressionSphere.sxy p‖-1|<ε/4)
) ∧
      phaseClock δ b (-a)<2*δ ∧ 2*Real.pi-2*δ<phaseClock δ b a ∧
      ∀ (dl du : ℂ → X)
        (_hdl : ContMDiff IPlane JFour ∞ dl) (_hdu : ContMDiff IPlane JFour ∞ du)
        (_hrl : ∀ z∈closedBall (0:ℂ) 1,Injective (mfderiv IPlane JFour dl z))
        (_hru : ∀ z∈closedBall (0:ℂ) 1,Injective (mfderiv IPlane JFour du z))
        (_hcl : ∀ z : ℂ,|‖z‖-1|<ε → dl z=c (z,(β:ℂ)))
        (_hcu : ∀ z : ℂ,|‖z‖-1|<ε → du z=c (z,(β:ℂ))),
        ContMDiff 𝓘(ℝ,EuclideanSpace ℝ (Fin 2)) JFour ∞
          (twoCapCompressionMap c dl du ε β (phaseClock δ b) (radialProfile a b)) ∧
        (∀ p : CellBoundary 3,Injective (mfderiv 𝓘(ℝ,EuclideanSpace ℝ (Fin 2)) JFour
          (twoCapCompressionMap c dl du ε β (phaseClock δ b) (radialProfile a b)) p)) ∧
        (∀ p : CellBoundary 3,CompressionSphere.sh p≤-b →
          twoCapCompressionMap c dl du ε β (phaseClock δ b) (radialProfile a b) p=
            jointCap c dl ε β (δ,CompressionSphere.capCoord p)) ∧
        (∀ p : CellBoundary 3,b≤CompressionSphere.sh p →
          twoCapCompressionMap c dl du ε β (phaseClock δ b) (radialProfile a b) p=
            jointCap c du ε β (-δ,CompressionSphere.capCoord p)) ∧
        (∀ p : CellBoundary 3,|CompressionSphere.sh p|≤a →
          twoCapCompressionMap c dl du ε β (phaseClock δ b) (radialProfile a b) p=
            c ((CompressionSphere.cylDir p:ℂ),(β:ℂ)*phase (phaseClock δ b (CompressionSphere.sh p)))) := actual_two_cap_compression_shouldered

end Poincare4D.ActualTwoCapCompressionSphere
#print axioms Poincare4D.ActualTwoCapCompressionSphere.actual_two_cap_compression_sphere
#print axioms Poincare4D.ActualTwoCapCompressionSphere.actual_two_cap_compression_shouldered
#print axioms Poincare4D.ActualTwoCapCompressionSphere.actual_two_cap_compression_sphere_literal
#print axioms Poincare4D.ActualTwoCapCompressionSphere.actual_two_cap_compression_shouldered_literal
