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

/-- Separate strengthening; the frozen original target/profile definition is
unchanged. Real clock shoulder bounds are retained from the actual old
profile choice because reserved-unit consumers need them. -/
def twoCapCompressionShoulderedTarget : Prop :=
∀ (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    (R ε : ℝ) (_hR : 0<R) (_hε : 0<ε) (_hεR : ε<R) (_hsmall : ε<1/4)
    (_hsrc : NativeImmersedCap.annulus R⊆c.source)
    (β : Circle) (δ : ℝ) (_hδ : 0<δ) (_hδπ : δ<Real.pi),
    ∃ a b : ℝ,fixedProfileFacts ε δ a b ∧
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
            c ((CompressionSphere.cylDir p:ℂ),(β:ℂ)*phase (phaseClock δ b (CompressionSphere.sh p))))

/-- Explicitly closed intended ambient context, including its genuine global
manifold hypothesis, independent of automatic section-variable inclusion. -/
def closedTwoCapSphereTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    [IsManifold JFour ∞ X], twoCapCompressionSphereTarget (X := X)

def closedTwoCapShoulderedTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    [IsManifold JFour ∞ X], twoCapCompressionShoulderedTarget (X := X)

def closedTwoCapFamilyTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    [IsManifold JFour ∞ X], twoCapCompressionFamilyTarget (X := X)

end Poincare4D.ActualTwoCapCompressionSphere
#print axioms Poincare4D.ActualTwoCapCompressionSphere.twoCapCompressionShoulderedTarget
#print axioms Poincare4D.ActualTwoCapCompressionSphere.closedTwoCapSphereTarget
#print axioms Poincare4D.ActualTwoCapCompressionSphere.closedTwoCapShoulderedTarget
#print axioms Poincare4D.ActualTwoCapCompressionSphere.closedTwoCapFamilyTarget
#check @Poincare4D.ActualTwoCapCompressionSphere.twoCapCompressionSphereTarget
#check @Poincare4D.ActualTwoCapCompressionSphere.twoCapCompressionFamilyTarget
