import TwoLiftSmooth
import ControlledRounding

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

/-- SAME old spherical source, chart, clocks and cap-coordinate; the two
actual cap functions are independently replaceable. -/
def twoCapCompressionMap
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    (dl du : ℂ → X) (ε : ℝ) (β : Circle) (θ ell : ℝ → ℝ)
    (p : CellBoundary 3) : X :=
  if CompressionSphere.sh p ≤ 0 then roundedCompressionMap c dl ε β θ ell p
  else roundedCompressionMap c du ε β (fun h=>θ h-2*Real.pi) ell p

/-- Purely numerical already-established profiles; no successful sphere or
native rank is encoded here. Both functions are the SAME explicit old ones. -/
def fixedProfileFacts (ε δ a b : ℝ) : Prop :=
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

/-- Profile choices occur before ALL cap pairs. Actual joint/sphere smoothness
and sphere rank must be proved from each cap's old genuine inputs, not assumed. -/
def twoCapCompressionSphereTarget : Prop :=
  ∀ (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    (R ε : ℝ) (_hR : 0<R) (_hε : 0<ε) (_hεR : ε<R) (_hsmall : ε<1/4)
    (_hsrc : NativeImmersedCap.annulus R⊆c.source)
    (β : Circle) (δ : ℝ) (_hδ : 0<δ) (_hδπ : δ<Real.pi),
    ∃ a b : ℝ,fixedProfileFacts ε δ a b ∧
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

/-- Genuine joint continuity for later SAME-source cap homotopies. It is not
inferred from separate slice smoothness. The protected annulus is literal. -/
def twoCapCompressionFamilyTarget : Prop :=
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
    Continuous (fun p : A × CellBoundary 3=>twoCapCompressionMap c (dl p.1) (du p.1) ε β θ ell p.2)

end Poincare4D.ActualTwoCapCompressionSphere
#print axioms Poincare4D.ActualTwoCapCompressionSphere.twoCapCompressionSphereTarget
#print axioms Poincare4D.ActualTwoCapCompressionSphere.twoCapCompressionFamilyTarget
