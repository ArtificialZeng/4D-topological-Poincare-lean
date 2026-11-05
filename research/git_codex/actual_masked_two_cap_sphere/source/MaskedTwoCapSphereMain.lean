import MaskedTwoCapSphereCore
import MaskedTwoCapSphereLiteral

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualMaskedTwoCapSphere
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open OriginalRawGenericWhitneyFilling ActualGlobalPlumbingCompatibility
open ActualSameGMixedHitContinuation ActualOriginalMixedHitApplication
open ActualTwoCapCompressionSphere ActualIncomingJointCollar ActualRoundedCompressionProfiles
open ActualPhaseLiftCompression

theorem actual_masked_two_cap_sphere : maskedTwoCapSphereTarget :=
  maskedTwoCapSphereTarget_holds

/-- Complete closed-ambient literal, with every numeric profile fact,
ALL parameters, marks and genuine SAME-source time homotopies exposed. -/
theorem actual_masked_two_cap_sphere_literal :
∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap : ℂ → X) (_hc : ContMDiff IPlane JFour ∞ cap)
    (_hrank : ∀ z∈sourceDisk,Injective (mfderiv IPlane JFour cap z))
    (P : IsolatedDoublePointPacket cap sourceDisk)
    (G : CompatiblePlumbingData cap sourceDisk P)
    (χ : ℂ → ℝ) (_hχ : ContDiff ℝ ∞ χ)
    (_hχrange : ∀ z : ℂ,χ z∈Icc (0:ℝ) 1)
    (ao : ℝ) (_hao : 0<ao) (_hao1 : ao<1)
    (_hχsupport : tsupport χ⊆G.Omega \ protectedSource ao)
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    (R ε : ℝ) (_hR : 0<R) (_hε : 0<ε) (_hεR : ε<R)
    (_hsmall : ε<1/4) (_hεao : ε<ao/2)
    (_hsrc : NativeImmersedCap.annulus R⊆c.source)
    (β : Circle) (_hcol : ∀ z : ℂ,|‖z‖-1|<ε → cap z=c (z,(β:ℂ)))
    (δ : ℝ) (_hδ : 0<δ) (_hδπ : δ<Real.pi),
    ∃ a b : ℝ,(0<a ∧ a<b ∧ b<1/2 ∧
  ContDiff ℝ ∞ (phaseClock δ b) ∧ ContDiff ℝ ∞ (radialProfile a b) ∧
  (∀ h,0<radialProfile a b h) ∧
  (∀ h,h≤-b → phaseClock δ b h=δ) ∧
  (∀ h,b≤h → phaseClock δ b h=2*Real.pi-δ) ∧
  (∀ h,|h|<b → 0<deriv (phaseClock δ b) h) ∧
  (∀ h,b≤|h| → radialProfile a b h=2/Real.sqrt 3) ∧
  (∀ h,|h|≤a → radialProfile a b h=(Real.sqrt (1-h^2))⁻¹) ∧
  (∀ p : CellBoundary 3,|CompressionSphere.sh p|≤b →
    |‖radialProfile a b (CompressionSphere.sh p) • CompressionSphere.sxy p‖-1|<ε/4)) ∧
      phaseClock δ b (-a)<2*δ ∧ 2*Real.pi-2*δ<phaseClock δ b a ∧
      Continuous (fun q : ball (0:ℂ) G.rho × CellBoundary 3=>
        maskedTwoCapSphere c G χ ε β δ a b q.1.val q.2) ∧
      maskedTwoCapSphere c G χ ε β δ a b 0=
        twoLiftCompressionMap c cap ε β (phaseClock δ b) (radialProfile a b) ∧
      ∀ (v : ℂ),v∈ball (0:ℂ) G.rho →
        ContMDiff 𝓘(ℝ,EuclideanSpace ℝ (Fin 2)) JFour ∞
          (maskedTwoCapSphere c G χ ε β δ a b v) ∧
        (∀ p : CellBoundary 3,Injective (mfderiv 𝓘(ℝ,EuclideanSpace ℝ (Fin 2)) JFour
          (maskedTwoCapSphere c G χ ε β δ a b v) p)) ∧
        (∀ p : CellBoundary 3,CompressionSphere.sh p≤-b →
          maskedTwoCapSphere c G χ ε β δ a b v p=
            jointCap c (maskedParallel G χ v) ε β (δ,CompressionSphere.capCoord p)) ∧
        (∀ p : CellBoundary 3,b≤CompressionSphere.sh p →
          maskedTwoCapSphere c G χ ε β δ a b v p=
            jointCap c (maskedParallel G χ (-v)) ε β (-δ,CompressionSphere.capCoord p)) ∧
        (∀ p : CellBoundary 3,|CompressionSphere.sh p|≤a →
          maskedTwoCapSphere c G χ ε β δ a b v p=
            c ((CompressionSphere.cylDir p:ℂ),(β:ℂ)*phase (phaseClock δ b (CompressionSphere.sh p)))) ∧
        ∃ H : C(unitInterval × CellBoundary 3,X),
          (∀ p : CellBoundary 3,
            H (0,p)=twoLiftCompressionMap c cap ε β (phaseClock δ b) (radialProfile a b) p ∧
            H (1,p)=maskedTwoCapSphere c G χ ε β δ a b v p) ∧
          (∀ (t : unitInterval) (p : CellBoundary 3),
            H (t,p)=maskedTwoCapSphere c G χ ε β δ a b ((t:ℝ) • v) p) ∧
          ∀ (t : unitInterval) (p : CellBoundary 3),|CompressionSphere.sh p|≤a →
            H (t,p)=c ((CompressionSphere.cylDir p:ℂ),
              (β:ℂ)*phase (phaseClock δ b (CompressionSphere.sh p))) :=
  maskedTwoCapSphere_contract_iff.mp actual_masked_two_cap_sphere

end Poincare4D.ActualMaskedTwoCapSphere
#print axioms Poincare4D.ActualMaskedTwoCapSphere.actual_masked_two_cap_sphere
#print axioms Poincare4D.ActualMaskedTwoCapSphere.actual_masked_two_cap_sphere_literal
