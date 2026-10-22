import TwistedWholeMain
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualTwistedWholePrescribedSection
open ActualWholeWhitneyBoundarySection ActualImmersionNormalFrame ActualNormalQuotientBundle
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney
open ManifoldRelativeImmersion ActualCollarImmersionBridge
open SameRichCollarGenericDisk ActualLowerWhitneyRepresentative CanonicalSphereArcNormal
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch ActualNativeTwistRoom
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
variable {A : TubeArcData O T Q S a b} {γL γR : ℝ→CellBoundary 3}
  {E : OpenTwoMatchedEdges O T Q S a b A γL γR}
  {W : OpenWholeCollar O T Q S a b E} {F : C(Lens,X)} {N : Set (ℝ×ℝ)}
  {B : ProtectedGenericDisk W.collar F N}


open ActualTwistedPrescribedLowerSection

/-- Literal expanded geometric-input consumer: neither the raw Target alias
nor TwistGeometry hides any normal-section or cover assumption. -/
theorem twisted_whole_expanded_consumer
    (room : NativeRoom A E W F N B) (ε τ : ℝ) (hε : 0<ε)
    (theta : WholeBoundarySection B)
    (hlit : ∀ p,theta.lift p=actualFrontierLift B theta.sign p)
    (sg : Bool) (beta : ℂ→X)
    (hsmooth : ContMDiff IPlane JFour ∞ beta)
    (hboundary : ∀ p : Frontier,beta (frontierBase p)=B.beta (frontierBase p))
    (U V : Set ℂ) (hU : IsOpen U) (hV : IsOpen V)
    (hold : EqOn beta B.beta U)
    (hpatch : EqOn beta
      (ActualTwistedPrescribedLowerSection.nativePatch room ε τ sg ∘ inverseSource ε τ) V)
    (hsource : ∀ z∈V,inverseSource ε τ z∈patchSource room ε τ sg)
    (hcover : ∀ p : Frontier,(frontierBase p:ℂ)∈U ∨
      ((frontierBase p:ℂ)∈V ∧ ∃ u : ℝ,u∈Icc (0:ℝ) 1 ∧ ∃ t : unitInterval,
        (t:ℝ)=1/2+ε*(u-τ) ∧ endpointRoom E≤(t:ℝ) ∧ (t:ℝ)≤1-endpointRoom E ∧
        |(1/2+ε*(u-τ))-1/2|<room.delta ∧ p=lowerFrontier t ∧
        inverseSource ε τ (frontierBase p)=(u,0))) :
    (∀ p : Frontier,(Submodule.Quotient.mk
      (tangentSpaceCast JFour (B.beta (frontierBase p)) (beta (frontierBase p))
        (theta.lift p)) : DiskNormalQuotient beta (frontierBase p))≠0) ∧
    Continuous (fun p : Frontier =>
      (⟨frontierBase p,Submodule.Quotient.mk
        (tangentSpaceCast JFour (B.beta (frontierBase p)) (beta (frontierBase p))
          (theta.lift p))⟩ : NormalTotal beta complexLens)) := by
  exact twistedWholePrescribedSectionTarget_holds room ε τ hε theta hlit sg beta
    ⟨hsmooth,hboundary,U,V,hU,hV,hold,hpatch,hsource,hcover⟩

/-- SAME canonical old theta chosen once, before the two signed insertions.
The map/germs remain explicit geometric intermediates, not framing inputs. -/
theorem canonical_whole_both_signs_consumer (hcompat : EndpointCompatibility E) :
    ∃ theta : WholeBoundarySection B,LiteralTheta theta ∧
      ∀ (room : NativeRoom A E W F N B) (ε τ : ℝ),0<ε →
        ∀ (sg : Bool) (beta : ℂ→X),TwistGeometry room ε τ sg beta →
          (∀ p : Frontier,(Submodule.Quotient.mk (transportedLift theta beta p) :
            DiskNormalQuotient beta (frontierBase p))≠0) ∧
          Continuous (fun p : Frontier =>
            (⟨frontierBase p,Submodule.Quotient.mk (transportedLift theta beta p)⟩ :
              NormalTotal beta complexLens)) := by
  obtain ⟨theta,hlit⟩ := canonical_literal_theta (B:=B) hcompat
  exact ⟨theta,hlit,fun room ε τ hε sg beta G =>
    twistedWholePrescribedSectionTarget_holds room ε τ hε theta hlit sg beta G⟩

end Poincare4D.ActualTwistedWholePrescribedSection
