import InsertedIntegerMain
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualInsertedPrescribedInteger
open ActualTwistedWholePrescribedSection ActualNativeTwistFitting
open ActualWholeBoundaryInteger ActualIntegerFramingObstruction ActualWhitneyBoundaryFraming ActualWhitneyCircle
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


local notation "insInverse" => ActualGlobalBoundaryTwistInsertion.inverseSource
local notation "insSource" => ActualGlobalBoundaryTwistInsertion.sourceMap
local notation "insSupport" => ActualGlobalBoundaryTwistInsertion.sourceSupport
local notation "insReplacement" => ActualGlobalBoundaryTwistInsertion.replacement

/-- Literal expanded ORIGINAL-data consumer: no Target/output-record alias,
no map/germ/section/integer premise. All signed outputs share ONE old theta
and ONE fitting, and sigma has the exact original actualFrontierLift value. -/
theorem actual_inserted_prescribed_integer_raw_consumer
    (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (r s : ℝ) (O : Opens X)
    (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O)
    (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
    (a : NormalBall r) (b : NormalBall s)
    (A : TubeArcData O T Q S a b) (γL γR : ℝ→CellBoundary 3)
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (W : OpenWholeCollar O T Q S a b E) (F : C(Lens,X))
    (N : Set ActualBoundaryTwistStrip.Plane) (B : ProtectedGenericDisk W.collar F N)
    (e : Lens ≃ₜ ClosedDisk) (he : BoundaryComparison e)
    (hcompat : EndpointCompatibility E) (U : Set X) (hU : IsOpen U)
    (hc : A.arcs.leftExtension (1/2)∈U) :
    ∃ (theta : WholeBoundarySection B) (room : NativeRoom A E W F N B)
      (τ ε η : ℝ) (χ : ℝ→ℝ) (V D : Set ActualBoundaryTwistStrip.Plane)
      (beta : Bool→ℂ→X),
      (∀ p,theta.lift p=actualFrontierLift B theta.sign p) ∧
      1/4<τ ∧ τ<3/4 ∧ flatTime τ=1/4 ∧ 0<deriv flatTime τ ∧
      fittingData room U τ ε V ∧ nativeLaws room τ ε V ∧ originalGermLaws room τ ε V ∧
      (∀ sg,beta sg=ActualGlobalBoundaryTwistInsertion.replacement room τ ε η D sg) ∧
      ActualGlobalBoundaryTwistInsertion.insertionLaws room τ ε η χ V D beta ∧
      ∀ sg,∃ G : TwistGeometry room ε τ sg (beta sg),
        (∀ p : Frontier,(Submodule.Quotient.mk
          (tangentSpaceCast JFour (B.beta (frontierBase p)) (beta sg (frontierBase p))
            (theta.lift p)) : DiskNormalQuotient (beta sg) (frontierBase p))≠0) ∧
        Continuous (fun p : Frontier =>
          (⟨frontierBase p,Submodule.Quotient.mk
            (tangentSpaceCast JFour (B.beta (frontierBase p)) (beta sg (frontierBase p))
              (theta.lift p))⟩ : NormalTotal (beta sg) complexLens)) ∧
        ∃ sigma : ActualBoundarySection (beta sg) complexLens (sameSourceDiskHomeo e),
          (∀ u : Circle,sigma.value u=Submodule.Quotient.mk
            (tangentSpaceCast JFour (B.beta (frontierBase (circleFrontier e he u)))
              (beta sg (frontierBase (circleFrontier e he u)))
              (actualFrontierLift B theta.sign (circleFrontier e he u)))) ∧
          Nonempty (ActualIntegerFramingData (beta sg) G.smooth complexLens
            (sameSourceDiskHomeo e) sigma) := by
  obtain ⟨theta,room,τ,ε,η,χ,V,D,beta,hlit,h0,h1,ht,hp,hf,hn,hg,hbeta,hlaws,hdata⟩ :=
    actualInsertedPrescribedIntegerTarget_holds (B:=B) e he hcompat U hU hc
  refine ⟨theta,room,τ,ε,η,χ,V,D,beta,hlit,h0,h1,ht,hp,hf,hn,hg,hbeta,hlaws,?_⟩
  intro sg
  obtain ⟨J⟩ := hdata sg
  refine ⟨J.geometry,J.whole_nonzero,J.whole_continuous,J.sigma,?_,⟨J.integer⟩⟩
  intro u
  rw [J.sigma_value]
  unfold transportedLift
  rw [hlit]

end Poincare4D.ActualInsertedPrescribedInteger
