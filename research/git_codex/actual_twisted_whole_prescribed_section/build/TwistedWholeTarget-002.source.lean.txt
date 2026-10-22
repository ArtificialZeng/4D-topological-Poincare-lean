import TwistedLowerMain
import WholeBoundarySectionFinal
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

/-- Literal inverse of the original scaled lower-ribbon source coordinates. -/
def inverseSource (ε τ : ℝ) (z : ℂ) : ActualBoundaryTwistStrip.Plane :=
  let p := lowerRibbonSource.symm (planeCoordinates z)
  ((p.2-1/2)/ε+τ,p.1/ε)

def physicalTime (ε τ u : ℝ) : ℝ := 1/2+ε*(u-τ)

def LiteralTheta (theta : WholeBoundarySection B) : Prop :=
  ∀ p,theta.lift p=actualFrontierLift B theta.sign p

/-- Only source positions and real middle/room bounds, no normal quotient premise. -/
def ChangedBottom (room : NativeRoom A E W F N B) (ε τ : ℝ) (p : Frontier) : Prop :=
  ∃ u : ℝ, u∈Icc (0:ℝ) 1 ∧ ∃ t : unitInterval,
    (t:ℝ)=physicalTime ε τ u ∧ endpointRoom E≤(t:ℝ) ∧ (t:ℝ)≤1-endpointRoom E ∧
    |physicalTime ε τ u-1/2|<room.delta ∧ p=lowerFrontier t ∧
    inverseSource ε τ (frontierBase p)=(u,0)

/-- Genuine map/germ intermediate, to be supplied by global twist insertion.
The two OPEN sets cover every original physical frontier point, including
corners; their formulas both hold on overlaps. The altered formula uses the
literal original source-coordinate change. No successful section is assumed. -/
structure TwistGeometry (room : NativeRoom A E W F N B) (ε τ : ℝ)
    (sg : Bool) (beta : ℂ→X) where
  smooth : ContMDiff IPlane JFour ∞ beta
  boundary_value : ∀ p : Frontier,beta (frontierBase p)=B.beta (frontierBase p)
  unchanged : Set ℂ
  changed : Set ℂ
  unchanged_open : IsOpen unchanged
  changed_open : IsOpen changed
  old_germ : EqOn beta B.beta unchanged
  patch_germ : EqOn beta
    (ActualTwistedPrescribedLowerSection.nativePatch room ε τ sg ∘ inverseSource ε τ) changed
  patch_source : ∀ z∈changed,inverseSource ε τ z∈patchSource room ε τ sg
  cover : ∀ p : Frontier,(frontierBase p:ℂ)∈unchanged ∨
    ((frontierBase p:ℂ)∈changed ∧ ChangedBottom room ε τ p)

def transportedLift (theta : WholeBoundarySection B) (beta : ℂ→X) (p : Frontier) :
    TangentSpace JFour (beta (frontierBase p)) :=
  tangentSpaceCast JFour (B.beta (frontierBase p)) (beta (frontierBase p)) (theta.lift p)

/-- Exact whole original frontier, with its SAME prescribed theta and sign. -/
def twistedWholePrescribedSectionTarget : Prop :=
  ∀ (room : NativeRoom A E W F N B) (ε τ : ℝ),0<ε →
  ∀ (theta : WholeBoundarySection B),LiteralTheta theta →
  ∀ (sg : Bool) (beta : ℂ→X),TwistGeometry room ε τ sg beta →
    (∀ p : Frontier,(Submodule.Quotient.mk (transportedLift theta beta p) :
      DiskNormalQuotient beta (frontierBase p))≠0) ∧
    Continuous (fun p : Frontier =>
      (⟨frontierBase p,Submodule.Quotient.mk (transportedLift theta beta p)⟩ :
        NormalTotal beta complexLens))
end Poincare4D.ActualTwistedWholePrescribedSection
