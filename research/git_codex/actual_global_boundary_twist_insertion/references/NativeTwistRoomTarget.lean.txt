import SameRichTarget
import LowerWhitneyFinal
import ActualTransverseCornerChart
import ClosedPatchTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualNativeTwistRoom
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney
open ManifoldRelativeImmersion ActualCollarImmersionBridge
open SameRichCollarGenericDisk ActualLowerWhitneyRepresentative CanonicalSphereArcNormal
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
abbrev Four := ActualBoundaryTwistStrip.Four
abbrev Plane := ℝ × ℝ
abbrev sphereModel := 𝓘(ℝ,E2)
abbrev sourceModel := 𝓘(ℝ,Four)
def center : Four := ![1/2,0,0,0]
def box (δ : ℝ) : Set Four := {q | |q 0-1/2|<δ ∧ |q 1|<δ ∧ |q 2|<δ ∧ |q 3|<δ}
/-- Literal normalized canonical variation, reused from the actual native normal producer. -/
def gammaStrip (γ : ℝ → CellBoundary 3) : Plane → CellBoundary 3 := sphereVariation γ

structure SphereRoom (γ : ℝ → CellBoundary 3) where
  delta : ℝ
  positive : 0<delta
  chart : OpenPartialHomeomorph Plane (CellBoundary 3)
  source_box : ∀ t v, |t-1/2|<delta → |v|<delta → (t,v)∈chart.source
  formula : EqOn chart (gammaStrip γ) chart.source
  smooth : ContMDiffOn planeModel sphereModel ∞ chart chart.source
  inverse_smooth : ContMDiffOn sphereModel planeModel ∞ chart.symm chart.target
  normal : (t : ℝ) → TangentSpace sphereModel (γ t)
  canonical : CanonicalSourceNormal γ normal
  axis : ∀ t, |t-1/2|<delta → chart (t,0)=γ t
  transverse : ∀ t, |t-1/2|<delta →
    ∃ h : chart (t,0)=γ t,
      h ▸ mfderiv planeModel sphereModel chart (t,0) (0,1)=normal t

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}

structure NativeRoom (A : TubeArcData O T Q S a b) {γL γR : ℝ → CellBoundary 3}
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (W : OpenWholeCollar O T Q S a b E) (F : C(Lens,X)) (N : Set Plane)
    (B : ProtectedGenericDisk W.collar F N) where
  sphere : SphereRoom γL
  delta : ℝ
  positive : 0<delta
  delta_sphere : delta ≤ sphere.delta
  chart : OpenPartialHomeomorph Four X
  source_box : box delta ⊆ chart.source
  center_source : center∈chart.source
  center_value : chart center=A.arcs.leftExtension (1/2)
  target_tube : chart.target⊆O
  smooth : ContMDiffOn sourceModel JFour ∞ chart chart.source
  inverse_smooth : ContMDiffOn JFour sourceModel ∞ chart.symm chart.target
  formula : ∀ q∈chart.source, (q 0,q 1)∈sphere.chart.source ∧
    ∃ z : NormalBall r,
      z.val=a.val+q 2 • E.edges.F.P.normal (q 0)+q 3 • normalQuarterTurn (E.edges.F.P.normal (q 0)) ∧
      chart q=(T (z,sphere.chart (q 0,q 1))).val
  baseline : ∀ t σ, |t-1/2|<delta → |σ|<delta →
    lowerRibbonSource (σ,t)∈interior B.K ∧
    lowerRibbonSource (σ,t)∈lowerRibbonSource '' edgeMiddleOpen E.edges.width E.edges.F.width ∧
    chart ![t,0,σ,0]=B.beta (planeCoordinates.symm (lowerRibbonSource (σ,t)))
  sheet : ∀ q∈chart.source,
    (chart q∈range (normalSlice O T a) ↔ q 2=0 ∧ q 3=0)
  sheet_values : ∀ t v, |t-1/2|<delta → |v|<delta →
    chart ![t,v,0,0]=normalSlice O T a (sphere.chart (t,v))
  canonical_lift : ∀ t, |t-1/2|<delta →
    ∃ h : chart ![t,0,0,0]=normalSlice O T a (γL t),
      h ▸ mfderiv sourceModel JFour chart ![t,0,0,0] ![0,1,0,0] =
        lowerNativeLift O T a γL sphere.normal t
  source_side : ∀ t σ, |t-1/2|<delta → 0≤σ → σ<delta → lowerRibbonSource (σ,t)∈lens
  source_interior : ∀ t σ, |t-1/2|<delta → 0<σ → σ<delta → lowerRibbonSource (σ,t)∈interior lens

def actualNativeTwistRoomTarget : Prop :=
  ∀ (A : TubeArcData O T Q S a b) (γL γR : ℝ → CellBoundary 3)
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (W : OpenWholeCollar O T Q S a b E) (F : C(Lens,X)) (N : Set Plane)
    (B : ProtectedGenericDisk W.collar F N), Nonempty (NativeRoom A E W F N B)

/-- First genuine geometric checkpoint, still on the SAME original selected curve. -/
def actualSphereRoomTarget : Prop :=
  ∀ (A : TubeArcData O T Q S a b) (γL γR : ℝ → CellBoundary 3)
    (_E : OpenTwoMatchedEdges O T Q S a b A γL γR), Nonempty (SphereRoom γL)
end Poincare4D.ActualNativeTwistRoom
