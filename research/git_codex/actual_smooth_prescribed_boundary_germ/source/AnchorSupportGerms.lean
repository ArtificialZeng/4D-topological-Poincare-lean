import OriginalCornerFields
import PhysicalSourceGeometry

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric Bundle
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualSmoothPrescribedBoundaryGerm
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney ActualCornerCollarGerms
open ActualLowerWhitneyRepresentative ActualZeroCornerLowerDeterminant
open ActualZeroCornerSignConstancy ActualOneCornerLowerCoefficient
open ActualImmersionSelfPairs ManifoldRelativeImmersion ActualImmersionNormalFrame ActualNormalQuotientBundle
open SameRichCollarGenericDisk ActualCollarImmersionBridge ActualTransverseSphereCornerChart
open PrescribedCornerNormalFrame PrescribedLocalCornerPatch
open ActualWholeWhitneyBoundarySection ActualIntegerFramingObstruction
open ActualWhitneyBoundaryFraming ActualWhitneyBoundaryExtension ActualWhitneyCircle
open ActualWholeBoundaryInteger ActualNativeTwistRoom ActualNativeTwistFitting
open ActualFramingCoordinateNaturality
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
variable {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}
  {E : OpenTwoMatchedEdges O T Q S a b A γL γR}


variable {W : OpenWholeCollar O T Q S a b E} {F : C(Lens,X)} {N : Set WholeWhitneyCollar.Plane}


open ActualPrescribedFramingConsumerSpec


open ActualZeroFramingNextSpec

variable {B : ProtectedGenericDisk W.collar F N} {B' : InsertedDisk (X:=X)}
  {theta : WholeBoundarySection B} {room : NativeRoom A E W F N B}
  {τ ε : ℝ} {sg : Bool} {U : Set X} {V : Set ActualBoundaryTwistStrip.Plane}

theorem fitted_time_middle (G : RelativeTwistGeometry B B' theta room τ ε sg U V)
    (q : ClosedBoundaryTwistPatch.rectangle) :
    E.edges.F.width/2<time τ ε q.val ∧ time τ ε q.val<1-E.edges.F.width/2 := by
  obtain ⟨p,hp,he⟩ := (G.fitting.2.2.2.2.2.2 q.val q.property).2.2.2.1
  have hep : p=(ε*q.val.2,time τ ε q.val) := lowerRibbonSource.injective he
  have ht : p.2∈Ioo (E.edges.F.width/2) (1-E.edges.F.width/2) := hp.2
  simpa only [hep,mem_Ioo] using ht

theorem patchInterior_horizontal (G : RelativeTwistGeometry B B' theta room τ ε sg U V)
    (z : ℂ) (hz : z∈relativePatchInterior τ ε) :
    E.edges.F.width/2<(planeCoordinates z).1 ∧
      (planeCoordinates z).1<1-E.edges.F.width/2 := by
  rcases hz with ⟨q,hq,rfl⟩
  have hr : q∈ClosedBoundaryTwistPatch.rectangle :=
    ⟨⟨hq.1.le,hq.2.1.le⟩,⟨hq.2.2.1,hq.2.2.2.le⟩⟩
  exact fitted_time_middle G ⟨q,hr⟩

/-- Actual old/new disk equality on an OPEN ambient-source neighborhood of
BOTH retained corner segments on BOTH physical branches, including vertices. -/
theorem actual_corner_equality_room (G : RelativeTwistGeometry B B' theta room τ ε sg U V) :
    ∃ Ω : Set ℂ, IsOpen Ω ∧ EqOn B'.beta B.beta Ω ∧
      ∀ p : Frontier,p.val.1≤endpointRoom E/8 ∨ 1-endpointRoom E/8≤p.val.1 →
        (frontierBase p).val∈Ω := by
  refine ⟨interior {z | B'.beta z=B.beta z},isOpen_interior,?_,?_⟩
  · intro z hz
    have he : z∈{y | B'.beta y=B.beta y} := interior_subset hz
    exact he
  · intro p hp
    apply mem_interior_iff_mem_nhds.mpr
    apply G.outside_germ _ (frontierBase p).property
    intro hi
    have hx := patchInterior_horizontal G _ hi
    change E.edges.F.width/2<p.val.1 ∧ p.val.1<1-E.edges.F.width/2 at hx
    have he : endpointRoom E<E.edges.F.width/8 := endpointRoom_lt_eighth E
    rcases hp with hp|hp <;> linarith [E.edges.F.width_pos]
end Poincare4D.ActualSmoothPrescribedBoundaryGerm
