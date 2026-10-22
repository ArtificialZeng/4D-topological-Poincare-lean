import IntegerSmoothGermTarget
import ActualSmoothBoundaryGerm

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace Metric Bundle
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualIntegerSmoothPrescribedBoundaryGerm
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


open ActualPrescribedFramingConsumerSpec ActualIntegerGlobalInsertionSpec

open ActualIntegerPrescribedSection ActualZeroFramingNextSpec

open ActualIntegerSmoothGermNextSpec ActualSmoothPrescribedBoundaryGerm
open ActualMiddleGermNextSpec ActualSmoothNormalTrivialization ActualSmoothNormalQuotientBundle
set_option linter.style.haveILetI false

/-- Internally derived integer facts only. This contains no smooth germ,
coordinate extension, winding, or successful homotopy. The original target
never accepts this structure as an extra hypothesis. -/
structure IntegerGermGeometry
    (B : ProtectedGenericDisk W.collar F N) (B' : InsertedDisk (X:=X))
    (theta : WholeBoundarySection B) (room : NativeRoom A E W F N B)
    (τ ε : ℝ) (m : ℤ) (U : Set X) (V : Set ActualBoundaryTwistStrip.Plane) where
  fitting : multiFittingLaws room U τ ε m V
  literal_old : LiteralTheta theta
  insertion : InsertionGeometry (B':=B') room τ ε m
  prescribed : IntegerPrescribedData B B' theta

variable {B : ProtectedGenericDisk W.collar F N} {B' : InsertedDisk (X:=X)}
  {theta : WholeBoundarySection B} {room : NativeRoom A E W F N B}
  {τ ε : ℝ} {m : ℤ} {U : Set X} {V : Set ActualBoundaryTwistStrip.Plane}

namespace IntegerGermGeometry
variable (G : IntegerGermGeometry B B' theta room τ ε m U V)
include G
theorem boundary_value (p : Frontier) : B'.beta (frontierBase p)=B.beta (frontierBase p) :=
  G.insertion.boundary_value p

theorem outside_germ (z : ℂ) (hz : z∈complexLens) (ho : z∉relativePatchInterior τ ε) :
    B'.beta =ᶠ[𝓝 z] B.beta :=
  G.insertion.outside_germ z hz ho

theorem new_quotient_continuous : Continuous (fun p : Frontier =>
    (⟨frontierBase p,Submodule.Quotient.mk (transportedPrescribedLift B B' theta p)⟩ :
      NormalTotal B'.beta complexLens)) := G.prescribed.whole_continuous

theorem new_quotient_nonzero (p : Frontier) :
    (Submodule.Quotient.mk (transportedPrescribedLift B B' theta p) :
      DiskNormalQuotient B'.beta (frontierBase p))≠0 := G.prescribed.whole_nonzero p
end IntegerGermGeometry

def insertedSigma (G : IntegerGermGeometry B B' theta room τ ε m U V)
    (e : Lens ≃ₜ ClosedDisk) (he : BoundaryComparison e) := integerInsertedSigma G.prescribed e he

theorem fitted_time_middle (G : IntegerGermGeometry B B' theta room τ ε m U V)
    (q : ClosedBoundaryTwistPatch.rectangle) :
    E.edges.F.width/2<time τ ε q.val ∧ time τ ε q.val<1-E.edges.F.width/2 := by
  obtain ⟨p,hp,he⟩ := (G.fitting.2.2.2.2.2 q.val q.property).2.2.2.1
  have hep : p=(ε*q.val.2,time τ ε q.val) := lowerRibbonSource.injective he
  have ht : p.2∈Ioo (E.edges.F.width/2) (1-E.edges.F.width/2) := hp.2
  simpa only [hep,mem_Ioo] using ht

theorem patchInterior_horizontal (G : IntegerGermGeometry B B' theta room τ ε m U V)
    (z : ℂ) (hz : z∈relativePatchInterior τ ε) :
    E.edges.F.width/2<(planeCoordinates z).1 ∧
      (planeCoordinates z).1<1-E.edges.F.width/2 := by
  rcases hz with ⟨q,hq,rfl⟩
  have hr : q∈ClosedBoundaryTwistPatch.rectangle :=
    ⟨⟨hq.1.le,hq.2.1.le⟩,⟨hq.2.2.1,hq.2.2.2.le⟩⟩
  exact fitted_time_middle G ⟨q,hr⟩

/-- Actual old/new disk equality on an OPEN ambient-source neighborhood of
BOTH retained corner segments on BOTH physical branches, including vertices. -/
theorem actual_corner_equality_room (G : IntegerGermGeometry B B' theta room τ ε m U V) :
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
/-- SAME G and theta: both incident corner branches restrict ONE original
smooth two-variable corner field, with the actual ambient base transport. -/
theorem prescribed_zero_anchor (G : IntegerGermGeometry B B' theta room τ ε m U V)
    (side : Bool) (t : unitInterval) (ht : (t:ℝ)≤endpointRoom E/8) :
    ∃ q : CornerRoom E,(q:ℝ)=(t:ℝ) ∧
      transportedPrescribedLift B B' theta (physicalEdge side t)=
        tangentSpaceCast JFour (E.edges.F.C₀.map (cornerAxis side q))
          (B'.beta (frontierBase (physicalEdge side t)))
          (originalZeroField E (cornerAxis side q)) := by
  obtain ⟨q,hq,hcurve⟩ := edgeCurve_zero_corner E theta.sign side t
    (by linarith [endpointRoom_pos E])
  refine ⟨q,hq,?_⟩
  unfold transportedPrescribedLift
  rw [G.literal_old]
  unfold actualFrontierLift
  cases side
  · rw [show physicalEdge false t=lowerFrontier t from rfl,frontierNativeCurve_lower,hcurve]
    rfl
  · rw [show physicalEdge true t=upperFrontier t from rfl,frontierNativeCurve_upper,hcurve]
    rfl

theorem prescribed_one_anchor (G : IntegerGermGeometry B B' theta room τ ε m U V)
    (side : Bool) (t : unitInterval) (ht : 1-endpointRoom E/8≤(t:ℝ)) :
    ∃ q : CornerRoom E,(q:ℝ)=1-(t:ℝ) ∧
      transportedPrescribedLift B B' theta (physicalEdge side t)=
        tangentSpaceCast JFour (E.edges.F.C₁.map (cornerAxis side q))
          (B'.beta (frontierBase (physicalEdge side t)))
          (originalOneField E (cornerAxis side q)) := by
  obtain ⟨q,hq,hcurve⟩ := edgeCurve_one_corner E theta.sign side t
    (by linarith [endpointRoom_pos E])
  refine ⟨q,hq,?_⟩
  unfold transportedPrescribedLift
  rw [G.literal_old]
  unfold actualFrontierLift
  cases side
  · rw [show physicalEdge false t=lowerFrontier t from rfl,frontierNativeCurve_lower,hcurve]
    rfl
  · rw [show physicalEdge true t=upperFrontier t from rfl,frontierNativeCurve_upper,hcurve]
    rfl

theorem prescribed_middle_anchor (G : IntegerGermGeometry B B' theta room τ ε m U V)
    (side : Bool) (t : unitInterval) (h0 : endpointRoom E≤(t:ℝ)) (h1 : (t:ℝ)≤1-endpointRoom E) :
    transportedPrescribedLift B B' theta (physicalEdge side t)=
      tangentSpaceCast JFour (edgeBase E side t)
        (B'.beta (frontierBase (physicalEdge side t))) (middleNative E theta.sign side t) := by
  unfold transportedPrescribedLift
  rw [G.literal_old]
  unfold actualFrontierLift
  cases side
  · rw [show physicalEdge false t=lowerFrontier t from rfl,frontierNativeCurve_lower,
      edgeCurve_middle E theta.sign false t h0 h1]
    rfl
  · rw [show physicalEdge true t=upperFrontier t from rfl,frontierNativeCurve_upper,
      edgeCurve_middle E theta.sign true t h0 h1]
    rfl
/-- Actual integer context constructed from the frozen original inputs and
its internally produced section. No Bool geometry is used or assumed. -/
def geometryOfRaw (B : ProtectedGenericDisk W.collar F N) (B' : InsertedDisk (X:=X))
    (theta : WholeBoundarySection B) (hlit : LiteralTheta theta)
    (room : NativeRoom A E W F N B) (U : Set X) (τ ε η : ℝ) (m : ℤ)
    (V D Vg : Set ActualBoundaryTwistStrip.Plane)
    (hf : multiFittingLaws room U τ ε m V)
    (hil : multiInsertionLaws room U τ ε η m V D Vg)
    (hbeta : B'.beta=multiReplacement room τ ε η D m) :
    IntegerGermGeometry B B' theta room τ ε m U V where
  fitting := hf
  literal_old := hlit
  insertion := insertionGeometry room hf hil hbeta
  prescribed := producedSection B B' theta hlit room U τ ε η m V D Vg hf hil hbeta

/-- First raw author checkpoint: the actual ambient equality room covers BOTH
original corner segments, independent of integer frequency. -/
theorem raw_integer_corner_equality_room
    (B : ProtectedGenericDisk W.collar F N) (B' : InsertedDisk (X:=X))
    (theta : WholeBoundarySection B) (hlit : LiteralTheta theta)
    (room : NativeRoom A E W F N B) (U : Set X) (τ ε η : ℝ) (m : ℤ)
    (V D Vg : Set ActualBoundaryTwistStrip.Plane)
    (hf : multiFittingLaws room U τ ε m V)
    (hil : multiInsertionLaws room U τ ε η m V D Vg)
    (hbeta : B'.beta=multiReplacement room τ ε η D m) :
    ∃ Ω : Set ℂ, IsOpen Ω ∧ EqOn B'.beta B.beta Ω ∧
      ∀ p : Frontier,p.val.1≤endpointRoom E/8 ∨ 1-endpointRoom E/8≤p.val.1 →
        (frontierBase p).val∈Ω :=
  actual_corner_equality_room (geometryOfRaw B B' theta hlit room U τ ε η m V D Vg hf hil hbeta)

end Poincare4D.ActualIntegerSmoothPrescribedBoundaryGerm
