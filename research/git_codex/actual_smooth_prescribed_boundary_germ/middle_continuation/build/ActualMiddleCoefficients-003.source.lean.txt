import CurveNativeCoefficients
import ActualMiddleSmooth

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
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

open ActualZeroFramingNextSpec ActualSmoothPrescribedBoundaryGerm
open ActualSmoothNormalTrivialization

open ActualMiddleGermNextSpec

theorem edgeSource_physical (side : Bool) (t : unitInterval) :
    edgeSource side t = (frontierBase (physicalEdge side t) : ℂ) := by
  cases side <;> rfl

theorem edgeSource_smooth (side : Bool) : ContMDiff 𝓘(ℝ,ℝ) IPlane ∞ (edgeSource side) := by
  have h : ContDiff ℝ ∞ (fun t : ℝ => if side then (t,t*(1-t)) else (t,0)) := by
    cases side <;> dsimp <;> fun_prop
  exact planeCoordinates.symm.contDiff.contMDiff.comp h.contMDiff

variable {B : ProtectedGenericDisk W.collar F N} {B' : InsertedDisk (X:=X)}
  {theta : WholeBoundarySection B} {room : NativeRoom A E W F N B}
  {τ ε : ℝ} {sg : Bool} {U : Set X} {V : Set ActualBoundaryTwistStrip.Plane}
variable (G : RelativeTwistGeometry B B' theta room τ ε sg U V)
  {e : Lens ≃ₜ ClosedDisk} {he : BoundaryComparison e}
  (D' : ActualIntegerFramingData B'.beta B'.smooth complexLens
    (sameSourceDiskHomeo e) (insertedSigma G e he))

include G in
theorem inserted_edge_base (side : Bool) (t : unitInterval) :
    B'.beta (edgeSource side t)=edgeBase E side t := by
  rw [edgeSource_physical, G.boundary_value]
  cases side
  · exact beta_edge_value B false t
  · exact beta_edge_value B true t

/-- The SAME supplied D' reader is smooth along each real physical edge.
Only actual edge base equality is used to identify the native tangent curve. -/
theorem middleCurveCoefficient_smooth (side : Bool) :
    ContMDiffOn 𝓘(ℝ,ℝ) IPlane ∞
      (middleCurveCoefficient E B'.beta B'.smooth D'.coordinates theta.sign side)
      (Ioo (0:ℝ) 1) := by
  let J : Opens ℝ := ⟨Ioo 0 1,isOpen_Ioo⟩
  letI : ChartedSpace ℝ (J : Set ℝ) := inferInstanceAs (ChartedSpace ℝ J)
  let Ω := D'.coordinates.room.omega
  letI : ChartedSpace ℂ (Ω : Set ℂ) := ActualSmoothNormalQuotientBundle.openRoomChartedSpace Ω
  let c : ↥(J : Set ℝ) → Ω := fun t =>
    ⟨edgeSource side t, D'.coordinates.room.contains (by
      rw [edgeSource_physical side (⟨t.val,le_of_lt t.property.1,le_of_lt t.property.2⟩ : unitInterval)]
      exact (frontierBase _).property)⟩
  let v : ∀ t : (J : Set ℝ), TangentSpace JFour (B'.beta (c t)) := fun t =>
    tangentSpaceCast JFour (edgeBase E side t) (B'.beta (c t)) (middleNative E theta.sign side t)
  have hc : ContMDiff 𝓘(ℝ,ℝ) IPlane ∞ c := by
    apply (ContMDiff.subtypeVal_comp_iff Ω c).mp
    exact (edgeSource_smooth side).comp contMDiff_subtype_val
  have hv : ContMDiff 𝓘(ℝ,ℝ) JFour.tangent ∞
      (fun t => (⟨B'.beta (c t),v t⟩ : TangentBundle JFour X)) := by
    have hm := (middleNative_smooth E theta.sign side).comp
      (contMDiff_subtype_val : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ (Subtype.val : J → ℝ))
    convert! hm using 1
    funext t
    apply Bundle.TotalSpace.ext
      (inserted_edge_base G side (⟨t.val,le_of_lt t.property.1,le_of_lt t.property.2⟩ : unitInterval))
    rfl
  intro t ht
  have h := coefficient_along_curve_smoothAt D'.coordinates J c v ⟨t,ht⟩
    (hc.contMDiffAt) (hv.contMDiffAt)
  have hh : ContMDiffAt 𝓘(ℝ,ℝ) IPlane ∞
      (fun u : J => middleCurveCoefficient E B'.beta B'.smooth D'.coordinates theta.sign side u) ⟨t,ht⟩ := by
    convert! h using 1
    funext u
    exact originalCoefficient_on_room D'.coordinates _ (c u)
  exact ((contMDiffAt_subtype_iff (U:=J)).mp hh).contMDiffWithinAt

theorem middleCurveCoefficient_value (side : Bool) (t : unitInterval)
    (h0 : endpointRoom E ≤ (t:ℝ)) (h1 : (t:ℝ) ≤ 1-endpointRoom E) :
    middleCurveCoefficient E B'.beta B'.smooth D'.coordinates theta.sign side t =
      prescribedCoefficient G D' (physicalEdge side t) := by
  unfold middleCurveCoefficient
  rw [edgeSource_physical, originalCoefficient_disk_value G D']
  unfold prescribedCoefficient
  rw [prescribed_middle_anchor G side t h0 h1]

/-- Exact raw frozen first consumer, with no extra geometric success input. -/
theorem middleCurveCoefficientTarget_holds :
    middleCurveCoefficientTarget (X:=X) (E:=E) (W:=W) (F:=F) (N:=N) := by
  intro B B' theta room τ ε sg U V G e he D' side
  exact ⟨middleCurveCoefficient_smooth G D' side,middleCurveCoefficient_value G D' side⟩

end Poincare4D.ActualSmoothPrescribedBoundaryGerm
