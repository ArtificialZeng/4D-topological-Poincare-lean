import ModelComplement
import CombinedCrossingTarget
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualNativeSheetCrossing
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney
open ManifoldRelativeImmersion ActualCollarImmersionBridge SameRichCollarGenericDisk
open ActualLowerWhitneyRepresentative ActualNativeTwistRoom
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch ActualPositiveBoundaryTwist
open ActualNativeTwistFitting ActualOriginalDiskIsolation ActualTwistInsertionDispatch
open ActualGlobalBoundaryTwistInsertion ActualImmersionSelfPairs ActualFiniteTripleExclusion
open CleanSphereArcs ActualWhitneyCircle SmoothDisjointSphereArcs
open SmoothSignedWhitneyBoundaries SignedWhitneyFillings
open ActualSheetCrossingTransversalitySpec ActualNativeTwistRoomFull
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
variable {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}
  {E : OpenTwoMatchedEdges O T Q S a b A γL γR}
  {W : OpenWholeCollar O T Q S a b E} {F : C(Lens,X)} {N : Set ActualBoundaryTwistStrip.Plane}
  {B : ProtectedGenericDisk W.collar F N}




theorem original_sheet_range (room : NativeRoom A E W F N B)
    (y : ActualBoundaryTwistStrip.Plane) (ht : |y.1-1/2|<room.delta) (hv : |y.2|<room.delta) :
    ∃ h : room.chart (sheetInsert y)=normalSlice O T a (room.sphere.chart y),
      (((tangentTransport h).toContinuousLinearMap.comp
        ((mfderiv sourceModel JFour room.chart (sheetInsert y)).comp sheetInsertDerivative)).range)=
      (mfderiv sphereModel JFour (normalSlice O T a) (room.sphere.chart y)).range := by
  have hybox : sheetInsert y∈box room.delta := by
    change |y.1-1/2|<room.delta ∧ |y.2|<room.delta ∧ |(0:ℝ)|<room.delta ∧ |(0:ℝ)|<room.delta
    exact ⟨ht,hv,by simpa using room.positive,by simpa using room.positive⟩
  have hyPhi := room.source_box hybox
  have hyR : y∈room.sphere.chart.source := room.sphere.source_box _ _ (ht.trans_le room.delta_sphere) (hv.trans_le room.delta_sphere)
  have hval : room.chart (sheetInsert y)=normalSlice O T a (room.sphere.chart y) :=
    room.sheet_values y.1 y.2 ht hv
  refine ⟨hval,?_⟩
  have hcast := ActualGlobalPostInsertionLedger.tangentTransport_eq_cast hval
  rw [hcast]
  change ((mfderiv sourceModel JFour room.chart (sheetInsert y)).comp sheetInsertDerivative).range=_
  have hPm := (room_mdifferentiable room).mdifferentiableAt hyPhi
  have hR : room.sphere.chart.MDifferentiable planeModel sphereModel :=
    ⟨room.sphere.smooth.mdifferentiableOn (by simp),room.sphere.inverse_smooth.mdifferentiableOn (by simp)⟩
  have hRm := hR.mdifferentiableAt hyR
  have hNm := (normalSlice_smooth O T a).mdifferentiableAt (x:=room.sphere.chart y) (by simp)
  have hcP := mfderiv_comp y hPm (sheetInsert_smooth.mdifferentiableAt (by simp))
  have hcR := mfderiv_comp y hNm hRm
  have hI : mfderiv planeModel sourceModel sheetInsert y=sheetInsertDerivative := by
    rw [mfderiv_eq_fderiv,(sheetInsert_hasFDerivAt y).fderiv]
    ext v; rfl
  have hU : IsOpen {z : ActualBoundaryTwistStrip.Plane | |z.1-1/2|<room.delta ∧ |z.2|<room.delta} :=
    (isOpen_lt (continuous_fst.sub continuous_const).abs continuous_const).inter
      (isOpen_lt continuous_snd.abs continuous_const)
  have heq : (room.chart ∘ sheetInsert) =ᶠ[𝓝 y] (normalSlice O T a ∘ room.sphere.chart) := by
    filter_upwards [hU.mem_nhds (show y∈{z : ActualBoundaryTwistStrip.Plane | |z.1-1/2|<room.delta ∧ |z.2|<room.delta} from ⟨ht,hv⟩)] with z hz
    exact room.sheet_values z.1 z.2 hz.1 hz.2
  have hD := heq.mfderiv_eq (I:=planeModel) (I':=JFour)
  change mfderiv planeModel JFour (room.chart ∘ sheetInsert) y=
    mfderiv planeModel JFour (normalSlice O T a ∘ room.sphere.chart) y at hD
  rw [hcP,hcR,hI] at hD
  rw [hD]
  have hsur := hR.mfderiv_surjective hyR
  ext w
  constructor
  · rintro ⟨v,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨v,rfl⟩
    obtain ⟨u,rfl⟩ := hsur v
    exact ⟨u,rfl⟩
end Poincare4D.ActualNativeSheetCrossing
