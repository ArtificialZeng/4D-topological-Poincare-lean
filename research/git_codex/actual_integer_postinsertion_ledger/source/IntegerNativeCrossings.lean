import IntegerModelComplement
import NativeCrossing
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualIntegerPostInsertionLedger
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar OpenEqOnWhitneyCollar
open NormalTubeParallelTransversality ActualOpenEdgeWhitney
open ManifoldRelativeImmersion ActualCollarImmersionBridge SameRichCollarGenericDisk
open ActualLowerWhitneyRepresentative ActualNativeTwistRoom ActualNativeTwistRoomFull ActualNativeTwistFitting
open ActualBoundaryTwistStrip EndpointFlatTwistStrip ClosedBoundaryTwistPatch ActualPositiveBoundaryTwist
attribute [local instance] TopologicalSpace.Opens.instChartedSpace


open ActualIntegerFrequencyTwistPatch ActualGlobalBoundaryTwistInsertion
open ActualOriginalDiskIsolation ActualImmersionSelfPairs ActualFiniteTripleExclusion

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


open ActualIntegerGlobalInsertionSpec
open CleanSphereArcs ActualWhitneyCircle SmoothDisjointSphereArcs
open SmoothSignedWhitneyBoundaries SignedWhitneyFillings

open ActualIntegerLedgerNextSpec ActualIntegerGlobalInsertion
open ActualTwistIncidenceLedger ActualGlobalPostInsertionLedger ActualPostInsertionSelfpairSpec
open ActualTwistInsertionDispatch ActualNativeSheetCrossing ActualSheetCrossingTransversalitySpec
theorem nativeIntegerSheetCrossingTarget_holds :
    nativeIntegerSheetCrossingTarget (A:=A) (E:=E) (W:=W) (F:=F) (N:=N) (B:=B) := by
  intro room U τ ε η m V D Vg hf hil q hadd
  have hq : q∈rectangle := hadd.1
  have hvq : q.2=1/2 := by
    have h := hadd
    rw [added_source_eq] at h
    exact h.2.1
  have hdata := (integerFrequencyIncidenceTarget_holds m).2.2.2 q hadd
  have hvalue := hdata.2.2.2.2.1
  have hη := hil.1
  have hparams : IsOpen D ∧ rectangle⊆D ∧ D⊆V := by
    rcases hil with ⟨_,hD,hr,_,hDV,_⟩;exact ⟨hD,hr,hDV⟩
  let y : ActualBoundaryTwistStrip.Plane := (time τ ε q,ε/2)
  have hv : |y.2|<room.delta := by
    have hh := (hf.2.2.2.2.2 q hq).2.1
    simpa [y,hvq,div_eq_mul_inv] using hh
  have hty : |y.1-1/2|<room.delta := (hf.2.2.2.2.2 q hq).1
  have hx : affine τ ε (multiPatch m q)=sheetInsert y := by
    rw [hvalue]
    ext i;fin_cases i <;> simp [y,affine,sheetInsert,time,div_eq_mul_inv]
  have hs : sheetInsert y∈room.chart.source := by
    rw [←hx]
    exact (hf.2.2.2.2.1 q (hf.2.2.1 hq)).2.1
  have hrep := multi_replacement_rectangle room m (τ:=τ) hf.1 hη hparams.2.1 q hq
  have hn : multiNative room τ ε m q=normalSlice O T a (room.sphere.chart y) := by
    change room.chart (affine τ ε (multiPatch m q))=_
    rw [hx]
    exact room.sheet_values y.1 y.2 hty hv
  have hmeet : normalSlice O T a (room.sphere.chart y)=multiReplacement room τ ε η D m (sourceMap τ ε q) :=
    hn.symm.trans hrep.symm
  refine ⟨hmeet,?_⟩
  rw [tangentTransport_eq_cast]
  change IsCompl (mfderiv IPlane JFour (multiReplacement room τ ε η D m) (sourceMap τ ε q)).range
    (mfderiv sphereModel JFour (normalSlice O T a) (room.sphere.chart y)).range
  obtain ⟨hpoint,hrange⟩ := original_sheet_range room y hty hv
  rw [tangentTransport_eq_cast] at hrange
  change ((mfderiv sourceModel JFour room.chart (sheetInsert y)).comp sheetInsertDerivative).range=
    (mfderiv sphereModel JFour (normalSlice O T a) (room.sphere.chart y)).range at hrange
  have hmodel := integer_scaled_model_complement m τ ε hf.1 q hadd
  have hPhi := room_mdifferentiable room
  have hpush := isCompl_pushforward (mfderiv sourceModel JFour room.chart (sheetInsert y)).toLinearMap
    ⟨hPhi.mfderiv_injective hs,hPhi.mfderiv_surjective hs⟩
    (fderiv ℝ (affine τ ε ∘ multiPatch m) q).toLinearMap sheetInsertDerivative.toLinearMap hmodel
  have hr : (mfderiv IPlane JFour (multiReplacement room τ ε η D m) (sourceMap τ ε q)).range=
      ((mfderiv sourceModel JFour room.chart (sheetInsert y)).comp
        (fderiv ℝ (affine τ ε ∘ multiPatch m) q)).range := by
    rw [multi_plateau_derivative room m hf hη hparams.1 hparams.2.2 q
      (multi_plateau_rectangle hη hparams.2.1 hq),hx]
    change ((mfderiv sourceModel JFour room.chart (sheetInsert y)).comp
      ((fderiv ℝ (affine τ ε ∘ multiPatch m) q).comp
        (fderiv ℝ (inverseSource τ ε) (sourceMap τ ε q)))).range=_
    have hsur := inverse_source_derivative_surjective (τ:=τ) hf.1 q
    ext w
    constructor
    · rintro ⟨v,rfl⟩;exact ⟨_,rfl⟩
    · rintro ⟨v,rfl⟩
      obtain ⟨u,rfl⟩ := hsur v
      exact ⟨u,rfl⟩
  rw [hr,←hrange]
  exact hpush
#print axioms nativeIntegerSheetCrossingTarget_holds
end Poincare4D.ActualIntegerPostInsertionLedger
