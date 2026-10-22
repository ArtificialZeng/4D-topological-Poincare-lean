import IntegerWholeSheets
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
theorem integer_scaled_normal_derivative (m : ℤ) (τ ε : ℝ) (q : ActualBoundaryTwistStrip.Plane) :
    normalProjection.comp (fderiv ℝ (affine τ ε ∘ multiPatch m) q)=
      ε • fderiv ℝ (multiSheetReading m) q := by
  have hr : fderiv ℝ (multiSheetReading m) q=
      normalProjection.comp (fderiv ℝ (multiPatch m) q) :=
    (normalProjection.hasFDerivAt.comp q ((integerFrequencyGeometryTarget_holds.2.2 m).1.differentiable (by simp) q).hasFDerivAt).fderiv
  rw [fderiv_comp q ((affine_smooth τ ε).differentiable (by simp) (multiPatch m q))
    ((integerFrequencyGeometryTarget_holds.2.2 m).1.differentiable (by simp) q),
    (affine_hasFDerivAt τ ε (multiPatch m q)).fderiv,hr]
  apply ContinuousLinearMap.ext
  intro v
  change normalProjection (ε • (fderiv ℝ (multiPatch m) q v))=ε • normalProjection (fderiv ℝ (multiPatch m) q v)
  exact map_smul normalProjection ε _

theorem integer_scaled_model_complement (m : ℤ) (τ ε : ℝ) (he : 0<ε)
    (q : ActualBoundaryTwistStrip.Plane) (hq : q∈addedSource m) :
    IsCompl (fderiv ℝ (affine τ ε ∘ multiPatch m) q).range sheetInsertDerivative.range := by
  rw [sheetInsert_range]
  apply range_compl_ker
  have hb := ((integerFrequencyIncidenceTarget_holds m).2.2.2 q hq).2.2.2.2.2.2
  have hc := integer_scaled_normal_derivative m τ ε q
  change Bijective (normalProjection.comp (fderiv ℝ (affine τ ε ∘ multiPatch m) q))
  rw [hc]
  constructor
  · intro u v huv
    apply hb.1
    exact (smul_right_injective _ he.ne') huv
  · intro y
    obtain ⟨v,hv⟩ := hb.2 (ε⁻¹ • y)
    refine ⟨v,?_⟩
    change ε • fderiv ℝ (multiSheetReading m) q v=y
    rw [hv,smul_smul,mul_inv_cancel₀ he.ne',one_smul]

#print axioms integer_scaled_model_complement
end Poincare4D.ActualIntegerPostInsertionLedger
