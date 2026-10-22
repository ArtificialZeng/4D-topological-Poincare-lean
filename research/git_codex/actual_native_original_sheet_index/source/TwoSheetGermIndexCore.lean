import ActualOutwardSourceChange

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualNativeOriginalSheetIndex
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment ProperMorseHandleCharts ActualMorseLevelSpheres
open ActualSmoothMorseNormalProducts ActualMorseSphereNormalFraming
open ActualRegularMiddleLevelSmooth ActualRegularMiddleLevelBoundary
open ProperCobordism NativeComparisonTransport RegularLevelSmoothTransport
open FramedSphereTransport TransverseSphereIntersections NormalTubeParallelTransversality
open ManifoldRelativeImmersion
open CleanSphereArcs ActualWhitneyCircle WholeWhitneyCollar ActualMatchedWhitneyCollar
open OpenEqOnWhitneyCollar ActualEndpointIntersectionCoefficients
open ActualSphereCoorientationIndex CanonicalSphereArcNormal ActualEndpointWhitneyDeterminants
open ActualNativeOrientationNextSpec ActualOriginalSphereIdentification
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

open ActualNativeSheetIndexSpec
open ActualNativeEndpointOrientation

/-- Full germ target, retaining both actual source changes and the sealed
original common endpoint factor. Every geometric comparison is produced here. -/
theorem twoSheetGermIndexTarget_holds : twoSheetGermIndexTarget := by
  intro X _ _ _ _ oX r s O T Q S a b A γL γR E f k hf hk hgL hgR t ht ηL ηR sL sR hηL hηR hrL hrR hpL hpR
  dsimp only
  have htime : t∈Icc (0:ℝ) 1 := by rcases ht with rfl|rfl <;> constructor <;> norm_num
  have hchL := actual_outward_native_pair_change γL ηL t sL
    (local_ribbon_curve_smooth E.edges.F.P) hηL hpL (local_left_gamma_regular E t htime) hrL
  have hchR := actual_outward_native_pair_change γR ηR t sR
    (local_ribbon_curve_smooth E.edges.F.V) hηR hpR (same_original_right_gamma_regular E t htime) hrR
  let PL : ActualIntersectionSign.SourceMatrix :=
    !![changeA (ambientVelocity γL t) (ambientVelocity ηL sL),
       -changeB (γL t).val (ambientVelocity γL t) (ambientVelocity ηL sL);
       changeB (γL t).val (ambientVelocity γL t) (ambientVelocity ηL sL),
       changeA (ambientVelocity γL t) (ambientVelocity ηL sL)]
  let PR : ActualIntersectionSign.SourceMatrix :=
    !![changeA (ambientVelocity γR t) (ambientVelocity ηR sR),
       -changeB (γR t).val (ambientVelocity γR t) (ambientVelocity ηR sR);
       changeB (γR t).val (ambientVelocity γR t) (ambientVelocity ηR sR),
       changeA (ambientVelocity γR t) (ambientVelocity ηR sR)]
  have hPL : PL.det=changeFactor (γL t).val (ambientVelocity γL t) (ambientVelocity ηL sL) := hchL.2.2.2
  have hPR : PR.det=changeFactor (γR t).val (ambientVelocity γR t) (ambientVelocity ηR sR) := hchR.2.2.2
  have hgLη : (fun z : CellBoundary 3 => f (cellBoundary3Sphere z)) =ᶠ[𝓝 (ηL sL)] normalSlice O T a := by
    rw [←hpL]
    exact hgL t ht
  have hgRη : (fun z : CellBoundary 3 => k (cellBoundary3Sphere z)) =ᶠ[𝓝 (ηR sR)] normalSlice Q S b := by
    rw [←hpR]
    exact hgR t ht
  have hbaseL : (mfderiv 𝓘(ℝ,E2) JFour (normalSlice O T a) (ηL sL) : E2 →L[ℝ] EuclideanSpace ℝ (Fin 4))=
      mfderiv 𝓘(ℝ,E2) JFour (normalSlice O T a) (γL t) :=
    mfderiv_congr_point (I := 𝓘(ℝ,E2)) (I' := JFour) (f := normalSlice O T a) hpL.symm
  have hbaseR : (mfderiv 𝓘(ℝ,E2) JFour (normalSlice Q S b) (ηR sR) : E2 →L[ℝ] EuclideanSpace ℝ (Fin 4))=
      mfderiv 𝓘(ℝ,E2) JFour (normalSlice Q S b) (γR t) :=
    mfderiv_congr_point (I := 𝓘(ℝ,E2)) (I' := JFour) (f := normalSlice Q S b) hpR.symm
  have hML : sheetMatrix (sphereSheetDerivative f ηL sL)=sheetMatrix (originalLeftDerivative E t)*PL := by
    rw [sphere_sheet_derivative_of_germ f hf ηL sL hgLη,hbaseL,hchL.2.1,hchL.2.2.1]
    exact sheet_matrix_outward_change _ _ _ _ _
  have hMR : sheetMatrix (sphereSheetDerivative k ηR sR)=sheetMatrix (originalRightDerivative E t)*PR := by
    rw [sphere_sheet_derivative_of_germ k hk ηR sR hgRη,hbaseR,hchR.2.1,hchR.2.2.1]
    exact sheet_matrix_outward_change _ _ _ _ _
  have hdet : sphereJointDet f k ηL ηR sL sR=
      changeFactor (γL t).val (ambientVelocity γL t) (ambientVelocity ηL sL)*
      changeFactor (γR t).val (ambientVelocity γR t) (ambientVelocity ηR sR)*originalJointDet E t := by
    unfold sphereJointDet
    rw [hML,hMR,ActualIntersectionSign.jointMatrix_source_det,hPL,hPR]
    unfold originalJointDet
    ring
  have hsign : integerSign (sphereJointDet f k ηL ηR sL sR)=originalLocalCoefficient E t := by
    change ActualIntersectionSign.localSign (sheetMatrix (sphereSheetDerivative f ηL sL))
      (sheetMatrix (sphereSheetDerivative k ηR sR))=_
    rw [hML,hMR]
    exact ActualIntersectionSign.localSign_sources_pos _ _ PL PR
      (hPL.symm ▸ hchL.1) (hPR.symm ▸ hchR.1)
  have hpoint : f (originalSphereSourceDiffeomorph (ηL sL))=A.arcs.leftExtension t := by
    rw [sphere_sheet_point_of_germ f ηL sL hgLη,←hpL,E.edges.F.left_arc t]
  have horient : orientedSphereIndex oX f k ηL ηR sL sR=orientedEndpointCoefficient oX E t := by
    unfold orientedSphereIndex orientedEndpointCoefficient
    rw [hpoint,hsign]
  have hendpoint := originalEndpointIntersectionTarget_holds A γL γR E t ht
  have hne : sphereJointDet f k ηL ηR sL sR≠0 := by
    rw [hdet]
    exact mul_ne_zero (mul_ne_zero (ne_of_gt hchL.1) (ne_of_gt hchR.1)) hendpoint.2.2.2.1
  have hpm : orientedSphereIndex oX f k ηL ηR sL sR=1 ∨
      orientedSphereIndex oX f k ηL ηR sL sR= -1 := by
    rw [horient]
    unfold orientedEndpointCoefficient nativeOrientationCorrection
    split_ifs <;> rcases hendpoint.2.2.2.2.2.2.2 with h|h <;> simp [h]
  refine ⟨hchL.1,hchR.1,hdet,hne,horient,hpm,?_⟩
  rw [original_endpoint_index_independent E t ht ηL sL hηL hpL hrL,horient]
  exact ((nativeEndpointOrientationConstancyTarget_holds X oX r s O T Q S a b A γL γR E).2.2 t ht).symm

end Poincare4D.ActualNativeOriginalSheetIndex
#print axioms Poincare4D.ActualNativeOriginalSheetIndex.twoSheetGermIndexTarget_holds
