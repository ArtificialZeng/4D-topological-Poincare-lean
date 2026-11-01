import ActualSphereGermDerivatives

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

open scoped RealInnerProductSpace InnerProductSpace

/-- The actual native outward pair changes by the positive matrix supplied by
sphere geometry, after identifying the literal common basepoint. -/
theorem actual_outward_native_pair_change
    (γ η : ℝ → CellBoundary 3) (s t : ℝ)
    (hγ : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) ∞ γ)
    (hη : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) ∞ η)
    (hp : γ s=η t)
    (hrγ : Injective (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) γ s))
    (hrη : Injective (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) η t)) :
    let a := changeA (ambientVelocity γ s) (ambientVelocity η t)
    let b := changeB (γ s).val (ambientVelocity γ s) (ambientVelocity η t)
    0<changeFactor (γ s).val (ambientVelocity γ s) (ambientVelocity η t) ∧
    mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) η t 1=
      a • mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) γ s 1+b • canonicalNativeNormal γ s ∧
    canonicalNativeNormal η t=
      (-b) • mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) γ s 1+a • canonicalNativeNormal γ s ∧
    Matrix.det !![a,-b;b,a]=changeFactor (γ s).val (ambientVelocity γ s) (ambientVelocity η t) := by
  dsimp only
  have hort : ⟪(γ s).val,ambientVelocity η t⟫_ℝ=0 := by
    rw [hp]
    exact ambient_velocity_orthogonal η hη t
  obtain ⟨he,hn,hd,hk⟩ := spherePositiveChangeTarget_holds
    (γ s).val (ambientVelocity γ s) (ambientVelocity η t) (γ s).property
    (ambient_velocity_orthogonal γ hγ s) hort
    (ambientVelocity_ne_zero γ hγ s hrγ) (ambientVelocity_ne_zero η hη t hrη)
  let D := mfderiv 𝓘(ℝ,E2) 𝓘(ℝ,E3) (Subtype.val : CellBoundary 3 → E3) (γ s)
  have hDγ : D (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) γ s 1)=ambientVelocity γ s :=
    ambient_velocity_chain γ hγ s
  have hDη : D (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) η t 1)=ambientVelocity η t := by
    dsimp only [D]
    rw [hp]
    exact ambient_velocity_chain η hη t
  have hNγ : D (canonicalNativeNormal γ s)=radialCross (γ s).val (ambientVelocity γ s) :=
    canonicalNativeNormal_inclusion γ hγ s
  have hNη : D (canonicalNativeNormal η t)=radialCross (γ s).val (ambientVelocity η t) := by
    dsimp only [D]
    rw [hp]
    exact canonicalNativeNormal_inclusion η hη t
  refine ⟨hk,?_,?_,hd⟩
  · apply cell_sphere_inclusion_injective (γ s)
    change D _=D _
    rw [map_add,map_smul,map_smul,hDη,hDγ,hNγ]
    exact he
  · apply cell_sphere_inclusion_injective (γ s)
    change D _=D _
    rw [map_add,map_smul,map_smul,hNη,hDγ,hNγ]
    exact hn

/-- Literal source-matrix action on actual sheet columns. The geometric
positivity is proved separately; no arbitrary native source determinant is assumed. -/
theorem sheet_matrix_outward_change
    (D : E2 →L[ℝ] EuclideanSpace ℝ (Fin 4)) (v n : E2) (a b : ℝ) :
    sheetMatrix (D.comp (sourcePair (a • v+b • n) ((-b) • v+a • n)))=
      sheetMatrix (D.comp (sourcePair v n)) * !![a,-b;b,a] := by
  ext i j
  fin_cases j <;>
    simp [sheetMatrix,ActualIntersectionSign.sheetDerivativeMatrix,
      ActualIntersectionSign.coordinateDerivative,sourcePair,Matrix.mul_apply,Fin.sum_univ_two,
      map_add,map_smul] <;> ring

end Poincare4D.ActualNativeOriginalSheetIndex
#print axioms Poincare4D.ActualNativeOriginalSheetIndex.actual_outward_native_pair_change
