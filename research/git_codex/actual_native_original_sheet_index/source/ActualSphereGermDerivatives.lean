import NativeSheetIndexTarget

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

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
  {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}

/-- A full two-dimensional germ, through the actual sphere-source diffeomorphism,
gives the true sheet derivative at the same source point. -/
theorem sphere_sheet_derivative_of_germ
    (f : C(CleanSphereArcs.SphereTwo,X)) (hf : ContMDiff 𝓘(ℝ,E2) JFour ∞ f)
    (η : ℝ → CellBoundary 3) (u : ℝ)
    (hg : (fun z : CellBoundary 3 => f (cellBoundary3Sphere z)) =ᶠ[𝓝 (η u)] normalSlice O T a) :
    sphereSheetDerivative f η u =
      (mfderiv 𝓘(ℝ,E2) JFour (normalSlice O T a) (η u)).comp
        (sourcePair (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) η u 1) (canonicalNativeNormal η u)) := by
  have hc := mfderiv_comp (η u) (hf.mdifferentiableAt (by simp))
    (originalSphereSourceDiffeomorph.contMDiff.mdifferentiableAt (by simp))
  have he : (fun z => f (originalSphereSourceDiffeomorph z)) =ᶠ[𝓝 (η u)] normalSlice O T a := hg
  have hd := he.mfderiv_eq (I := 𝓘(ℝ,E2)) (I' := JFour)
  unfold sphereSheetDerivative
  rw [←ContinuousLinearMap.comp_assoc,←hc]
  exact congrArg (fun D : E2 →L[ℝ] EuclideanSpace ℝ (Fin 4) =>
    D.comp (sourcePair (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) η u 1) (canonicalNativeNormal η u))) hd

/-- Literal point identification is a consequence of the full germ, not a
replacement for its two-dimensional derivative information. -/
theorem sphere_sheet_point_of_germ
    (f : C(CleanSphereArcs.SphereTwo,X)) (η : ℝ → CellBoundary 3) (u : ℝ)
    (hg : (fun z : CellBoundary 3 => f (cellBoundary3Sphere z)) =ᶠ[𝓝 (η u)] normalSlice O T a) :
    f (originalSphereSourceDiffeomorph (η u))=normalSlice O T a (η u) := hg.self_of_nhds

/-- Both actual original endpoint sphere-source derivatives, with the full
source diffeomorphism and both original source points retained. -/
theorem original_endpoint_sheet_derivatives
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (f k : C(CleanSphereArcs.SphereTwo,X))
    (hf : ContMDiff 𝓘(ℝ,E2) JFour ∞ f) (hk : ContMDiff 𝓘(ℝ,E2) JFour ∞ k)
    (hgL : originalFirstSheetGerms E f) (hgR : originalSecondSheetGerms E k)
    (t : ℝ) (ht : t=0 ∨ t=1) :
    sphereSheetDerivative f γL t=originalLeftDerivative E t ∧
    sphereSheetDerivative k γR t=originalRightDerivative E t := by
  exact ⟨sphere_sheet_derivative_of_germ f hf γL t (hgL t ht),
    sphere_sheet_derivative_of_germ k hk γR t (hgR t ht)⟩

end Poincare4D.ActualNativeOriginalSheetIndex
#print axioms Poincare4D.ActualNativeOriginalSheetIndex.original_endpoint_sheet_derivatives
