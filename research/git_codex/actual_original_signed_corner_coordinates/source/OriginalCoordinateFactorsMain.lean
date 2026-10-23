import OriginalAmbientFrameFactor
import OriginalMovingSourceCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.ActualOriginalSignedCornerCoordinates
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open ActualNativeStartData ManifoldRelativeImmersion CleanArcRealization
open WholeWhitneyCollar ActualMatchedWhitneyCollar NormalTubeParallelTransversality
open OpenEqOnWhitneyCollar ActualEndpointWhitneyDeterminants
open ActualEndpointIntersectionCoefficients ActualSphereCoorientationIndex
open ActualOriginalMovingSourceChart SameRichCollarGenericDisk ActualCollarImmersionBridge
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
  {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}

omit [T2Space X] in
/-- Both original fixed source charts have coherent arbitrary orientations.
The true inverse-axis data supplies all source-domain and clock facts. -/
theorem original_fixed_source_factor_products
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (c cM : PartialDiffeomorph sphereComplexModel IPlane (CellBoundary 3) ℂ ∞)
    (hc : ∀ t ∈ Icc (-1:ℝ) 1, (t:ℂ) ∈ c.target ∧ c.symm (t:ℂ) = γL ((t+1)/2))
    (hcM : ∀ t ∈ Icc (-1:ℝ) 1, (t:ℂ) ∈ cM.target ∧ cM.symm (t:ℂ) = γR ((t+1)/2)) :
    (0 < sourceOrientationScalar γL (nativeSourceChart c) 0 *
      sourceOrientationScalar γL (nativeSourceChart c) 1) ∧
    (0 < sourceOrientationScalar γR (nativeSourceChart cM) 0 *
      sourceOrientationScalar γR (nativeSourceChart cM) 1) := by
  exact ⟨original_source_orientation_product_pos γL (local_ribbon_curve_smooth E.edges.F.P)
    c hc (fun t ht => local_left_gamma_regular E t ht),
    original_source_orientation_product_pos γR (local_ribbon_curve_smooth E.edges.F.V)
    cM hcM (fun t ht => same_original_right_gamma_regular E t ht)⟩

/-- The original right arc is in the genuine ambient chart target because the
SAME chart already contains the whole original lens frontier. -/
theorem original_right_arc_chart_target
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (W : OpenWholeCollar O T Q S a b E) (F : C(Lens,X))
    (N : Set WholeWhitneyCollar.Plane) (B : ProtectedGenericDisk W.collar F N)
    (Φ : PartialDiffeomorph (IPlane.prod IPlane) JFour FourSpace X ∞)
    (hsource : (planeCoordinates ⁻¹' frontier lens) ×ˢ ({0} : Set ℂ) ⊆ Φ.source)
    (hzero : ∀ z ∈ planeCoordinates ⁻¹' lens, Φ (z,0) = B.beta z) :
    ∀ t ∈ Icc (0:ℝ) 1, wholeTube Q S (b,γR t) ∈ Φ.target := by
  obtain ⟨U,_hU,hIU,hβ⟩ := beta_right_open W.collar B
  intro t ht
  have hf : planeCoordinates.symm (upper t) ∈ planeCoordinates ⁻¹' frontier lens := by
    simp only [mem_preimage,planeCoordinates.apply_symm_apply]
    exact (CollarFillingInsertion.lens_frontier_iff (lensUpper ⟨t,ht⟩)).mpr (Or.inr rfl)
  have hl : planeCoordinates.symm (upper t) ∈ planeCoordinates ⁻¹' lens := by
    simp only [mem_preimage,planeCoordinates.apply_symm_apply]
    exact (lensUpper ⟨t,ht⟩).property
  change normalSlice Q S b (γR t) ∈ Φ.target
  rw [E.edges.F.right_arc t, ← hβ t (hIU ht), ← hzero _ hl]
  exact Φ.map_source (hsource ⟨hf,rfl⟩)

/-- The actual ambient comparison has positive endpoint product, with its
chart-domain obligation proved internally from the original frontier data. -/
theorem original_ambient_factor_product_pos
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (W : OpenWholeCollar O T Q S a b E) (F : C(Lens,X))
    (N : Set WholeWhitneyCollar.Plane) (B : ProtectedGenericDisk W.collar F N)
    (Φ : PartialDiffeomorph (IPlane.prod IPlane) JFour FourSpace X ∞)
    (hsource : (planeCoordinates ⁻¹' frontier lens) ×ˢ ({0} : Set ℂ) ⊆ Φ.source)
    (hzero : ∀ z ∈ planeCoordinates ⁻¹' lens, Φ (z,0) = B.beta z) :
    0 < chartRightFrameFactor E Φ 0 (by simp)
      (original_right_arc_chart_target E W F N B Φ hsource hzero 0 (by simp)) *
      chartRightFrameFactor E Φ 1 (by simp)
      (original_right_arc_chart_target E W F N B Φ hsource hzero 1 (by simp)) :=
  chartRightFrameFactor_endpoint_product_pos E Φ
    (original_right_arc_chart_target E W F N B Φ hsource hzero)

#print axioms original_fixed_source_factor_products
#print axioms original_ambient_factor_product_pos
end Poincare4D.ActualOriginalSignedCornerCoordinates
