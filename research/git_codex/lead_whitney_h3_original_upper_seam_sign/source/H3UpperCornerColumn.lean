import H3ActualAscendingAxis
import NativeWhitneyOriginalCornerColumnCore
import NativeWhitneyPureCornerDiskGermTarget

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)
open Poincare4D.ManifoldRelativeImmersion (IPlane JFour)
open Poincare4D.WholeWhitneyCollar (Plane planeModel)
open Poincare4D.ActualOpenEdgeWhitney (VFour)
open Poincare4D.ActualSmoothMorseNormalProducts (E2)
open Poincare4D.ActualNativeWhitneyCornerTubeInwardJet (CornerModel TubeModel)
open Poincare4D.ActualNativeWhitneyOriginalPairCollar
open Poincare4D.ActualNativeWhitneyOriginalCornerColumn (originalNativeCornerColumn)
open Poincare4D.ActualNativeWhitneyLensSeamCoordinates
open Poincare4D.ActualNativeWhitneyOriginalPairCollarJets
open Poincare4D.ActualNativeWhitneyCompleteEdgeStrip (edgeBand)
open Poincare4D.ActualNativeWhitneyCornerEdgeEqOn (nativeCornerEdgeRead)
open Poincare4D.ActualNativeWhitneyPureCornerDiskGerm (originalPureCornerOverlap)
open Poincare4D.H3.OriginalCorner (IFour Four)
open Poincare4D.MixedCornerFrame (quarterTurn)

namespace Poincare4D.H3.OriginalNativeLens

private theorem upper_quarter_turn_real_axis : quarterTurn (realAxis 1) = realPlaneCoordinates Complex.I := by
  apply WithLp.ofLp_injective
  funext i
  fin_cases i <;> norm_num [quarterTurn,realAxis,realPlaneCoordinates]

private theorem upper_native_chart_real_read
    {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    {old : PartialDiffeomorph IFour JFour Four X ∞} {oldRadius R : ℝ}
    {S : CellBoundary 3 → X} {g : ℂ → X} {Γ : ℝ → CellBoundary 3} {Δ : ℝ → ℂ}
    {rev : Bool} (N : NativeCorner old oldRadius S g R Γ Δ rev)
    {p : Plane} (hp : p ∈ ball (0 : ℝ) N.data.radius ×ˢ ball (0 : ℝ) N.data.radius) :
    let α := originalPairCornerAlpha S Γ rev N.data.chart
    let β := originalPairCornerBeta g Δ rev N.data.chart
    (β p.2, α p.1) = swappedCoordinates ((p.1 : ℂ),(p.2 : ℂ)) := by
  let z : Four := ((p.1 : ℂ),(p.2 : ℂ))
  let F := originalPairCornerMap S g Γ Δ rev N.data.chart
  have hz : swappedCoordinates z ∈ N.data.chart.target := by
    rw [N.target_eq]
    exact ⟨z,real_square_to_polydisk hp,rfl⟩
  have hInv : N.data.chart.symm (swappedCoordinates z) = F p := by
    rw [N.inverse_eq,swappedCoordinates.symm_apply_apply]
    exact (N.map_eq hp).symm
  exact (N.data.read p hp).2.symm.trans
    ((congrArg N.data.chart hInv.symm).trans (N.data.chart.toPartialEquiv.right_inv hz))

/-- The old prescribed first column is the derivative in the exact
imaginary direction of the actual nonlinear corner chart at every admitted real two-plane point. -/
theorem native_corner_column_original_real_direction
    {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    [IsManifold JFour ∞ X]
    {old : PartialDiffeomorph IFour JFour Four X ∞} {oldRadius R : ℝ}
    {S : CellBoundary 3 → X} {g : ℂ → X} {Γ : ℝ → CellBoundary 3} {Δ : ℝ → ℂ}
    {rev : Bool} (N : NativeCorner old oldRadius S g R Γ Δ rev)
    (hSource : polydisk N.data.radius ⊆ old.source)
    {p : Plane} (hp : p ∈ ball (0 : ℝ) N.data.radius ×ˢ ball (0 : ℝ) N.data.radius) :
    originalNativeCornerColumn N.data p =
      mfderiv IFour JFour old ((p.1 : ℂ),(p.2 : ℂ)) (Complex.I,0) := by
  let α := originalPairCornerAlpha S Γ rev N.data.chart
  let β := originalPairCornerBeta g Δ rev N.data.chart
  let L := swappedCoordinates
  let z : Four := ((p.1 : ℂ),(p.2 : ℂ))
  have hz : z ∈ polydisk N.data.radius := real_square_to_polydisk hp
  have hAxis : EqOn α realAxis (ball (0 : ℝ) N.data.radius) := by
    intro p hp
    have hP := upper_native_chart_real_read N
      (show (p,0) ∈ ball (0 : ℝ) N.data.radius ×ˢ ball (0 : ℝ) N.data.radius
        from ⟨hp,mem_ball_self N.data.radius_pos⟩)
    exact congrArg Prod.snd hP
  have hA : fderiv ℝ α p.1 = realAxis := by
    rw [(hAxis.eventuallyEq_of_mem (isOpen_ball.mem_nhds hp.1)).fderiv_eq,realAxis.fderiv]
  have hPoint : (β p.2, α p.1) = L z := upper_native_chart_real_read N hp
  have hV : (0,quarterTurn (fderiv ℝ α p.1 (1 : ℝ))) = L (Complex.I,0) := by
    rw [hA,upper_quarter_turn_real_axis]
    exact Prod.ext (map_zero realPlaneCoordinates.toContinuousLinearMap).symm rfl
  have hEq : (N.data.chart.symm : E2 × E2 → X) = old ∘ L.symm := funext N.inverse_eq
  have hDer : HasMFDerivAt CornerModel IFour L.symm (L z) L.symm.toContinuousLinearMap :=
    L.symm.toContinuousLinearMap.hasFDerivAt.hasMFDerivAt
  have hBase : L.symm (L z) = z := L.symm_apply_apply z
  have h := mfderiv_comp_apply_of_eq (L z)
    (old.mdifferentiableAt (by simp) (hSource hz)) hDer.mdifferentiableAt hBase (L (Complex.I,0))
  rw [hDer.mfderiv] at h
  change originalNativeCornerColumn N.data p = _
  unfold originalNativeCornerColumn
  change mfderiv CornerModel JFour N.data.chart.symm (β p.2,α p.1)
    (0,quarterTurn (fderiv ℝ α p.1 (1 : ℝ))) = _
  rw [hPoint,hV,hEq,h]
  exact congrArg (mfderiv IFour JFour old z) (L.symm_apply_apply (Complex.I,0))

end Poincare4D.H3.OriginalNativeLens
