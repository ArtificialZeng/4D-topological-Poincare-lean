import ClosedStationaryLineMain
import SameRichGeometry

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualClosedStationarySheetLine
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar NormalTubeParallelTransversality
open OpenEqOnWhitneyCollar SameRichCollarGenericDisk ActualOpenEdgeWhitney
open ActualCollarImmersionBridge CollarFillingInsertion ManifoldRelativeImmersion
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- The actual protected generic disk retains the closed lower-edge tangent
intersection. This uses its proved open equality to the SAME W, not a new
independent disk or a supplied equality of tangent spaces. -/
theorem protected_closed_stationary_sheet_line
    {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
    {r s : ℝ} {O : Opens X}
    {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O}
    {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q}
    {a : NormalBall r} {b : NormalBall s}
    {A : TubeArcData O T Q S a b} {gammaL gammaR : ℝ → CellBoundary 3}
    {E : OpenTwoMatchedEdges O T Q S a b A gammaL gammaR}
    (W : OpenWholeCollar O T Q S a b E) {F : C(Lens,X)} {N : Set WholeWhitneyCollar.Plane}
    (B : ProtectedGenericDisk W.collar F N) (hRich : RichBoundaryGeometry W)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    (mfderiv IPlane (𝓡∂ 4) B.beta (planeCoordinates.symm (diam t))).range ⊓
        originalSheetTangent O T a (gammaL t) =
      ℝ ∙ (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) A.arcs.leftExtension t 1) := by
  have hfront : diam t ∈ frontier lens :=
    (lens_frontier_iff (lensDiam ⟨t,ht⟩)).mpr (Or.inl rfl)
  have hr : (mfderiv IPlane JFour B.beta (planeCoordinates.symm (diam t))).range =
      (mfderiv planeModel JFour W.collar.map (diam t)).range :=
    (same_beta_native_range B hfront).trans
      (map_tangent_cast (B.native_plane _ (B.frontier_K hfront)).1.symm _)
  rw [hr]
  exact closedStationarySheetLineTarget_holds X r s O T Q S a b A gammaL gammaR E W hRich t ht

end Poincare4D.ActualClosedStationarySheetLine
#print axioms Poincare4D.ActualClosedStationarySheetLine.protected_closed_stationary_sheet_line
