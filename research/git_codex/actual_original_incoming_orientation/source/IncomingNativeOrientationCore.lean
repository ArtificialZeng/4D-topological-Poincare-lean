import OriginalIncomingOrientationTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalIncomingOrientation
open Set Function Metric Topology
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ManifoldRelativeImmersion (JFour)

/-- Exact native reduction. The actual incoming transition signs remain to be
proved; this helper does not introduce a premise into the frozen final target. -/
theorem incoming_orientation_of_positive_native_chart_determinants
    (T : LevelTree) (_hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2)
    (hpos : letI := lChartedSpace (ieFamily T (T.children 1 w).1)
      let := lIsManifold (ieFamily T (T.children 1 w).1)
      ∀ p x : ieSet T (T.children 1 w).1,
      ∀ hx : x ∈ (trivializationAt (EuclideanSpace ℝ (Fin 4)) (TangentSpace JFour) p).baseSet,
      0 < LinearMap.det (DifferentialGeometry.tangentChartEquiv JFour _ p x hx).toLinearMap) :
    let := lChartedSpace (ieFamily T (T.children 1 w).1)
    let := lIsManifold (ieFamily T (T.children 1 w).1)
    Nonempty (DifferentialGeometry.ManifoldOrientation JFour (ieSet T (T.children 1 w).1) 4) := by
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  let M := ieSet T (T.children 1 w).1
  let o : Orientation ℝ (EuclideanSpace ℝ (Fin 4)) (Fin 4) := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation
  have he : ∀ (p x : M) hx,
      Orientation.map (Fin 4) (DifferentialGeometry.tangentChartEquiv JFour M p x hx) o = o := by
    intro p x hx
    exact (Orientation.map_eq_iff_det_pos o _ (by simp)).mpr (hpos p x hx)
  exact ⟨{
    dimension_eq := by simp
    orientation := fun _ => o
    locally_constant := by
      intro p x hx
      let U := (trivializationAt (EuclideanSpace ℝ (Fin 4)) (TangentSpace JFour) p).baseSet
      refine ⟨U,(trivializationAt (EuclideanSpace ℝ (Fin 4)) (TangentSpace JFour) p).open_baseSet,hx,
        Subset.rfl,?_⟩
      intro y hy
      exact (he p y hy).trans (he p x hx).symm
  }⟩

end Poincare4D.ActualOriginalIncomingOrientation
#print axioms Poincare4D.ActualOriginalIncomingOrientation.incoming_orientation_of_positive_native_chart_determinants
