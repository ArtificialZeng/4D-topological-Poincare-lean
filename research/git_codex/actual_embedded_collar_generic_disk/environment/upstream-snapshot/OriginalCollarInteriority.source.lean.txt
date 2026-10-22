import RelativeInteriorTarget

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff unitInterval
namespace Poincare4D.ActualRelativeInteriorFilling
open WholeWhitneyCollar CollarFillingInsertion ManifoldRelativeImmersion
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts NormalTubeParallelTransversality
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {r s : ℝ} (O : Opens X)
  (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O)
  (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
  (a : NormalBall r) (b : NormalBall s)

/-- Only the genuine NORMAL PRODUCT source model is boundaryless. The actual
ambient X is not. Its open tube images are interior by the actual diffeomorphism. -/
theorem normalSlice_interior (u : CellBoundary 3) :
    JFour.IsInteriorPoint (normalSlice O T a u) := by
  have hi : NormalProductModel.IsInteriorPoint (a,u) := BoundarylessManifold.isInteriorPoint
  have ho : JFour.IsInteriorPoint (T (a,u)) :=
    ((T.isLocalDiffeomorph (a,u)).isInteriorPoint_iff (by simp)).mp hi
  exact JFour.isInteriorPoint_iff_isInteriorPoint_val.mp ho

/-- WholeCollar has no interior field in the actual API. Complete-boundary
interiority is instead DERIVED from its exact original edges and actual tubes. -/
theorem collar_frontier_interior (A : TubeArcData O T Q S a b)
    (C : WholeCollar O T Q S a b A) {z : Plane} (hz : z∈frontier lens) :
    JFour.IsInteriorPoint (C.map z) := by
  obtain ⟨t,ht | ht⟩ := frontier_lens_edges hz
  · rw [ht]
    change JFour.IsInteriorPoint (C.map (WholeWhitneyCollar.diam t))
    rw [C.left t t.property]
    obtain ⟨u,hu⟩ := A.left_sheet t
    rw [←hu]
    exact normalSlice_interior O T a u
  · rw [ht]
    change JFour.IsInteriorPoint (C.map (upper t))
    rw [C.right t t.property]
    obtain ⟨u,hu⟩ := A.right_sheet t
    rw [←hu]
    exact normalSlice_interior Q S b u

theorem exists_actual_interior_collar (A : TubeArcData O T Q S a b)
    (C : WholeCollar O T Q S a b A) (N : Set Plane)
    (hN : IsOpen N) (hf : frontier lens⊆N) (hNC : N⊆C.neighborhood) :
    ∃ M : Set Plane, IsOpen M ∧ frontier lens⊆M ∧ M⊆N ∧
      ∀ z∈M, JFour.IsInteriorPoint (C.map z) := by
  let M := N∩C.map ⁻¹' {x | JFour.IsInteriorPoint x}
  refine ⟨M,?_,?_,inter_subset_left,fun _ hz=>hz.2⟩
  · exact (C.smooth.continuousOn.mono hNC).isOpen_inter_preimage hN
      (JFour.isOpen_interior (n:=∞) (by simp))
  · intro z hz
    exact ⟨hf hz,collar_frontier_interior O T Q S a b A C hz⟩

end Poincare4D.ActualRelativeInteriorFilling
#print axioms Poincare4D.ActualRelativeInteriorFilling.exists_actual_interior_collar
