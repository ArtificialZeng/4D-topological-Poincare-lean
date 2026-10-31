import GlobalSignedPushOffTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualSameGGlobalSignedPushOff
open Set Function Metric Topology
open scoped Manifold ContDiff BigOperators
open ManifoldRelativeImmersion ActualImmersionNormalFrame ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling
open ActualTriangularPlumbingIsotopy ActualSameGGlobalPushOff ActualSameGPushOffNativeSign

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {cap : ℂ → X} {P : IsolatedDoublePointPacket cap unitDisk}
  {G : CompatiblePlumbingData cap unitDisk P}

/-- Every primitive native numeric bound comes from the SAME actual global
packet's cells and epsilon. No intersection or sign success input is added. -/
theorem nativePushBounds_of_global (D : SameGGlobalPushOffData G) (δ : ℂ)
    (hd : δ ∈ ball (0 : ℂ) D.epsilon) (hn : δ ≠ 0) (i : P.representatives) :
    NativePushBounds G i δ := by
  have hdc : δ ∈ ball (0 : ℂ) D.cells.epsilon :=
    ball_subset_ball D.epsilon_lt_cells.le hd
  refine ⟨hn,?_,?_,?_,?_,?_⟩
  · exact (mem_ball_zero_iff.mp hd).trans D.epsilon_lt_rho
  · exact (mem_ball_zero_iff.mp (D.cells.left_offset_small i δ hdc)).trans
      D.cells.s_lt_delta
  · exact (mem_ball_zero_iff.mp (D.cells.right_offset_small i δ hdc)).trans
      D.cells.s_lt_delta
  · exact mem_ball_zero_iff.mp (D.cells.left_opposite_small i δ hdc)
  · exact mem_ball_zero_iff.mp (D.cells.right_opposite_small i δ hdc)

end Poincare4D.ActualSameGGlobalSignedPushOff
#print axioms Poincare4D.ActualSameGGlobalSignedPushOff.nativePushBounds_of_global
