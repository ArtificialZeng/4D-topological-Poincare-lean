import B2CHalfBirthAffine

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Topology
namespace Poincare4D.B2S.HalfBirth
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse NativeRelativeCriticalSwap

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

def writeBirth (y : E5) : HW :=
  let z := coordinates.symm y+shift
  lift (z.1,Set.projIcc (0:ℝ) 1 zero_le_one z.2)

theorem writeBirth_readBirth (x : HW) : writeBirth (readBirth x) = x := by
  unfold writeBirth readBirth
  rw [ContinuousLinearEquiv.symm_apply_apply,sub_add_cancel]
  change lift (x.val.1, Set.projIcc (0:ℝ) 1 zero_le_one x.val.2) = x
  rw [Set.projIcc_of_mem zero_le_one x.val.2.property]
  exact lift_val x

theorem readBirth_writeBirth (y : E5) (hy : y 0+y 1 ∈ Icc (0 : ℝ) 1) :
    readBirth (writeBirth y) = y := by
  change coordinates (((coordinates.symm y + shift).1,
    ((Set.projIcc (0:ℝ) 1 zero_le_one (coordinates.symm y+shift).2 : unitInterval):ℝ))-shift) = y
  have h : (coordinates.symm y+shift).2 = y 0+y 1 := add_zero _
  rw [Set.projIcc_of_mem zero_le_one (h.symm ▸ hy)]
  change coordinates ((coordinates.symm y+shift)-shift) = y
  rw [add_sub_cancel_right,ContinuousLinearEquiv.apply_symm_apply]

end Poincare4D.B2S.HalfBirth
