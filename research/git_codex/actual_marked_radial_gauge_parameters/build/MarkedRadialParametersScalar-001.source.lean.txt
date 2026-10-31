import MarkedRadialParametersTarget
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualMarkedRadialGaugeParameters
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling
open ActualOriginalSameCapBoundaryFrame ActualMarkedComparisonPhysicalRoom
open ActualOriginalMarkedBoundaryIsolation ActualOriginalMarkedBoundaryPlacement
open ActualOriginalMarkedBoundaryNonlinearOverlap ActualSameGMarkedRadialGauge
open ActualSameGNormalDiskRounding ActualParametricRadialShell

theorem clippedTime_continuous : Continuous clippedTime :=
  continuous_const.max (continuous_const.min continuous_id)

#check clippedTime_continuous

theorem clippedTime_bounds (t : ℝ) : clippedTime t∈Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

#check clippedTime_bounds

theorem clippedTime_on_unit (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : clippedTime t=t := by
  rw [clippedTime,min_eq_right ht.2,max_eq_right ht.1]

#check clippedTime_on_unit

theorem convex_scale_bounds (a n m M : ℝ) (ha : a∈Icc (0:ℝ) 1)
    (hn : m≤n ∧ n≤M) : min 1 m≤1+a*(n-1) ∧ 1+a*(n-1)≤max 1 M := by
  have hL1 : min 1 m≤1 := min_le_left _ _
  have hLn : min 1 m≤n := (min_le_right _ _).trans hn.1
  have hU1 : 1≤max 1 M := le_max_left _ _
  have hUn : n≤max 1 M := hn.2.trans (le_max_right _ _)
  have hOneA : 0≤1-a := sub_nonneg.mpr ha.2
  have heq : 1+a*(n-1)=(1-a)*1+a*n := by ring
  rw [heq]
  constructor
  · calc
      min 1 m=(1-a)*min 1 m+a*min 1 m := by ring
      _ ≤ (1-a)*1+a*n := add_le_add
        (mul_le_mul_of_nonneg_left hL1 hOneA) (mul_le_mul_of_nonneg_left hLn ha.1)
  · calc
      (1-a)*1+a*n ≤ (1-a)*max 1 M+a*max 1 M := add_le_add
        (mul_le_mul_of_nonneg_left hU1 hOneA) (mul_le_mul_of_nonneg_left hUn ha.1)
      _ = max 1 M := by ring

#check convex_scale_bounds

end Poincare4D.ActualMarkedRadialGaugeParameters
