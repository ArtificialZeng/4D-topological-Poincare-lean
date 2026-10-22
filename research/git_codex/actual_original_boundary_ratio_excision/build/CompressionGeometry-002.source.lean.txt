import BoundaryTrace
noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology unitInterval
open scoped Classical
namespace Poincare4D.ActualOriginalBoundaryRatioExcision
open ActualIntegerFramingObstruction ActualWhitneyCircle

def compressedTime (τ ε : ℝ) (t : I) : I :=
  projIcc 0 1 zero_le_one (((circleTime (sourceCircle t):ℝ)-1/2)/ε+τ)

theorem circleTime_continuous : Continuous circleTime := by
  unfold circleTime
  exact continuous_projIcc.comp ((Complex.continuous_re.comp continuous_subtype_val).add
    continuous_const |>.div_const 2)

theorem compressedTime_continuous (τ ε : ℝ) : Continuous (compressedTime τ ε) := by
  unfold compressedTime
  exact continuous_projIcc.comp (((continuous_subtype_val.comp
    (circleTime_continuous.comp sourceCircle_continuous)).sub continuous_const).div_const ε
    |>.add continuous_const)

@[simp] theorem circleTime_unit : circleTime (1:Circle)=1 := by
  norm_num [circleTime]

@[simp] theorem circleTime_half : circleTime (sourceCircle halfI)=0 := by
  unfold circleTime
  rw [sourceCircle_half_re]
  norm_num

theorem compressedTime_zero (τ ε : ℝ) (he : 0<ε)
    (hupper : 1/2+ε*(1-τ)<1) : compressedTime τ ε 0=1 := by
  unfold compressedTime
  rw [sourceCircle_zero,circleTime_unit]
  apply projIcc_of_right_le
  change 1≤(1-1/2)/ε+τ
  have hq : 1-τ≤(1-1/2)/ε := (le_div_iff₀ he).mpr (by nlinarith)
  linarith

theorem compressedTime_half (τ ε : ℝ) (he : 0<ε)
    (hlower : 0<1/2-ε*τ) : compressedTime τ ε halfI=0 := by
  unfold compressedTime
  rw [circleTime_half]
  apply projIcc_of_le_left
  change (0-1/2)/ε+τ≤0
  have hq : (0-1/2)/ε≤ -τ := (div_le_iff₀ he).mpr (by nlinarith)
  linarith

end Poincare4D.ActualOriginalBoundaryRatioExcision
