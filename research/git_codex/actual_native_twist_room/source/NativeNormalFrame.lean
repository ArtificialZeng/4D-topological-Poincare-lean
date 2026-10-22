import NativeTwistRoomTarget
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace InnerProductSpace
namespace Poincare4D.ActualNativeTwistRoom
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar NormalTubeParallelTransversality

def normalColumns (n : E2) : Plane →L[ℝ] E2 :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight n+
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (normalQuarterTurn n)

theorem normalColumns_apply (n : E2) (z : Plane) : normalColumns n z=z.1 • n+z.2 • normalQuarterTurn n := rfl

theorem normalQuarterTurn_square (n : E2) : normalQuarterTurn (normalQuarterTurn n)= -n := by
  ext i
  fin_cases i <;> simp [normalQuarterTurn]

theorem normalQuarterTurn_orthogonal (n : E2) : ⟪n,normalQuarterTurn n⟫_ℝ=0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [normalQuarterTurn]
  change -(n 1*n 0)+n 0*n 1=0
  ring

theorem normalColumns_injective {n : E2} (hn : n≠0) : Injective (normalColumns n) := by
  have hJ : normalQuarterTurn n≠0 := by
    intro he
    have hh := congrArg normalQuarterTurn he
    have hzero : normalQuarterTurn (0:E2)=0 := by ext i; fin_cases i <;> simp [normalQuarterTurn]
    rw [normalQuarterTurn_square,hzero] at hh
    exact hn (neg_eq_zero.mp hh)
  have horth : ⟪normalQuarterTurn n,n⟫_ℝ=0 := by rw [real_inner_comm]; exact normalQuarterTurn_orthogonal n
  intro z w he
  have hx := congrArg (fun v : E2=>⟪n,v⟫_ℝ) he
  have hy := congrArg (fun v : E2=>⟪normalQuarterTurn n,v⟫_ℝ) he
  simp only [normalColumns_apply,inner_add_right,real_inner_smul_right,normalQuarterTurn_orthogonal,
    horth,mul_zero,add_zero,zero_add,real_inner_self_eq_norm_sq] at hx hy
  apply Prod.ext
  · exact (mul_right_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hn))) hx
  · exact (mul_right_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hJ))) hy

def normalFrame (n : E2) (hn : n≠0) : Plane ≃L[ℝ] E2 :=
  ((normalColumns n).toLinearMap.linearEquivOfInjective (normalColumns_injective hn)
    (by simp [Plane,ActualSmoothMorseNormalProducts.E2])).toContinuousLinearEquiv

@[simp] theorem normalFrame_apply (n : E2) (hn : n≠0) (z : Plane) : normalFrame n hn z=z.1 • n+z.2 • normalQuarterTurn n := rfl
end Poincare4D.ActualNativeTwistRoom
