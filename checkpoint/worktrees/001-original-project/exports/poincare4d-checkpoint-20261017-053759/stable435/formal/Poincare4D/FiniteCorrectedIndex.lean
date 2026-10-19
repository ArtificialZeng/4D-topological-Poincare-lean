import Poincare4D.FiniteCorrectedDerivatives
import Mathlib.Algebra.BigOperators.Finprod

/-! The genuine normal index is computed by summing actual determinant
signs over the actual finite zero-set subtype. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.FiniteCorrectedSection
open Set Metric Topology Function
open GlobalSelfPlumbing (Plane normalRadius)
open GlobalPlumbingPushOff (NormalDisk)
open FiniteKinkPorts (Label outerRadius)
open scoped BigOperators
variable {n : ℕ}

def zeroSetEquiv (sign : Fin n → Bool) (w : Plane) (hw : w ≠ 0) :
    Label n ≃ ComplexNormalIndex.zeroSet (outerRadius n) (normalField sign w) :=
  Equiv.ofBijective (fun a => ⟨zeroPoint a,
    ball_subset_closedBall (zeroPoint_mem_interior a),
    (normalField_eq_zero_iff sign w hw _).mpr ⟨a,rfl⟩⟩) (by
      constructor
      · intro a b h
        exact zeroPoint_injective (congrArg Subtype.val h)
      · intro z
        obtain ⟨a,ha⟩ := (normalField_eq_zero_iff sign w hw z).mp z.property.2
        exact ⟨a,Subtype.ext ha.symm⟩)

@[simp] theorem zeroSetEquiv_apply (sign : Fin n → Bool) (w : Plane) (hw : w ≠ 0) (a : Label n) :
    ((zeroSetEquiv sign w hw a : ComplexNormalIndex.zeroSet (outerRadius n) (normalField sign w)) : Plane) =
      zeroPoint a := rfl

theorem differentiableAt_zeros (sign : Fin n → Bool) (w : Plane) (hw : w ≠ 0)
    (z : Plane) (hz : z ∈ ComplexNormalIndex.zeroSet (outerRadius n) (normalField sign w)) :
    DifferentiableAt ℝ (normalField sign w) z := by
  obtain ⟨a,rfl⟩ := (normalField_eq_zero_iff sign w hw z).mp hz.2
  exact (hasFDerivAt_normalField_zero sign w a).differentiableAt

theorem det_zeros_ne (sign : Fin n → Bool) (w : Plane) (hw : w ≠ 0)
    (z : Plane) (hz : z ∈ ComplexNormalIndex.zeroSet (outerRadius n) (normalField sign w)) :
    (fderiv ℝ (normalField sign w) z).toLinearMap.det ≠ 0 := by
  obtain ⟨a,rfl⟩ := (normalField_eq_zero_iff sign w hw z).mp hz.2
  exact det_normalField_zero_ne sign w hw a

theorem normalIndex_eq_sum (sign : Fin n → Bool) (w : Plane) (hw : w ≠ 0) :
    ComplexNormalIndex.normalIndex (outerRadius n) (normalField sign w) =
      ∑ k : Fin n, (if sign k then (2 : ℤ) else -2) := by
  calc
    _ = ∑ᶠ a : Label n, ComplexNormalIndex.zeroSign (normalField sign w) (zeroPoint a) :=
      (finsum_comp_equiv (zeroSetEquiv sign w hw)
        (f := fun z : ComplexNormalIndex.zeroSet (outerRadius n) (normalField sign w) =>
          ComplexNormalIndex.zeroSign (normalField sign w) z)).symm
    _ = ∑ a : Label n, (if sign a.1 then (1 : ℤ) else -1) := by
      simp only [ComplexNormalIndex.zeroSign,sign_det_normalField_zero sign w hw,
        finsum_eq_sum_of_fintype]
    _ = ∑ k : Fin n, (if sign k then (2 : ℤ) else -2) := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro k _
      simp only [Fintype.sum_bool]
      cases sign k <;> norm_num

/-- Cancellation index required by the actual finite signed crossing sum.
Its value is derived from the preceding actual zero determinant sum. -/
theorem normalIndex_eq_signed_sum (sign : Fin n → Bool) (w : Plane) (hw : w ≠ 0) :
    ComplexNormalIndex.normalIndex (outerRadius n) (normalField sign w) =
      (-2 : ℤ) * ∑ k : Fin n, (if sign k then (-1 : ℤ) else 1) := by
  rw [normalIndex_eq_sum sign w hw,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  cases sign k <;> norm_num

theorem normalField_bounded (sign : Fin n → Bool) (w : NormalDisk) (z : Plane) :
    ‖normalField sign w z‖ ≤ normalRadius :=
  (norm_normalField_le sign w z).trans (mem_closedBall_zero_iff.mp w.property)

theorem normalIndex_normalDisk (sign : Fin n → Bool) (w : NormalDisk) (hw : (w : Plane) ≠ 0) :
    ComplexNormalIndex.normalIndex (outerRadius n) (normalField sign w) =
      (-2 : ℤ) * ∑ k : Fin n, (if sign k then (-1 : ℤ) else 1) :=
  normalIndex_eq_signed_sum sign w hw

theorem normalIndex_zero_kinks (sign : Fin 0 → Bool) (w : Plane) (hw : w ≠ 0) :
    ComplexNormalIndex.normalIndex (outerRadius 0) (normalField sign w) = 0 := by
  rw [normalIndex_eq_sum sign w hw]
  simp

theorem ncard_zeroSet (sign : Fin n → Bool) (w : Plane) (hw : w ≠ 0) :
    (ComplexNormalIndex.zeroSet (outerRadius n) (normalField sign w)).ncard = 2 * n := by
  rw [zeroSet_eq_range sign w hw, ncard_range_of_injective zeroPoint_injective]
  simp [Nat.mul_comm]

end Poincare4D.FiniteCorrectedSection
