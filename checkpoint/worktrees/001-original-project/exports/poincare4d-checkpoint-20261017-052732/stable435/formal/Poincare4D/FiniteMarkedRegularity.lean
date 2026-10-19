import Poincare4D.FiniteMarkedField

/-! The marked field preserves the actual complete zero set and every
derivative germ. Its finite regular index is therefore computed, rather
than imposed as a boundary condition. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.FiniteMarkedSection
open Set Metric Topology Function
open GlobalSelfPlumbing (Plane normalRadius)
open GlobalPlumbingPushOff (NormalDisk)
open FiniteKinkPorts (Label outerRadius)
open FiniteCorrectedSection (zeroPoint)
open scoped BigOperators
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup NormedSpace.toModule
  AddCommGroup.toAddCommMonoid
variable {n : ℕ}

theorem zeroSet_eq_range (sign : Fin n → Bool) (w : Plane) (hw : w ≠ 0) :
    ComplexNormalIndex.zeroSet (outerRadius n) (normalField sign w) = range (zeroPoint (n := n)) := by
  ext z
  constructor
  · intro hz
    obtain ⟨a, ha⟩ := (normalField_eq_zero_iff sign w hw z).mp hz.2
    exact ⟨a, ha.symm⟩
  · rintro ⟨a, rfl⟩
    exact ⟨ball_subset_closedBall (FiniteCorrectedSection.zeroPoint_mem_interior a),
      (normalField_eq_zero_iff sign w hw _).mpr ⟨a, rfl⟩⟩

theorem finite_zeroSet (sign : Fin n → Bool) (w : Plane) (hw : w ≠ 0) :
    (ComplexNormalIndex.zeroSet (outerRadius n) (normalField sign w)).Finite := by
  rw [zeroSet_eq_range sign w hw]
  exact finite_range _

theorem ncard_zeroSet (sign : Fin n → Bool) (w : Plane) (hw : w ≠ 0) :
    (ComplexNormalIndex.zeroSet (outerRadius n) (normalField sign w)).ncard = 2 * n := by
  rw [zeroSet_eq_range sign w hw, ncard_range_of_injective FiniteCorrectedSection.zeroPoint_injective]
  simp [Nat.mul_comm]

theorem boundary_nonzero (sign : Fin n → Bool) (w : Plane) (hw : w ≠ 0)
    (z : Plane) (hz : z ∈ sphere (0 : Plane) (outerRadius n)) : normalField sign w z ≠ 0 := by
  intro h
  obtain ⟨a, rfl⟩ := (normalField_eq_zero_iff sign w hw z).mp h
  exact (ne_of_lt (mem_ball_zero_iff.mp (FiniteCorrectedSection.zeroPoint_mem_interior a)))
    (mem_sphere_zero_iff_norm.mp hz)

theorem hasFDerivAt_normalField_zero (sign : Fin n → Bool) (w : Plane) (a : Label n) :
    HasFDerivAt (normalField sign w)
      (NormalSectionLocalIndices.normalDerivative (sign a.1)
        (FiniteCorrectedSection.coefficient sign w a) (NormalSectionZeros.zeroPoint a.2))
      (zeroPoint a) :=
  (FiniteCorrectedSection.hasFDerivAt_normalField_zero sign w a).congr_of_eventuallyEq
    (normalField_eventuallyEq_old sign w a)

theorem fderiv_normalField_zero (sign : Fin n → Bool) (w : Plane) (a : Label n) :
    fderiv ℝ (normalField sign w) (zeroPoint a) =
      fderiv ℝ (FiniteCorrectedSection.normalField sign w) (zeroPoint a) := by
  rw [(hasFDerivAt_normalField_zero sign w a).fderiv,
    (FiniteCorrectedSection.hasFDerivAt_normalField_zero sign w a).fderiv]

theorem det_normalField_zero_ne (sign : Fin n → Bool) (w : Plane) (hw : w ≠ 0) (a : Label n) :
    (fderiv ℝ (normalField sign w) (zeroPoint a)).toLinearMap.det ≠ 0 := by
  rw [fderiv_normalField_zero]
  exact FiniteCorrectedSection.det_normalField_zero_ne sign w hw a

theorem sign_det_normalField_zero (sign : Fin n → Bool) (w : Plane) (hw : w ≠ 0) (a : Label n) :
    (SignType.sign (fderiv ℝ (normalField sign w) (zeroPoint a)).toLinearMap.det : ℤ) =
      if sign a.1 then 1 else -1 := by
  rw [fderiv_normalField_zero]
  exact FiniteCorrectedSection.sign_det_normalField_zero sign w hw a

theorem differentiableAt_zeros (sign : Fin n → Bool) (w : Plane) (hw : w ≠ 0)
    (z : Plane) (hz : z ∈ ComplexNormalIndex.zeroSet (outerRadius n) (normalField sign w)) :
    DifferentiableAt ℝ (normalField sign w) z := by
  obtain ⟨a, rfl⟩ := (normalField_eq_zero_iff sign w hw z).mp hz.2
  exact (hasFDerivAt_normalField_zero sign w a).differentiableAt

theorem det_zeros_ne (sign : Fin n → Bool) (w : Plane) (hw : w ≠ 0)
    (z : Plane) (hz : z ∈ ComplexNormalIndex.zeroSet (outerRadius n) (normalField sign w)) :
    (fderiv ℝ (normalField sign w) z).toLinearMap.det ≠ 0 := by
  obtain ⟨a, rfl⟩ := (normalField_eq_zero_iff sign w hw z).mp hz.2
  exact det_normalField_zero_ne sign w hw a

def zeroSetEquiv (sign : Fin n → Bool) (w : Plane) (hw : w ≠ 0) :
    Label n ≃ ComplexNormalIndex.zeroSet (outerRadius n) (normalField sign w) :=
  Equiv.ofBijective (fun a => ⟨zeroPoint a,
    ball_subset_closedBall (FiniteCorrectedSection.zeroPoint_mem_interior a),
    (normalField_eq_zero_iff sign w hw _).mpr ⟨a, rfl⟩⟩) (by
      constructor
      · intro a b h
        exact FiniteCorrectedSection.zeroPoint_injective (congrArg Subtype.val h)
      · intro z
        obtain ⟨a, ha⟩ := (normalField_eq_zero_iff sign w hw z).mp z.property.2
        exact ⟨a, Subtype.ext ha.symm⟩)

theorem normalIndex_eq_sum (sign : Fin n → Bool) (w : Plane) (hw : w ≠ 0) :
    ComplexNormalIndex.normalIndex (outerRadius n) (normalField sign w) =
      ∑ k : Fin n, (if sign k then (2 : ℤ) else -2) := by
  calc
    _ = ∑ᶠ a : Label n, ComplexNormalIndex.zeroSign (normalField sign w) (zeroPoint a) :=
      (finsum_comp_equiv (zeroSetEquiv sign w hw)
        (f := fun z : ComplexNormalIndex.zeroSet (outerRadius n) (normalField sign w) =>
          ComplexNormalIndex.zeroSign (normalField sign w) z)).symm
    _ = ∑ a : Label n, (if sign a.1 then (1 : ℤ) else -1) := by
      simp only [ComplexNormalIndex.zeroSign, sign_det_normalField_zero sign w hw,
        finsum_eq_sum_of_fintype]
    _ = ∑ k : Fin n, (if sign k then (2 : ℤ) else -2) := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro k _
      simp only [Fintype.sum_bool]
      cases sign k <;> norm_num

theorem normalIndex_eq_signed_sum (sign : Fin n → Bool) (w : Plane) (hw : w ≠ 0) :
    ComplexNormalIndex.normalIndex (outerRadius n) (normalField sign w) =
      (-2 : ℤ) * ∑ k : Fin n, (if sign k then (-1 : ℤ) else 1) := by
  rw [normalIndex_eq_sum sign w hw, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  cases sign k <;> norm_num

theorem normalField_bounded (sign : Fin n → Bool) (w : NormalDisk) (z : Plane) :
    ‖normalField sign w z‖ ≤ normalRadius :=
  (norm_normalField_le sign w z).trans (mem_closedBall_zero_iff.mp w.property)

end Poincare4D.FiniteMarkedSection
