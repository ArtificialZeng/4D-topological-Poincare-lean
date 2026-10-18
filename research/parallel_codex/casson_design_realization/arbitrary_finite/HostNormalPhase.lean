import Poincare4D.FiniteCorrectedOuterMark
import Poincare4D.FiniteGeneratorCorridor

/-! An actual circle-valued phase on the finite host, with exact outer
degree and inner factors extending over the entire corresponding disk. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.CassonDesignRealization.ArbitraryFinite
open Set Metric Topology
open GlobalSelfPlumbing FiniteOuterTorusTwist
open FiniteKinkGeneratorTubes (blockCenter)
open scoped BigOperators ContinuousMap

variable {n : ℕ}

def phaseExponent (b : Bool) : ℤ := if b then -2 else 2

def HostBase (n : ℕ) : Set Plane :=
  {z | ‖z‖ ≤ FiniteKinkPorts.outerRadius n ∧ ∀ k : Fin n, 7 / 4 ≤ dist z (blockCenter k)}

private theorem norm_center (k : Fin n) : ‖blockCenter k‖ = 4 * (k.val : ℝ) := by
  rw [blockCenter, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
  exact mul_nonneg (by norm_num) (Nat.cast_nonneg k.val)

private theorem center_bound (k : Fin n) :
    ‖blockCenter k‖ < FiniteKinkPorts.outerRadius n - 1 := by
  have hk : (k.val : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
  rw [norm_center]
  dsimp [FiniteKinkPorts.outerRadius]
  linarith

private theorem center_separated (k j : Fin n) (hkj : k ≠ j) :
    4 ≤ dist (blockCenter k) (blockCenter j) := by
  rw [dist_eq_norm, blockCenter, blockCenter, ← Complex.ofReal_sub, Complex.norm_real]
  have hne : k.val ≠ j.val := fun h => hkj (Fin.ext h)
  rcases lt_or_gt_of_ne hne with h | h
  · have hh : (k.val : ℝ) + 1 ≤ j.val := by exact_mod_cast Nat.succ_le_of_lt h
    exact (by linarith : (4 : ℝ) ≤ -(4 * (k.val : ℝ) - 4 * j.val)).trans (neg_le_abs _)
  · have hh : (j.val : ℝ) + 1 ≤ k.val := by exact_mod_cast Nat.succ_le_of_lt h
    exact (by linarith : (4 : ℝ) ≤ 4 * (k.val : ℝ) - 4 * j.val).trans (le_abs_self _)

private def unitMap {X : Type*} [TopologicalSpace X] (f : C(X,Plane))
    (hf : ∀ x, f x ≠ 0) : C(X,Circle) :=
  ⟨fun x => ⟨‖f x‖⁻¹ • f x, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hf x))])⟩,
    ((f.continuous.norm.inv₀ (fun x => norm_ne_zero_iff.mpr (hf x))).smul
      f.continuous).subtype_mk _⟩

private def cut (n : ℕ) (z : Plane) : ℝ :=
  min 1 (max 0 (FiniteKinkPorts.outerRadius n - ‖z‖))

private theorem continuous_cut (n : ℕ) : Continuous (cut n) :=
  continuous_const.min (continuous_const.max (continuous_const.sub continuous_norm))

private theorem cut_nonneg (n : ℕ) (z : Plane) : 0 ≤ cut n z :=
  le_min (by norm_num) (le_max_left _ _)

private theorem cut_le_one (n : ℕ) (z : Plane) : cut n z ≤ 1 := min_le_left _ _

private theorem cut_inner {z : Plane} (hz : ‖z‖ ≤ FiniteKinkPorts.outerRadius n - 1) :
    cut n z = 1 := by
  apply min_eq_left
  exact le_trans (by linarith : (1 : ℝ) ≤ FiniteKinkPorts.outerRadius n - ‖z‖) (le_max_right _ _)

private theorem cut_outer {z : Plane} (hz : ‖z‖ = FiniteKinkPorts.outerRadius n) :
    cut n z = 0 := by simp [cut, hz]

private def factorVector (k : Fin n) : C(HostBase n,Plane) :=
  ⟨fun z => z.val - cut n z.val • blockCenter k,
    continuous_subtype_val.sub (((continuous_cut n).comp continuous_subtype_val).smul continuous_const)⟩

private theorem factorVector_ne_zero (k : Fin n) (z : HostBase n) : factorVector k z ≠ 0 := by
  intro h
  have he : z.val = cut n z.val • blockCenter k := sub_eq_zero.mp h
  by_cases hi : ‖z.val‖ ≤ FiniteKinkPorts.outerRadius n - 1
  · have hc := cut_inner hi
    rw [hc, one_smul] at he
    have hh := z.property.2 k
    rw [he, dist_self] at hh
    norm_num at hh
  · have hh : ‖z.val‖ ≤ ‖blockCenter k‖ := by
      calc
        ‖z.val‖ = ‖cut n z.val • blockCenter k‖ := congrArg norm he
        _ = cut n z.val * ‖blockCenter k‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (cut_nonneg _ _)]
        _ ≤ 1 * ‖blockCenter k‖ := mul_le_mul_of_nonneg_right (cut_le_one _ _) (norm_nonneg _)
        _ = ‖blockCenter k‖ := one_mul _
    exact hi (hh.trans (center_bound k).le)

private def factor (k : Fin n) : C(HostBase n,Circle) :=
  unitMap (factorVector k) (factorVector_ne_zero k)

def hostPhase (sign : Fin n → Bool) : C(HostBase n,Circle) :=
  ∏ k : Fin n, factor k ^ phaseExponent (sign k)

def outerHostPoint (z : sphere (0 : Plane) (FiniteKinkPorts.outerRadius n)) : HostBase n :=
  ⟨z, (mem_sphere_zero_iff_norm.mp z.property).le, fun k => by
    have ht := dist_triangle (0 : Plane) (blockCenter k) (z : Plane)
    have hz := mem_sphere_zero_iff_norm.mp z.property
    have hc := center_bound k
    rw [dist_eq_norm]
    have hk : (k.val : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
    rw [dist_zero_left, dist_zero_left, dist_comm (blockCenter k), norm_center] at ht
    rw [dist_eq_norm] at ht
    dsimp [FiniteKinkPorts.outerRadius] at hz hc
    linarith⟩

private theorem unit_sphere (z : sphere (0 : Plane) (FiniteKinkPorts.outerRadius n)) :
    ‖(z : Plane)‖⁻¹ • (z : Plane) =
      (phaseCoordinate (FiniteOuterCoordinates.circleCoordinate n z) : Plane) := by
  have he := congrArg (fun a : sphere (0 : Plane) (FiniteKinkPorts.outerRadius n) => (a : Plane))
    ((FiniteOuterCoordinates.circleCoordinate n).symm_apply_apply z)
  rw [FiniteOuterCoordinates.circleCoordinate_symm_coe] at he
  rw [mem_sphere_zero_iff_norm.mp z.property, ← he, smul_smul,
    inv_mul_cancel₀ (FiniteKinkPorts.outerRadius_pos n).ne', one_smul]
  rfl

private theorem exponent_sum (sign : Fin n → Bool) :
    ∑ k, phaseExponent (sign k) = -FiniteCorrectedOuterMark.correction sign := by
  calc
    ∑ k, phaseExponent (sign k) = ∑ k, (2 : ℤ) * (if sign k then -1 else 1) := by
      apply Finset.sum_congr rfl
      intro k _
      cases h : sign k <;> norm_num [phaseExponent, h]
    _ = 2 * ∑ k, (if sign k then -1 else 1 : ℤ) := (Finset.mul_sum _ _ _).symm
    _ = -FiniteCorrectedOuterMark.correction sign := by
      unfold FiniteCorrectedOuterMark.correction
      ring

private theorem prod_zpowers (c : Circle) (s : Finset (Fin n)) (e : Fin n → ℤ) :
    (∏ k ∈ s, c ^ e k) = c ^ (∑ k ∈ s, e k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add]

theorem hostPhase_outer (sign : Fin n → Bool)
    (z : sphere (0 : Plane) (FiniteKinkPorts.outerRadius n)) :
    hostPhase sign (outerHostPoint z) =
      phaseCoordinate (FiniteOuterCoordinates.circleCoordinate n z) ^
        (-FiniteCorrectedOuterMark.correction sign) := by
  have hf (k : Fin n) : factor k (outerHostPoint z) =
      phaseCoordinate (FiniteOuterCoordinates.circleCoordinate n z) := by
    apply Subtype.ext
    change ‖(z : Plane) - cut n z • blockCenter k‖⁻¹ •
      ((z : Plane) - cut n z • blockCenter k) = _
    rw [cut_outer (mem_sphere_zero_iff_norm.mp z.property), zero_smul, sub_zero]
    exact unit_sphere z
  simp only [hostPhase, ContinuousMap.prod_apply, ContinuousMap.zpow_apply, hf]
  rw [prod_zpowers, exponent_sum]

/-- Literal physical base parameter of the localized block's full disk. -/
def innerBase (k : Fin n) (z : Plane) : Plane := blockCenter k + (7 / 32 : ℝ) • z

private theorem inner_displacement_le (u : closedBall (0 : Plane) (FiniteKinkPorts.outerRadius 1)) :
    ‖(7 / 32 : ℝ) • (u : Plane)‖ ≤ 7 / 4 := by
  have hu : ‖(u : Plane)‖ ≤ 8 := by
    have h := mem_closedBall_zero_iff.mp u.property
    norm_num [FiniteKinkPorts.outerRadius] at h
    exact h
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 32)]
  linarith

private theorem inner_base_bound (k : Fin n)
    (u : closedBall (0 : Plane) (FiniteKinkPorts.outerRadius 1)) :
    ‖innerBase k u‖ ≤ FiniteKinkPorts.outerRadius n - 1 := by
  have h := norm_add_le (blockCenter k) ((7 / 32 : ℝ) • (u : Plane))
  have hu := inner_displacement_le u
  have hk : (k.val : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
  rw [norm_center] at h
  change ‖blockCenter k + (7 / 32 : ℝ) • (u : Plane)‖ ≤ 4 * ((n : ℝ) + 1) - 1
  linarith

private theorem inner_other_ne_zero (k j : Fin n) (hkj : k ≠ j)
    (u : closedBall (0 : Plane) (FiniteKinkPorts.outerRadius 1)) :
    innerBase k u - blockCenter j ≠ 0 := by
  intro h
  have he : innerBase k u = blockCenter j := sub_eq_zero.mp h
  have hs := center_separated k j hkj
  have hu := inner_displacement_le u
  have hd : blockCenter k - blockCenter j = -((7 / 32 : ℝ) • (u : Plane)) := by
    rw [← he]
    dsimp [innerBase]
    abel
  rw [dist_eq_norm, hd, norm_neg] at hs
  linarith

private def innerOtherUnit (k j : Fin n) (hkj : k ≠ j) :
    C(closedBall (0 : Plane) (FiniteKinkPorts.outerRadius 1),Circle) :=
  unitMap ⟨fun u => innerBase k u - blockCenter j,
    (continuous_const.add (continuous_subtype_val.const_smul (7 / 32 : ℝ))).sub continuous_const⟩
    (inner_other_ne_zero k j hkj)

/-- The remaining factors are an actual continuous phase on the whole
closed block disk; their denominators never vanish there. -/
def innerPhaseExtension (sign : Fin n → Bool) (k : Fin n) :
    C(closedBall (0 : Plane) (FiniteKinkPorts.outerRadius 1),Circle) := by
  classical
  exact ∏ j : Fin n, if h : j = k then 1 else innerOtherUnit k j (Ne.symm h) ^ phaseExponent (sign j)

private theorem inner_boundary_distance (k : Fin n)
    (z : sphere (0 : Plane) (FiniteKinkPorts.outerRadius 1)) :
    dist (innerBase k z) (blockCenter k) = 7 / 4 := by
  rw [dist_eq_norm]
  have he : innerBase k z - blockCenter k = (7 / 32 : ℝ) • (z : Plane) := by
    simp [innerBase]
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 32),
    mem_sphere_zero_iff_norm.mp z.property]
  norm_num [FiniteKinkPorts.outerRadius]

def innerHostPoint (k : Fin n) (z : sphere (0 : Plane) (FiniteKinkPorts.outerRadius 1)) :
    HostBase n :=
  ⟨innerBase k z, (inner_base_bound k ⟨z,sphere_subset_closedBall z.property⟩).trans (by linarith),
    fun j => by
      by_cases h : k = j
      · subst j
        exact (inner_boundary_distance k z).ge
      · have ht := dist_triangle (blockCenter k) (innerBase k z) (blockCenter j)
        have hs := center_separated k j h
        have hd : dist (blockCenter k) (innerBase k z) = 7 / 4 :=
          (dist_comm _ _).trans (inner_boundary_distance k z)
        rw [hd] at ht
        linarith⟩

private theorem inner_factor_self (k : Fin n)
    (z : sphere (0 : Plane) (FiniteKinkPorts.outerRadius 1)) :
    factor k (innerHostPoint k z) = phaseCoordinate (FiniteOuterCoordinates.circleCoordinate 1 z) := by
  apply Subtype.ext
  change ‖innerBase k z - cut n (innerBase k z) • blockCenter k‖⁻¹ •
    (innerBase k z - cut n (innerBase k z) • blockCenter k) = _
  rw [cut_inner (inner_base_bound k ⟨z,sphere_subset_closedBall z.property⟩), one_smul]
  have he : innerBase k z - blockCenter k = (7 / 32 : ℝ) • (z : Plane) := by simp [innerBase]
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 32), smul_smul]
  have hn : ‖(z : Plane)‖ ≠ 0 := by
    rw [mem_sphere_zero_iff_norm.mp z.property]
    exact (FiniteKinkPorts.outerRadius_pos 1).ne'
  have hh : ((7 / 32 : ℝ) * ‖(z : Plane)‖)⁻¹ * (7 / 32) = ‖(z : Plane)‖⁻¹ := by
    field_simp
  rw [hh]
  exact unit_sphere z

theorem hostPhase_inner (sign : Fin n → Bool) (k : Fin n)
    (z : sphere (0 : Plane) (FiniteKinkPorts.outerRadius 1)) :
    hostPhase sign (innerHostPoint k z) =
      phaseCoordinate (FiniteOuterCoordinates.circleCoordinate 1 z) ^ phaseExponent (sign k) *
        innerPhaseExtension sign k ⟨z,sphere_subset_closedBall z.property⟩ := by
  classical
  have hf (j : Fin n) (hj : j ≠ k) : factor j (innerHostPoint k z) =
      innerOtherUnit k j (Ne.symm hj) ⟨z,sphere_subset_closedBall z.property⟩ := by
    apply Subtype.ext
    change ‖innerBase k z - cut n (innerBase k z) • blockCenter j‖⁻¹ •
      (innerBase k z - cut n (innerBase k z) • blockCenter j) = _
    rw [cut_inner (inner_base_bound k ⟨z,sphere_subset_closedBall z.property⟩), one_smul]
    rfl
  simp only [hostPhase, innerPhaseExtension, ContinuousMap.prod_apply, ContinuousMap.zpow_apply]
  rw [← Finset.mul_prod_erase Finset.univ (fun j => factor j (innerHostPoint k z) ^ phaseExponent (sign j))
    (Finset.mem_univ k), inner_factor_self]
  congr 1
  rw [← Finset.mul_prod_erase Finset.univ
    (fun j => (if h : j = k then (1 : C(closedBall (0 : Plane) (FiniteKinkPorts.outerRadius 1),Circle))
      else innerOtherUnit k j (Ne.symm h) ^ phaseExponent (sign j)) ⟨z,sphere_subset_closedBall z.property⟩)
    (Finset.mem_univ k)]
  simp only [dite_true, ContinuousMap.one_apply, one_mul]
  apply Finset.prod_congr rfl
  intro j hj
  have hjk := (Finset.mem_erase.mp hj).1
  rw [dite_eq_right hjk, ContinuousMap.zpow_apply, hf j hjk]

theorem phaseExponent_eq_neg_correction_one (b : Bool) :
    phaseExponent b = -FiniteCorrectedOuterMark.correction (fun _ : Fin 1 => b) := by
  cases b <;> norm_num [phaseExponent, FiniteCorrectedOuterMark.correction]

end Poincare4D.CassonDesignRealization.ArbitraryFinite
