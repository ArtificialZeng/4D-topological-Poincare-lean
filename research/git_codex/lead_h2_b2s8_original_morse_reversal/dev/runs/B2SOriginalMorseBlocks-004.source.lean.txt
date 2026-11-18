import B2SOriginalDualBoundary
import Mathlib.Topology.Algebra.Module.Equiv.Pi

noncomputable section
open scoped BigOperators

namespace Poincare4D.B2S

open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.Morse.CellAttachment

/-- Read each new coordinate from its old coordinate. The first block has length 5-k. -/
def reversedCoordinateIndex (k : ℕ) : Equiv.Perm (Fin 5) :=
  Equiv.addRight ⟨k % 5, Nat.mod_lt _ (by decide)⟩

private theorem reversedCoordinateIndex_val (k : ℕ) (i : Fin 5) :
    (reversedCoordinateIndex k i).val = (i.val + k % 5) % 5 := by
  exact Fin.val_add i ⟨k % 5, Nat.mod_lt _ (by decide)⟩

theorem reversedCoordinateIndex_negBlock {k : ℕ} (hk : k ≤ 5) (i : Fin (5-k)) :
    reversedCoordinateIndex k (negIdx (by omega) i) = posIdx hk i := by
  apply Fin.ext
  rw [reversedCoordinateIndex_val]
  change (i.val + k % 5) % 5 = k + i.val
  have hi := i.isLt
  omega

theorem reversedCoordinateIndex_posBlock {k : ℕ} (hk : k ≤ 5) (i : Fin (5-(5-k))) :
    reversedCoordinateIndex k (posIdx (by omega) i) =
      negIdx hk (finCongr (by omega) i) := by
  apply Fin.ext
  rw [reversedCoordinateIndex_val]
  change ((5-k) + i.val + k % 5) % 5 = i.val
  have hi := i.isLt
  omega

private theorem reversedCoordinateIndex_sign {k : ℕ} (hk : k ≤ 5) (i : Fin 5) :
    (reversedCoordinateIndex k i).val < k ↔ ¬ i.val < 5-k := by
  rw [reversedCoordinateIndex_val]
  have hi := i.isLt
  omega

def reversedCoordinates (k : ℕ) : (Fin 5 → ℝ) ≃L[ℝ] (Fin 5 → ℝ) :=
  ContinuousLinearEquiv.piCongrLeft ℝ (fun _ : Fin 5 => ℝ) (reversedCoordinateIndex k)

@[simp] theorem reversedCoordinates_apply (k : ℕ) (y : Fin 5 → ℝ) (i : Fin 5) :
    reversedCoordinates k y i = y ((reversedCoordinateIndex k).symm i) := by
  change (Equiv.piCongrLeft (fun _ : Fin 5 => ℝ) (reversedCoordinateIndex k) y) i = _
  simp [Equiv.piCongrLeft_apply_eq_cast]

@[simp] theorem reversedCoordinates_apply_at (k : ℕ) (y : Fin 5 → ℝ) (i : Fin 5) :
    reversedCoordinates k y (reversedCoordinateIndex k i) = y i := by simp

@[simp] theorem norm_reversedCoordinates (k : ℕ) (y : Fin 5 → ℝ) :
    ‖reversedCoordinates k y‖ = ‖y‖ := by
  apply le_antisymm
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg y)).2
      fun i => by simpa only [reversedCoordinates_apply] using norm_le_pi_norm y ((reversedCoordinateIndex k).symm i)
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
    intro i
    simpa only [reversedCoordinates_apply_at] using
      norm_le_pi_norm (reversedCoordinates k y) (reversedCoordinateIndex k i)

@[simp] theorem morseNorm_reversedCoordinates (k : ℕ) (y : Fin 5 → ℝ) :
    morseNorm 5 (reversedCoordinates k y) = morseNorm 5 y := by
  unfold morseNorm
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  change (∑ i : Fin 5, ‖reversedCoordinates k y i‖ ^ 2) = ∑ i : Fin 5, ‖y i‖ ^ 2
  simp only [reversedCoordinates_apply]
  exact (reversedCoordinateIndex k).symm.sum_comp (fun i => ‖y i‖ ^ 2)

/-- Evaluating the old normal height after rotating the blocks reflects the exact
quadratic expression, with the original factor 1/2. -/
theorem morseNormalForm_reversedCoordinates {k : ℕ} (hk : k ≤ 5)
    (c : ℝ) (y : Fin 5 → ℝ) :
    1 - morseNormalForm hk c (reversedCoordinates k y) =
      morseNormalForm (n := 5) (k := 5-k) (by omega) (1-c) y := by
  have hd : 5-k ≤ 5 := by omega
  let e : Fin k ≃ Fin (5-(5-k)) := finCongr (by omega)
  have hneg (i : Fin k) : reversedCoordinates k y (negIdx hk i) = y (posIdx hd (e i)) := by
    have hp : reversedCoordinateIndex k (posIdx hd (e i)) = negIdx hk i := by
      rw [reversedCoordinateIndex_posBlock hk]
      congr 1
    rw [← hp, reversedCoordinates_apply_at]
  have hpos (i : Fin (5-k)) : reversedCoordinates k y (posIdx hk i) = y (negIdx hd i) := by
    rw [← reversedCoordinateIndex_negBlock hk i, reversedCoordinates_apply_at]
  simp only [morseNormalForm,hneg,hpos]
  rw [e.sum_comp (fun i => -(y (posIdx hd i)) ^ 2)]
  simp only [Finset.sum_neg_distrib]
  ring

/-- The radial scalar stays fixed and the sign of each split coordinate flips. -/
theorem modelField_reversedCoordinates {k : ℕ} (hk : k ≤ 5)
    (r₀ : ℝ) (y : Fin 5 → ℝ) :
    reversedCoordinates k (ModelField.modelField (5-k) r₀ y) =
      -ModelField.modelField k r₀ (reversedCoordinates k y) := by
  have hθ : ModelField.theta r₀ (reversedCoordinates k y) = ModelField.theta r₀ y := by
    simp only [ModelField.theta, ModelField.thetaDen, ModelField.bump, morseNorm_reversedCoordinates]
  funext i
  obtain ⟨i,rfl⟩ := (reversedCoordinateIndex k).surjective i
  have hsign := reversedCoordinateIndex_sign hk i
  by_cases hi : i.val < 5-k
  · have hnot : ¬ (reversedCoordinateIndex k i).val < k := fun h => (hsign.mp h) hi
    simp only [reversedCoordinates_apply_at, ModelField.modelField, ModelField.modelDesc,
      Pi.smul_apply, Pi.neg_apply, hθ, hi, hnot, ite_true, ite_false, smul_neg, neg_neg]
  · have hold : (reversedCoordinateIndex k i).val < k := hsign.mpr hi
    simp only [reversedCoordinates_apply_at, ModelField.modelField, ModelField.modelDesc,
      Pi.smul_apply, Pi.neg_apply, hθ, hi, hold, ite_true, ite_false, smul_neg]

end Poincare4D.B2S
