import Submission.P4D.Port436
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Sard's Theorem, Transversality, Morse Perturbations, and 4D Generic Immersions

This file establishes the smooth differential topology foundation on Euclidean spaces
`Euc n := EuclideanSpace ℝ (Fin n)` needed for 4D/5D smooth topology:

1. **Equal-dimension and lower-to-higher Sard's theorems** (`volume_image_critical_eq_zero`,
   `exists_small_regular_value`, `volume_image_eq_zero_of_lt`, `exists_small_avoiding_image_of_lt`).
2. **Regular preimages, transversality, finite intersections, and signed intersection numbers**
   (`regular_preimage_discrete`, `regular_preimage_finite_of_isCompact`, `IsTransverseAt`,
   `exists_small_translation_transverse`, `finite_transverse_intersections`, `transverseSign`,
   `intersectionNumber`, and Koszul/4D symmetry `intersectionNumber_swap`,
   `intersectionNumber_swap_4d`).
3. **Morse perturbation theorem in `ℝ^n`** (`IsCriticalPoint`, `IsNondegenerateCriticalPoint`,
   `IsMorseOn`, `morse_critical_points_discrete`, `morse_critical_points_finite_of_isCompact`,
   `exists_small_linear_morse_perturbation`).
4. **Immersions, 4D self-transverse double points, and triple-point avoidance**
   (`immersion_locally_injective`, `immersion_uniform_separation_of_isCompact`,
   `generic_immersion_double_points_finite`, `self_transverse_double_points_finite`,
   `exists_small_perturbation_no_triple_points_4d`,
   `exists_small_translation_avoiding_double_points_4d`).
-/

set_option autoImplicit false

open scoped Topology BigOperators
open MeasureTheory Set Filter

namespace Poincare4DModern.DiffTop

/-- Standard `n`-dimensional Euclidean space `ℝ^n`. -/
abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! ### Section 0: Linear Algebra & Euclidean Splitting Helpers -/

section Helpers

lemma det_ne_zero_iff_bijective {n : ℕ} (A : Euc n →L[ℝ] Euc n) :
    LinearMap.det A.toLinearMap ≠ 0 ↔ Function.Bijective A := by
  constructor
  · intro hdet
    have hunit : IsUnit A.toLinearMap :=
      (LinearMap.isUnit_iff_isUnit_det A.toLinearMap).2 (isUnit_iff_ne_zero.2 hdet)
    exact (Module.End.isUnit_iff A.toLinearMap).1 hunit
  · intro hbij
    have hunit : IsUnit A.toLinearMap := (Module.End.isUnit_iff A.toLinearMap).2 hbij
    exact ((LinearMap.isUnit_iff_isUnit_det A.toLinearMap).1 hunit).ne_zero

lemma det_ne_zero_iff_injective {n : ℕ} (A : Euc n →L[ℝ] Euc n) :
    LinearMap.det A.toLinearMap ≠ 0 ↔ Function.Injective A := by
  rw [det_ne_zero_iff_bijective]
  exact ⟨fun h => h.1, fun hinj => ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩⟩

lemma det_ne_zero_iff_surjective {n : ℕ} (A : Euc n →L[ℝ] Euc n) :
    LinearMap.det A.toLinearMap ≠ 0 ↔ Function.Surjective A := by
  rw [det_ne_zero_iff_bijective]
  exact ⟨fun h => h.2, fun hsurj => ⟨LinearMap.injective_iff_surjective.2 hsurj, hsurj⟩⟩

lemma det_ne_zero_iff_range_eq_top {n : ℕ} (A : Euc n →L[ℝ] Euc n) :
    LinearMap.det A.toLinearMap ≠ 0 ↔ LinearMap.range A.toLinearMap = ⊤ := by
  rw [det_ne_zero_iff_surjective, LinearMap.range_eq_top]
  rfl

/-- Upgrade an endomorphism of `Euc n` with nonzero determinant to a continuous linear equivalence. -/
noncomputable def continuousLinearEquivOfDetNeZero {n : ℕ} (A : Euc n →L[ℝ] Euc n)
    (hA : LinearMap.det A.toLinearMap ≠ 0) : Euc n ≃L[ℝ] Euc n :=
  (LinearEquiv.ofBijective A.toLinearMap ((det_ne_zero_iff_bijective A).1 hA)).toContinuousLinearEquiv

@[simp]
lemma continuousLinearEquivOfDetNeZero_coe {n : ℕ} (A : Euc n →L[ℝ] Euc n)
    (hA : LinearMap.det A.toLinearMap ≠ 0) :
    (continuousLinearEquivOfDetNeZero A hA : Euc n →L[ℝ] Euc n) = A := by
  ext x
  rfl

/-- Coordinate projection `Euc n →L[ℝ] Euc m` for `m ≤ n`. -/
noncomputable def projEucOfLe {m n : ℕ} (h : m ≤ n) : Euc n →L[ℝ] Euc m :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 (fun i : Fin m => x (Fin.castLE h i))
      map_add' := fun x y => by ext i; rfl
      map_smul' := fun c x => by ext i; rfl }

@[simp]
lemma projEucOfLe_apply {m n : ℕ} (h : m ≤ n) (x : Euc n) (i : Fin m) :
    projEucOfLe h x i = x (Fin.castLE h i) := rfl

lemma projEucOfLe_surjective {m n : ℕ} (h : m ≤ n) :
    Function.Surjective (projEucOfLe h) := by
  intro y
  refine ⟨WithLp.toLp 2 (fun j : Fin n => if hj : j.1 < m then y ⟨j.1, hj⟩ else 0), ?_⟩
  ext i
  simp [projEucOfLe_apply, i.2]

lemma projEucOfLe_exists_ker_ne_zero {m n : ℕ} (hmn : m < n) :
    ∃ v : Euc n, v ≠ 0 ∧ projEucOfLe hmn.le v = 0 := by
  refine ⟨EuclideanSpace.single ⟨m, hmn⟩ (1 : ℝ), ?_, ?_⟩
  · intro hv
    have h1 : (EuclideanSpace.single ⟨m, hmn⟩ (1 : ℝ) : Euc n) ⟨m, hmn⟩ = 0 := by
      rw [hv]; rfl
    simp [EuclideanSpace.single] at h1
  · ext i
    have hne : (Fin.castLE hmn.le i : Fin n) ≠ ⟨m, hmn⟩ := by
      intro heq
      have hval : (i : ℕ) = m := congrArg Fin.val heq
      exact Nat.ne_of_lt i.2 hval
    simp [projEucOfLe_apply, EuclideanSpace.single, hne]

/-- Continuous linear equivalence `(Euc m₁ × Euc m₂) ≃L[ℝ] Euc n` for `m₁ + m₂ = n`. -/
noncomputable def prodEucEquiv {m₁ m₂ n : ℕ} (h : m₁ + m₂ = n) :
    (Euc m₁ × Euc m₂) ≃L[ℝ] Euc n :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => WithLp.toLp 2 (fun i : Fin n =>
        Fin.addCases (fun a => p.1 a) (fun b => p.2 b) (Fin.cast h.symm i))
      invFun := fun z =>
        (WithLp.toLp 2 (fun a : Fin m₁ => z (Fin.cast h (Fin.castAdd m₂ a))),
         WithLp.toLp 2 (fun b : Fin m₂ => z (Fin.cast h (Fin.natAdd m₁ b))))
      map_add' := fun p q => by
        ext i
        obtain ⟨k, rfl⟩ : ∃ k : Fin (m₁ + m₂), i = Fin.cast h k := ⟨Fin.cast h.symm i, by simp⟩
        induction k using Fin.addCases with
        | left a => simp
        | right b => simp
      map_smul' := fun c p => by
        ext i
        obtain ⟨k, rfl⟩ : ∃ k : Fin (m₁ + m₂), i = Fin.cast h k := ⟨Fin.cast h.symm i, by simp⟩
        induction k using Fin.addCases with
        | left a => simp
        | right b => simp
      left_inv := fun p => by
        ext a
        · simp
        · simp
      right_inv := fun z => by
        ext i
        obtain ⟨k, rfl⟩ : ∃ k : Fin (m₁ + m₂), i = Fin.cast h k := ⟨Fin.cast h.symm i, by simp⟩
        induction k using Fin.addCases with
        | left a => simp
        | right b => simp }

/-- Left projection `Euc n →L[ℝ] Euc m₁` associated to `m₁ + m₂ = n`. -/
noncomputable def projLeft {m₁ m₂ n : ℕ} (h : m₁ + m₂ = n) : Euc n →L[ℝ] Euc m₁ :=
  (ContinuousLinearMap.fst ℝ (Euc m₁) (Euc m₂)).comp (prodEucEquiv h).symm.toContinuousLinearMap

/-- Right projection `Euc n →L[ℝ] Euc m₂` associated to `m₁ + m₂ = n`. -/
noncomputable def projRight {m₁ m₂ n : ℕ} (h : m₁ + m₂ = n) : Euc n →L[ℝ] Euc m₂ :=
  (ContinuousLinearMap.snd ℝ (Euc m₁) (Euc m₂)).comp (prodEucEquiv h).symm.toContinuousLinearMap

/-- Left inclusion `Euc m₁ →L[ℝ] Euc n` associated to `m₁ + m₂ = n`. -/
noncomputable def inlEuc {m₁ m₂ n : ℕ} (h : m₁ + m₂ = n) : Euc m₁ →L[ℝ] Euc n :=
  (prodEucEquiv h).toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ (Euc m₁) (Euc m₂))

/-- Right inclusion `Euc m₂ →L[ℝ] Euc n` associated to `m₁ + m₂ = n`. -/
noncomputable def inrEuc {m₁ m₂ n : ℕ} (h : m₁ + m₂ = n) : Euc m₂ →L[ℝ] Euc n :=
  (prodEucEquiv h).toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ (Euc m₁) (Euc m₂))

@[simp]
lemma projLeft_prodEucEquiv {m₁ m₂ n : ℕ} (h : m₁ + m₂ = n) (p : Euc m₁ × Euc m₂) :
    projLeft h (prodEucEquiv h p) = p.1 := by
  simp [projLeft]

@[simp]
lemma projRight_prodEucEquiv {m₁ m₂ n : ℕ} (h : m₁ + m₂ = n) (p : Euc m₁ × Euc m₂) :
    projRight h (prodEucEquiv h p) = p.2 := by
  simp [projRight]

@[simp]
lemma prodEucEquiv_projLeft_projRight {m₁ m₂ n : ℕ} (h : m₁ + m₂ = n) (z : Euc n) :
    prodEucEquiv h (projLeft h z, projRight h z) = z := by
  change prodEucEquiv h ((prodEucEquiv h).symm z) = z
  simp

@[simp]
lemma projLeft_inlEuc {m₁ m₂ n : ℕ} (h : m₁ + m₂ = n) (x : Euc m₁) :
    projLeft h (inlEuc h x) = x := by
  simp [projLeft, inlEuc]

@[simp]
lemma projRight_inlEuc {m₁ m₂ n : ℕ} (h : m₁ + m₂ = n) (x : Euc m₁) :
    projRight h (inlEuc h x) = 0 := by
  simp [projRight, inlEuc]

@[simp]
lemma projLeft_inrEuc {m₁ m₂ n : ℕ} (h : m₁ + m₂ = n) (y : Euc m₂) :
    projLeft h (inrEuc h y) = 0 := by
  simp [projLeft, inrEuc]

@[simp]
lemma projRight_inrEuc {m₁ m₂ n : ℕ} (h : m₁ + m₂ = n) (y : Euc m₂) :
    projRight h (inrEuc h y) = y := by
  simp [projRight, inrEuc]

lemma prodEucEquiv_apply_castAdd {m₁ m₂ n : ℕ} (h : m₁ + m₂ = n)
    (p : Euc m₁ × Euc m₂) (a : Fin m₁) :
    prodEucEquiv h p (Fin.cast h (Fin.castAdd m₂ a)) = p.1 a := by
  simp [prodEucEquiv]

lemma prodEucEquiv_apply_natAdd {m₁ m₂ n : ℕ} (h : m₁ + m₂ = n)
    (p : Euc m₁ × Euc m₂) (b : Fin m₂) :
    prodEucEquiv h p (Fin.cast h (Fin.natAdd m₁ b)) = p.2 b := by
  simp [prodEucEquiv]

lemma projLeft_apply {m₁ m₂ n : ℕ} (h : m₁ + m₂ = n) (z : Euc n) (a : Fin m₁) :
    projLeft h z a = z (Fin.cast h (Fin.castAdd m₂ a)) := rfl

lemma projRight_apply {m₁ m₂ n : ℕ} (h : m₁ + m₂ = n) (z : Euc n) (b : Fin m₂) :
    projRight h z b = z (Fin.cast h (Fin.natAdd m₁ b)) := rfl

/-- The coordinate-swapping linear equivalence `Euc n ≃L[ℝ] Euc n` sending `(u₂, u₁)` to `(u₁, u₂)`. -/
noncomputable def swapEuc {m₁ m₂ n : ℕ} (h₁ : m₁ + m₂ = n) (h₂ : m₂ + m₁ = n) :
    Euc n ≃L[ℝ] Euc n :=
  ((prodEucEquiv h₂).symm.trans (ContinuousLinearEquiv.prodComm ℝ (Euc m₂) (Euc m₁))).trans
    (prodEucEquiv h₁)

@[simp]
lemma projLeft_swapEuc {m₁ m₂ n : ℕ} (h₁ : m₁ + m₂ = n) (h₂ : m₂ + m₁ = n) (z : Euc n) :
    projLeft h₁ (swapEuc h₁ h₂ z) = projRight h₂ z := by
  simp [swapEuc, projLeft, projRight]

@[simp]
lemma projRight_swapEuc {m₁ m₂ n : ℕ} (h₁ : m₁ + m₂ = n) (h₂ : m₂ + m₁ = n) (z : Euc n) :
    projRight h₁ (swapEuc h₁ h₂ z) = projLeft h₂ z := by
  simp [swapEuc, projLeft, projRight]

/-- The block-swap permutation on `Fin n` corresponding to `swapEuc h₁ h₂`. -/
def blockSwapPerm {m₁ m₂ n : ℕ} (h₁ : m₁ + m₂ = n) (h₂ : m₂ + m₁ = n) : Equiv.Perm (Fin n) :=
  ((finCongr h₁.symm).trans finAddFlip).trans (finCongr h₂)

lemma swapEuc_apply_coord {m₁ m₂ n : ℕ} (h₁ : m₁ + m₂ = n) (h₂ : m₂ + m₁ = n)
    (z : Euc n) (i : Fin n) :
    swapEuc h₁ h₂ z i = z (blockSwapPerm h₁ h₂ i) := by
  have hi : Fin.cast h₁ (Fin.cast h₁.symm i) = i := by simp
  generalize hk : Fin.cast h₁.symm i = k
  have hik : i = Fin.cast h₁ k := by rw [← hk, hi]
  rw [hik]
  induction k using Fin.addCases with
  | left a =>
    change prodEucEquiv h₁ (projRight h₂ z, projLeft h₂ z) (Fin.cast h₁ (Fin.castAdd m₂ a)) =
      z (blockSwapPerm h₁ h₂ (Fin.cast h₁ (Fin.castAdd m₂ a)))
    rw [prodEucEquiv_apply_castAdd, projRight_apply]
    exact congrArg z (Fin.ext (by simp [blockSwapPerm, finAddFlip_apply_castAdd]))
  | right b =>
    change prodEucEquiv h₁ (projRight h₂ z, projLeft h₂ z) (Fin.cast h₁ (Fin.natAdd m₁ b)) =
      z (blockSwapPerm h₁ h₂ (Fin.cast h₁ (Fin.natAdd m₁ b)))
    rw [prodEucEquiv_apply_natAdd, projLeft_apply]
    exact congrArg z (Fin.ext (by simp [blockSwapPerm, finAddFlip_apply_natAdd]))

lemma finRotate_pow_apply {n : ℕ} (k : ℕ) (i : Fin n) :
    (((finRotate n) ^ k) i : ℕ) = (i.1 + k) % n := by
  induction k with
  | zero =>
    simp [Nat.mod_eq_of_lt i.2]
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    cases n with
    | zero => exact i.elim0
    | succ n =>
      have : NeZero (n + 1) := ⟨Nat.succ_ne_zero n⟩
      rw [finRotate_apply, Fin.val_add, ih, Fin.val_one', Nat.mod_add_mod, Nat.add_mod_mod,
        Nat.add_assoc]

lemma blockSwapPerm_eq_finRotate_pow {m₁ m₂ n : ℕ} (h₁ : m₁ + m₂ = n) (h₂ : m₂ + m₁ = n) :
    blockSwapPerm h₁ h₂ = (finRotate n) ^ m₂ := by
  ext i
  rw [finRotate_pow_apply]
  obtain ⟨k, rfl⟩ : ∃ k : Fin (m₁ + m₂), i = Fin.cast h₁ k := ⟨Fin.cast h₁.symm i, by simp⟩
  induction k using Fin.addCases with
  | left a =>
    have hlt : m₂ + a.1 < n := by omega
    simp [blockSwapPerm, finAddFlip_apply_castAdd, Nat.add_comm, Nat.mod_eq_of_lt hlt]
  | right b =>
    have hmod : (m₁ + b.1 + m₂) % n = b.1 := by
      have h1 : m₁ + b.1 + m₂ = b.1 + n := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    simp [blockSwapPerm, finAddFlip_apply_natAdd, hmod]

lemma sign_blockSwapPerm {m₁ m₂ n : ℕ} (h₁ : m₁ + m₂ = n) (h₂ : m₂ + m₁ = n) :
    Equiv.Perm.sign (blockSwapPerm h₁ h₂) = (-1 : ℤˣ) ^ (m₁ * m₂) := by
  rw [blockSwapPerm_eq_finRotate_pow h₁ h₂, map_pow, sign_finRotate, ← pow_mul]
  rcases Nat.eq_zero_or_pos m₂ with rfl | hm₂
  · simp
  · have hdecomp : (n - 1) * m₂ = m₁ * m₂ + (m₂ - 1) * m₂ := by
      have : n - 1 = m₁ + (m₂ - 1) := by omega
      rw [this, Nat.add_mul]
    rw [hdecomp, pow_add]
    have heven : Even ((m₂ - 1) * m₂) := by
      rcases Nat.even_or_odd m₂ with ⟨t, ht⟩ | ⟨t, ht⟩
      · exact ⟨(m₂ - 1) * t, by rw [ht]; ring⟩
      · have h1 : m₂ - 1 = 2 * t := by omega
        exact ⟨t * m₂, by rw [h1]; ring⟩
    rw [heven.neg_one_pow, mul_one]

lemma det_swapEuc {m₁ m₂ n : ℕ} (h₁ : m₁ + m₂ = n) (h₂ : m₂ + m₁ = n) :
    LinearMap.det (swapEuc h₁ h₂).toLinearMap = (-1 : ℝ) ^ (m₁ * m₂) := by
  let b : Module.Basis (Fin n) ℝ (Euc n) := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b]
  have hmat : LinearMap.toMatrix b b (swapEuc h₁ h₂).toLinearMap =
      (1 : Matrix (Fin n) (Fin n) ℝ).submatrix (blockSwapPerm h₁ h₂) id := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    change (swapEuc h₁ h₂ (EuclideanSpace.basisFun (Fin n) ℝ j)) i = _
    rw [swapEuc_apply_coord, EuclideanSpace.basisFun_apply]
    simp only [EuclideanSpace.single, PiLp.single_apply, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply]
  rw [hmat, Matrix.det_permute, Matrix.det_one, mul_one, sign_blockSwapPerm h₁ h₂]
  simp

end Helpers

/-! ### Part 1: Equal-Dimension and Lower-to-Higher Sard's Theorems -/

section Sard

/-- Equal-dimension Sard's theorem for `f : Euc n → Euc n` differentiable on an arbitrary set `s`,
stated in terms of `fderivWithin`. -/
theorem volume_image_critical_eq_zero_within {n : ℕ} {f : Euc n → Euc n} {s : Set (Euc n)}
    (hf : DifferentiableOn ℝ f s) :
    volume (f '' {x ∈ s | LinearMap.det (fderivWithin ℝ f s x).toLinearMap = 0}) = 0 := by
  let crit := {x ∈ s | LinearMap.det (fderivWithin ℝ f s x).toLinearMap = 0}
  refine MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
    (f := f) (f' := fderivWithin ℝ f s) (s := crit) ?_ ?_
  · intro x hx
    exact ((hf x hx.1).hasFDerivWithinAt).mono (fun _ hy => hy.1)
  · intro x hx
    exact hx.2

/-- Equal-dimension Sard's theorem on an open set `U ⊆ Euc n`:
the critical values of a differentiable map `f : Euc n → Euc n` have measure zero. -/
theorem volume_image_critical_eq_zero {n : ℕ} {f : Euc n → Euc n} {U : Set (Euc n)}
    (hU : IsOpen U) (hf : DifferentiableOn ℝ f U) :
    volume (f '' {x ∈ U | LinearMap.det (fderiv ℝ f x).toLinearMap = 0}) = 0 := by
  let crit := {x ∈ U | LinearMap.det (fderiv ℝ f x).toLinearMap = 0}
  refine MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
    (f := f) (f' := fderiv ℝ f) (s := crit) ?_ ?_
  · intro x hx
    exact ((hf x hx.1).differentiableAt (hU.mem_nhds hx.1)).hasFDerivAt.hasFDerivWithinAt
  · intro x hx
    exact hx.2

/-- Arbitrarily small regular values exist for any differentiable map `f : Euc n → Euc n`
on an open set `U`. -/
theorem exists_small_regular_value {n : ℕ} {f : Euc n → Euc n} {U : Set (Euc n)}
    (hU : IsOpen U) (hf : DifferentiableOn ℝ f U) {ε : ℝ} (hε : 0 < ε) :
    ∃ y : Euc n, ‖y‖ < ε ∧
      ∀ x ∈ U, f x = y → LinearMap.det (fderiv ℝ f x).toLinearMap ≠ 0 := by
  let critVal := f '' {x ∈ U | LinearMap.det (fderiv ℝ f x).toLinearMap = 0}
  have hzero : volume critVal = 0 := volume_image_critical_eq_zero hU hf
  have hball_ne : volume (Metric.ball (0 : Euc n) ε) ≠ 0 :=
    Metric.isOpen_ball.measure_ne_zero volume (Metric.nonempty_ball.2 hε)
  have hnot_sub : ¬ Metric.ball (0 : Euc n) ε ⊆ critVal := by
    intro hsub
    exact hball_ne (measure_mono_null hsub hzero)
  obtain ⟨y, hy_ball, hy_not⟩ := Set.not_subset.1 hnot_sub
  refine ⟨y, by simpa [Metric.mem_ball, dist_zero_right] using hy_ball, ?_⟩
  intro x hxU hfx hdet
  exact hy_not ⟨x, ⟨hxU, hdet⟩, hfx⟩

/-- Equivalent bijectivity formulation of `exists_small_regular_value`. -/
theorem exists_small_regular_value_bijective {n : ℕ} {f : Euc n → Euc n} {U : Set (Euc n)}
    (hU : IsOpen U) (hf : DifferentiableOn ℝ f U) {ε : ℝ} (hε : 0 < ε) :
    ∃ y : Euc n, ‖y‖ < ε ∧
      ∀ x ∈ U, f x = y → Function.Bijective (fderiv ℝ f x) := by
  obtain ⟨y, hy, hreg⟩ := exists_small_regular_value hU hf hε
  exact ⟨y, hy, fun x hx hfx => (det_ne_zero_iff_bijective _).1 (hreg x hx hfx)⟩

/-- **Lower-to-higher Sard's theorem (`m < n`)**:
For any `m < n`, any set `s : Set (Euc m)`, and any `f : Euc m → Euc n` differentiable on `s`,
the image `f '' s` has Lebesgue measure zero in `Euc n`. -/
theorem volume_image_eq_zero_of_lt {m n : ℕ} (hmn : m < n) {s : Set (Euc m)}
    {f : Euc m → Euc n} (hf : DifferentiableOn ℝ f s) :
    volume (f '' s) = 0 := by
  let π : Euc n →L[ℝ] Euc m := projEucOfLe hmn.le
  let g : Euc n → Euc n := f ∘ π
  let S : Set (Euc n) := π ⁻¹' s
  have himg : g '' S = f '' s := by
    rw [Set.image_comp, Set.image_preimage_eq s (projEucOfLe_surjective hmn.le)]
  rw [← himg]
  refine MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
    (f := g) (f' := fun x => (fderivWithin ℝ f s (π x)).comp π) (s := S) ?_ ?_
  · intro x hx
    have h1 : HasFDerivWithinAt f (fderivWithin ℝ f s (π x)) s (π x) :=
      (hf (π x) hx).hasFDerivWithinAt
    have h2 : HasFDerivWithinAt π π S x := π.hasFDerivAt.hasFDerivWithinAt
    exact h1.comp x h2 (fun _ hy => hy)
  · intro x _
    by_contra hdet
    have hinj := (det_ne_zero_iff_injective _).1 hdet
    obtain ⟨v, hv_ne, hv_ker⟩ := projEucOfLe_exists_ker_ne_zero hmn
    have hzero : ((fderivWithin ℝ f s (π x)).comp π) v = ((fderivWithin ℝ f s (π x)).comp π) 0 := by
      simp [π, hv_ker]
    exact hv_ne (hinj hzero)

/-- For `m < n` and any differentiable `f : Euc m → Euc n` on `s`, there exist arbitrarily small
points in `Euc n` avoiding `f '' s`. -/
theorem exists_small_avoiding_image_of_lt {m n : ℕ} (hmn : m < n) {s : Set (Euc m)}
    {f : Euc m → Euc n} (hf : DifferentiableOn ℝ f s) {ε : ℝ} (hε : 0 < ε) :
    ∃ y : Euc n, ‖y‖ < ε ∧ y ∉ f '' s := by
  have hzero : volume (f '' s) = 0 := volume_image_eq_zero_of_lt hmn hf
  have hball_ne : volume (Metric.ball (0 : Euc n) ε) ≠ 0 :=
    Metric.isOpen_ball.measure_ne_zero volume (Metric.nonempty_ball.2 hε)
  have hnot_sub : ¬ Metric.ball (0 : Euc n) ε ⊆ f '' s := by
    intro hsub
    exact hball_ne (measure_mono_null hsub hzero)
  obtain ⟨y, hy_ball, hy_not⟩ := Set.not_subset.1 hnot_sub
  exact ⟨y, by simpa [Metric.mem_ball, dist_zero_right] using hy_ball, hy_not⟩

end Sard

/-! ### Part 2: Regular Preimages, Local Diffeomorphisms, Transversality, & Intersection Numbers -/

section Transversality

/-- `y` is a regular value of `f : Euc n → Euc n` on `U` if `df(x)` is invertible at every
preimage point `x ∈ U ∩ f ⁻¹' {y}`. -/
def IsRegularValueOn {n : ℕ} (f : Euc n → Euc n) (U : Set (Euc n)) (y : Euc n) : Prop :=
  ∀ x ∈ U, f x = y → LinearMap.det (fderiv ℝ f x).toLinearMap ≠ 0

/-- Every preimage point of a regular value of a `C¹` map `f : Euc n → Euc n` on an open set `U`
is isolated (via the Inverse Function Theorem). -/
theorem regular_preimage_discrete {n : ℕ} {f : Euc n → Euc n} {U : Set (Euc n)} {y : Euc n}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (hy : IsRegularValueOn f U y) :
    ∀ x ∈ f ⁻¹' {y} ∩ U,
      ∃ V : Set (Euc n), IsOpen V ∧ V ⊆ U ∧ x ∈ V ∧ V ∩ f ⁻¹' {y} = {x} := by
  intro x hx
  have hfx : f x = y := hx.1
  have hxU : x ∈ U := hx.2
  have hstrict : HasStrictFDerivAt f (fderiv ℝ f x) x :=
    (hf.contDiffAt (hU.mem_nhds hxU)).hasStrictFDerivAt_fderiv one_ne_zero
  let e : Euc n ≃L[ℝ] Euc n := continuousLinearEquivOfDetNeZero (fderiv ℝ f x) (hy x hxU hfx)
  have hstrict_e : HasStrictFDerivAt f (e : Euc n →L[ℝ] Euc n) x := by
    simpa [e] using hstrict
  let φ := hstrict_e.toOpenPartialHomeomorph f
  refine ⟨φ.source ∩ U, φ.open_source.inter hU, Set.inter_subset_right,
    ⟨hstrict_e.mem_toOpenPartialHomeomorph_source, hxU⟩, ?_⟩
  ext z
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨hz_src, _⟩, hfz⟩
    have hzx : φ z = φ x := by
      change f z = f x
      rw [hfz, hfx]
    exact φ.injOn hz_src hstrict_e.mem_toOpenPartialHomeomorph_source hzx
  · rintro rfl
    exact ⟨⟨hstrict_e.mem_toOpenPartialHomeomorph_source, hxU⟩, hfx⟩

/-- The subspace `f ⁻¹' {y} ∩ U` has the discrete topology when `y` is a regular value of `f`. -/
theorem regular_preimage_discreteTopology {n : ℕ} {f : Euc n → Euc n} {U : Set (Euc n)} {y : Euc n}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (hy : IsRegularValueOn f U y) :
    DiscreteTopology ↑(f ⁻¹' {y} ∩ U) := by
  rw [discreteTopology_iff_forall_isOpen]
  intro s
  rw [isOpen_induced_iff]
  have hpt : ∀ x : ↑(f ⁻¹' {y} ∩ U), x ∈ s →
      ∃ V : Set (Euc n), IsOpen V ∧ (Subtype.val ⁻¹' V : Set ↑(f ⁻¹' {y} ∩ U)) = {x} := by
    intro x _
    obtain ⟨V, hVopen, _, hxV, hVeq⟩ := regular_preimage_discrete hU hf hy x.1 x.2
    refine ⟨V, hVopen, ?_⟩
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro hzV
      have hz_mem : z.1 ∈ V ∩ f ⁻¹' {y} := ⟨hzV, z.2.1⟩
      rw [hVeq, Set.mem_singleton_iff] at hz_mem
      exact Subtype.ext hz_mem
    · rintro rfl
      exact hxV
  choose V hVopen hVeq using hpt
  refine ⟨⋃ (x : ↑(f ⁻¹' {y} ∩ U)) (hx : x ∈ s), V x hx,
    isOpen_iUnion fun x => isOpen_iUnion fun hx => hVopen x hx, ?_⟩
  ext z
  simp only [Set.preimage_iUnion, Set.mem_iUnion]
  constructor
  · rintro ⟨x, hx, hz⟩
    rw [hVeq x hx, Set.mem_singleton_iff] at hz
    exact hz ▸ hx
  · intro hzs
    refine ⟨z, hzs, ?_⟩
    rw [hVeq z hzs]
    rfl

/-- A regular value of a `C¹` map `f : Euc n → Euc n` on open `U` has finitely many preimages
in any compact subset `K ⊆ U`. -/
theorem regular_preimage_finite_of_isCompact {n : ℕ} {f : Euc n → Euc n}
    {U K : Set (Euc n)} {y : Euc n}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (hy : IsRegularValueOn f U y)
    (hK : IsCompact K) (hKU : K ⊆ U) :
    (f ⁻¹' {y} ∩ K).Finite := by
  let S : Set (Euc n) := f ⁻¹' {y} ∩ K
  have hS_closed : IsClosed S := by
    have hcont : ContinuousOn f K := hf.continuousOn.mono hKU
    have hcl := hcont.preimage_isClosed_of_isClosed hK.isClosed (isClosed_singleton (x := y))
    simpa [S, Set.inter_comm] using hcl
  have hS_compact : IsCompact S := hK.of_isClosed_subset hS_closed Set.inter_subset_right
  have hnbhd : ∀ x ∈ S, ∃ V : Set (Euc n), IsOpen V ∧ x ∈ V ∧ V ∩ f ⁻¹' {y} = {x} := by
    intro x hx
    obtain ⟨V, hVopen, _, hxV, hVeq⟩ :=
      regular_preimage_discrete hU hf hy x ⟨hx.1, hKU hx.2⟩
    exact ⟨V, hVopen, hxV, hVeq⟩
  choose V hVopen hxV hVeq using hnbhd
  obtain ⟨F, hFcov⟩ := hS_compact.elim_nhds_subcover'
    (fun x hx => V x hx) (fun x hx => (hVopen x hx).mem_nhds (hxV x hx))
  refine (F.finite_toSet.image Subtype.val).subset ?_
  intro z hz
  have hz_cov := hFcov hz
  simp only [Set.mem_iUnion] at hz_cov
  obtain ⟨⟨x, hxS⟩, hxF, hzV⟩ := hz_cov
  have hzx : z = x := by
    have : z ∈ V x hxS ∩ f ⁻¹' {y} := ⟨hzV, hz.1⟩
    rwa [hVeq x hxS, Set.mem_singleton_iff] at this
  exact ⟨⟨x, hxS⟩, hxF, hzx.symm⟩

/-- Two smooth/differentiable maps `f₁ : Euc m₁ → Euc n` and `f₂ : Euc m₂ → Euc n` are transverse
at `(x₁, x₂)` if whenever `f₁ x₁ = f₂ x₂`, the ranges of their differentials span `Euc n`. -/
def IsTransverseAt {m₁ m₂ n : ℕ} (f₁ : Euc m₁ → Euc n) (f₂ : Euc m₂ → Euc n)
    (x₁ : Euc m₁) (x₂ : Euc m₂) : Prop :=
  f₁ x₁ = f₂ x₂ →
    LinearMap.range (fderiv ℝ f₁ x₁).toLinearMap ⊔
    LinearMap.range (fderiv ℝ f₂ x₂).toLinearMap = ⊤

/-- The difference map `F : Euc n → Euc n` given by `F(z) = f₁(π₁ z) - f₂(π₂ z)`
for complementary dimensions `m₁ + m₂ = n`. -/
noncomputable def diffMap {m₁ m₂ n : ℕ} (h : m₁ + m₂ = n)
    (f₁ : Euc m₁ → Euc n) (f₂ : Euc m₂ → Euc n) : Euc n → Euc n :=
  fun z => f₁ (projLeft h z) - f₂ (projRight h z)

/-- The combined differential `[df₁(x₁) | df₂(x₂)] : Euc n →L[ℝ] Euc n` for `m₁ + m₂ = n`. -/
noncomputable def transverseDiffMap {m₁ m₂ n : ℕ} (h : m₁ + m₂ = n)
    (f₁ : Euc m₁ → Euc n) (f₂ : Euc m₂ → Euc n) (x₁ : Euc m₁) (x₂ : Euc m₂) :
    Euc n →L[ℝ] Euc n :=
  (fderiv ℝ f₁ x₁).comp (projLeft h) + (fderiv ℝ f₂ x₂).comp (projRight h)

lemma range_sub_comp_proj {m₁ m₂ n : ℕ} (h : m₁ + m₂ = n)
    (A₁ : Euc m₁ →L[ℝ] Euc n) (A₂ : Euc m₂ →L[ℝ] Euc n) :
    LinearMap.range (A₁.comp (projLeft h) - A₂.comp (projRight h)).toLinearMap =
      LinearMap.range A₁.toLinearMap ⊔ LinearMap.range A₂.toLinearMap := by
  apply le_antisymm
  · rintro y ⟨z, rfl⟩
    change A₁ (projLeft h z) - A₂ (projRight h z) ∈ _
    rw [sub_eq_add_neg, ← map_neg]
    exact Submodule.add_mem_sup ⟨projLeft h z, rfl⟩ ⟨-(projRight h z), rfl⟩
  · refine sup_le ?_ ?_
    · rintro y ⟨u, rfl⟩
      refine ⟨inlEuc h u, ?_⟩
      simp
    · rintro y ⟨v, rfl⟩
      refine ⟨inrEuc h (-v), ?_⟩
      simp

lemma range_add_comp_proj {m₁ m₂ n : ℕ} (h : m₁ + m₂ = n)
    (A₁ : Euc m₁ →L[ℝ] Euc n) (A₂ : Euc m₂ →L[ℝ] Euc n) :
    LinearMap.range (A₁.comp (projLeft h) + A₂.comp (projRight h)).toLinearMap =
      LinearMap.range A₁.toLinearMap ⊔ LinearMap.range A₂.toLinearMap := by
  apply le_antisymm
  · rintro y ⟨z, rfl⟩
    exact Submodule.add_mem_sup ⟨projLeft h z, rfl⟩ ⟨projRight h z, rfl⟩
  · refine sup_le ?_ ?_
    · rintro y ⟨u, rfl⟩
      refine ⟨inlEuc h u, ?_⟩
      simp
    · rintro y ⟨v, rfl⟩
      refine ⟨inrEuc h v, ?_⟩
      simp

lemma hasFDerivAt_diffMap {m₁ m₂ n : ℕ} (h : m₁ + m₂ = n)
    {f₁ : Euc m₁ → Euc n} {f₂ : Euc m₂ → Euc n} {z : Euc n}
    (hf₁ : DifferentiableAt ℝ f₁ (projLeft h z))
    (hf₂ : DifferentiableAt ℝ f₂ (projRight h z)) :
    HasFDerivAt (diffMap h f₁ f₂)
      ((fderiv ℝ f₁ (projLeft h z)).comp (projLeft h) -
        (fderiv ℝ f₂ (projRight h z)).comp (projRight h)) z := by
  have h1 : HasFDerivAt (fun w => f₁ (projLeft h w))
      ((fderiv ℝ f₁ (projLeft h z)).comp (projLeft h)) z :=
    hf₁.hasFDerivAt.comp z (projLeft h).hasFDerivAt
  have h2 : HasFDerivAt (fun w => f₂ (projRight h w))
      ((fderiv ℝ f₂ (projRight h z)).comp (projRight h)) z :=
    hf₂.hasFDerivAt.comp z (projRight h).hasFDerivAt
  exact h1.sub h2

lemma fderiv_diffMap_det_ne_zero_iff {m₁ m₂ n : ℕ} (h : m₁ + m₂ = n)
    {f₁ : Euc m₁ → Euc n} {f₂ : Euc m₂ → Euc n} {z : Euc n}
    (hf₁ : DifferentiableAt ℝ f₁ (projLeft h z))
    (hf₂ : DifferentiableAt ℝ f₂ (projRight h z)) :
    LinearMap.det (fderiv ℝ (diffMap h f₁ f₂) z).toLinearMap ≠ 0 ↔
      LinearMap.range (fderiv ℝ f₁ (projLeft h z)).toLinearMap ⊔
      LinearMap.range (fderiv ℝ f₂ (projRight h z)).toLinearMap = ⊤ := by
  rw [(hasFDerivAt_diffMap h hf₁ hf₂).fderiv, det_ne_zero_iff_range_eq_top,
    range_sub_comp_proj]

/-- **Transversality by arbitrarily small translation**:
For complementary dimensions `m₁ + m₂ = n` and differentiable maps `f₁, f₂` on open sets
`U₁, U₂`, there exists `v` with `‖v‖ < ε` such that `f₁` and `f₂ + v` are transverse everywhere
on `U₁ × U₂`. -/
theorem exists_small_translation_transverse {m₁ m₂ n : ℕ} (h : m₁ + m₂ = n)
    {U₁ : Set (Euc m₁)} {U₂ : Set (Euc m₂)}
    {f₁ : Euc m₁ → Euc n} {f₂ : Euc m₂ → Euc n}
    (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    (hf₁ : DifferentiableOn ℝ f₁ U₁) (hf₂ : DifferentiableOn ℝ f₂ U₂)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ v : Euc n, ‖v‖ < ε ∧
      ∀ x₁ ∈ U₁, ∀ x₂ ∈ U₂, IsTransverseAt f₁ (fun x => f₂ x + v) x₁ x₂ := by
  let U : Set (Euc n) := (prodEucEquiv h) '' (U₁ ×ˢ U₂)
  have hU_open : IsOpen U := (prodEucEquiv h).toHomeomorph.isOpenMap _ (hU₁.prod hU₂)
  have hF_diff : DifferentiableOn ℝ (diffMap h f₁ f₂) U := by
    intro z hz
    rcases hz with ⟨⟨x₁, x₂⟩, ⟨hx₁, hx₂⟩, rfl⟩
    have hd₁ : DifferentiableAt ℝ f₁ (projLeft h (prodEucEquiv h (x₁, x₂))) := by
      simpa using hf₁.differentiableAt (hU₁.mem_nhds hx₁)
    have hd₂ : DifferentiableAt ℝ f₂ (projRight h (prodEucEquiv h (x₁, x₂))) := by
      simpa using hf₂.differentiableAt (hU₂.mem_nhds hx₂)
    exact (hasFDerivAt_diffMap h hd₁ hd₂).differentiableAt.differentiableWithinAt
  obtain ⟨v, hv_norm, hv_reg⟩ := exists_small_regular_value hU_open hF_diff hε
  refine ⟨v, hv_norm, ?_⟩
  intro x₁ hx₁ x₂ hx₂ heq
  let z : Euc n := prodEucEquiv h (x₁, x₂)
  have hzU : z ∈ U := ⟨(x₁, x₂), ⟨hx₁, hx₂⟩, rfl⟩
  have hFz : diffMap h f₁ f₂ z = v := by
    simp [diffMap, z, heq]
  have hd₁ : DifferentiableAt ℝ f₁ (projLeft h z) := by
    simpa [z] using hf₁.differentiableAt (hU₁.mem_nhds hx₁)
  have hd₂ : DifferentiableAt ℝ f₂ (projRight h z) := by
    simpa [z] using hf₂.differentiableAt (hU₂.mem_nhds hx₂)
  have hspan := (fderiv_diffMap_det_ne_zero_iff h hd₁ hd₂).1 (hv_reg z hzU hFz)
  have hadd : fderiv ℝ (fun x => f₂ x + v) x₂ = fderiv ℝ f₂ x₂ := fderiv_add_const v
  simpa [z, hadd] using hspan

/-- **Finiteness of complementary-dimensional transverse intersections**:
If `m₁ + m₂ = n`, `f₁, f₂` are `C¹` and transverse on open sets `U₁, U₂`, then for any compact
`K₁ ⊆ U₁`, `K₂ ⊆ U₂`, the set of intersection pairs in `K₁ × K₂` is finite. -/
theorem finite_transverse_intersections {m₁ m₂ n : ℕ} (h : m₁ + m₂ = n)
    {U₁ K₁ : Set (Euc m₁)} {U₂ K₂ : Set (Euc m₂)}
    {f₁ : Euc m₁ → Euc n} {f₂ : Euc m₂ → Euc n}
    (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    (hf₁ : ContDiffOn ℝ 1 f₁ U₁) (hf₂ : ContDiffOn ℝ 1 f₂ U₂)
    (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (hKU₁ : K₁ ⊆ U₁) (hKU₂ : K₂ ⊆ U₂)
    (htrans : ∀ x₁ ∈ U₁, ∀ x₂ ∈ U₂, IsTransverseAt f₁ f₂ x₁ x₂) :
    {p : Euc m₁ × Euc m₂ | p.1 ∈ K₁ ∧ p.2 ∈ K₂ ∧ f₁ p.1 = f₂ p.2}.Finite := by
  let U : Set (Euc n) := (prodEucEquiv h) '' (U₁ ×ˢ U₂)
  let K : Set (Euc n) := (prodEucEquiv h) '' (K₁ ×ˢ K₂)
  have hU_open : IsOpen U := (prodEucEquiv h).toHomeomorph.isOpenMap _ (hU₁.prod hU₂)
  have hK_compact : IsCompact K := (hK₁.prod hK₂).image (prodEucEquiv h).continuous
  have hKU : K ⊆ U := Set.image_mono (Set.prod_mono hKU₁ hKU₂)
  have hF_c1 : ContDiffOn ℝ 1 (diffMap h f₁ f₂) U := by
    have h1 : ContDiffOn ℝ 1 (fun z => f₁ (projLeft h z)) U :=
      hf₁.comp (projLeft h).contDiff.contDiffOn (by
        rintro _ ⟨⟨x₁, x₂⟩, ⟨hx₁, _⟩, rfl⟩
        simpa using hx₁)
    have h2 : ContDiffOn ℝ 1 (fun z => f₂ (projRight h z)) U :=
      hf₂.comp (projRight h).contDiff.contDiffOn (by
        rintro _ ⟨⟨x₁, x₂⟩, ⟨_, hx₂⟩, rfl⟩
        simpa using hx₂)
    exact h1.sub h2
  have hreg : IsRegularValueOn (diffMap h f₁ f₂) U 0 := by
    intro z hz hFz
    rcases hz with ⟨⟨x₁, x₂⟩, ⟨hx₁, hx₂⟩, rfl⟩
    have heq : f₁ x₁ = f₂ x₂ := by
      have : f₁ x₁ - f₂ x₂ = 0 := by simpa [diffMap] using hFz
      exact sub_eq_zero.1 this
    have hd₁ : DifferentiableAt ℝ f₁ (projLeft h (prodEucEquiv h (x₁, x₂))) := by
      simpa using (hf₁.contDiffAt (hU₁.mem_nhds hx₁)).differentiableAt one_ne_zero
    have hd₂ : DifferentiableAt ℝ f₂ (projRight h (prodEucEquiv h (x₁, x₂))) := by
      simpa using (hf₂.contDiffAt (hU₂.mem_nhds hx₂)).differentiableAt one_ne_zero
    rw [fderiv_diffMap_det_ne_zero_iff h hd₁ hd₂]
    simpa using htrans x₁ hx₁ x₂ hx₂ heq
  have hfin : (diffMap h f₁ f₂ ⁻¹' {0} ∩ K).Finite :=
    regular_preimage_finite_of_isCompact hU_open hF_c1 hreg hK_compact hKU
  refine (hfin.image (prodEucEquiv h).symm).subset ?_
  rintro ⟨x₁, x₂⟩ ⟨hx₁, hx₂, heq⟩
  refine ⟨prodEucEquiv h (x₁, x₂), ⟨?_, ⟨(x₁, x₂), ⟨hx₁, hx₂⟩, rfl⟩⟩, by simp⟩
  simp [diffMap, heq]

/-! #### Signed Intersection Numbers -/

lemma transverseDiffMap_det_ne_zero_iff {m₁ m₂ n : ℕ} (h : m₁ + m₂ = n)
    (f₁ : Euc m₁ → Euc n) (f₂ : Euc m₂ → Euc n) (x₁ : Euc m₁) (x₂ : Euc m₂) :
    LinearMap.det (transverseDiffMap h f₁ f₂ x₁ x₂).toLinearMap ≠ 0 ↔
      LinearMap.range (fderiv ℝ f₁ x₁).toLinearMap ⊔
      LinearMap.range (fderiv ℝ f₂ x₂).toLinearMap = ⊤ := by
  rw [det_ne_zero_iff_range_eq_top, transverseDiffMap, range_add_comp_proj]

/-- Orientation sign (`+1`, `-1`, or `0`) of an intersection `(x₁, x₂)` of `f₁` and `f₂`
in complementary dimensions `m₁ + m₂ = n`. -/
noncomputable def transverseSign {m₁ m₂ n : ℕ} (h : m₁ + m₂ = n)
    (f₁ : Euc m₁ → Euc n) (f₂ : Euc m₂ → Euc n) (x₁ : Euc m₁) (x₂ : Euc m₂) : ℤ :=
  let d := LinearMap.det (transverseDiffMap h f₁ f₂ x₁ x₂).toLinearMap
  if 0 < d then 1 else if d < 0 then -1 else 0

lemma transverseSign_eq_one_or_neg_one_of_isTransverseAt {m₁ m₂ n : ℕ} (h : m₁ + m₂ = n)
    {f₁ : Euc m₁ → Euc n} {f₂ : Euc m₂ → Euc n} {x₁ : Euc m₁} {x₂ : Euc m₂}
    (heq : f₁ x₁ = f₂ x₂) (htrans : IsTransverseAt f₁ f₂ x₁ x₂) :
    transverseSign h f₁ f₂ x₁ x₂ = 1 ∨ transverseSign h f₁ f₂ x₁ x₂ = -1 := by
  have hne : LinearMap.det (transverseDiffMap h f₁ f₂ x₁ x₂).toLinearMap ≠ 0 :=
    (transverseDiffMap_det_ne_zero_iff h f₁ f₂ x₁ x₂).2 (htrans heq)
  unfold transverseSign
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · right
    have hnot : ¬ (0 < LinearMap.det (transverseDiffMap h f₁ f₂ x₁ x₂).toLinearMap) :=
      not_lt.2 hlt.le
    simp [hnot, hlt]
  · left
    simp [hgt]

lemma transverseSign_abs_eq_one_of_isTransverseAt {m₁ m₂ n : ℕ} (h : m₁ + m₂ = n)
    {f₁ : Euc m₁ → Euc n} {f₂ : Euc m₂ → Euc n} {x₁ : Euc m₁} {x₂ : Euc m₂}
    (heq : f₁ x₁ = f₂ x₂) (htrans : IsTransverseAt f₁ f₂ x₁ x₂) :
    |transverseSign h f₁ f₂ x₁ x₂| = 1 := by
  rcases transverseSign_eq_one_or_neg_one_of_isTransverseAt h heq htrans with h1 | h2
  · simp [h1]
  · simp [h2]

lemma transverseDiffMap_swap {m₁ m₂ n : ℕ} (h₁ : m₁ + m₂ = n) (h₂ : m₂ + m₁ = n)
    (f₁ : Euc m₁ → Euc n) (f₂ : Euc m₂ → Euc n) (x₁ : Euc m₁) (x₂ : Euc m₂) :
    transverseDiffMap h₂ f₂ f₁ x₂ x₁ =
      (transverseDiffMap h₁ f₁ f₂ x₁ x₂).comp (swapEuc h₁ h₂).toContinuousLinearMap := by
  ext z
  simp [transverseDiffMap, add_comm]

lemma det_transverseDiffMap_swap {m₁ m₂ n : ℕ} (h₁ : m₁ + m₂ = n) (h₂ : m₂ + m₁ = n)
    (f₁ : Euc m₁ → Euc n) (f₂ : Euc m₂ → Euc n) (x₁ : Euc m₁) (x₂ : Euc m₂) :
    LinearMap.det (transverseDiffMap h₂ f₂ f₁ x₂ x₁).toLinearMap =
      (-1 : ℝ) ^ (m₁ * m₂) * LinearMap.det (transverseDiffMap h₁ f₁ f₂ x₁ x₂).toLinearMap := by
  rw [transverseDiffMap_swap h₁ h₂]
  change LinearMap.det ((transverseDiffMap h₁ f₁ f₂ x₁ x₂).toLinearMap.comp
    (swapEuc h₁ h₂).toLinearMap) = _
  rw [LinearMap.det_comp, det_swapEuc h₁ h₂, mul_comm]

/-- Koszul sign law for swapping the two factors in `transverseSign`:
swapping `f₁` (`dim m₁`) and `f₂` (`dim m₂`) multiplies the sign by `(-1)^(m₁ * m₂)`. -/
theorem transverseSign_swap {m₁ m₂ n : ℕ} (h₁ : m₁ + m₂ = n) (h₂ : m₂ + m₁ = n)
    (f₁ : Euc m₁ → Euc n) (f₂ : Euc m₂ → Euc n) (x₁ : Euc m₁) (x₂ : Euc m₂) :
    transverseSign h₂ f₂ f₁ x₂ x₁ =
      (-1 : ℤ) ^ (m₁ * m₂) * transverseSign h₁ f₁ f₂ x₁ x₂ := by
  unfold transverseSign
  rw [det_transverseDiffMap_swap h₁ h₂]
  set d := LinearMap.det (transverseDiffMap h₁ f₁ f₂ x₁ x₂).toLinearMap
  rcases Nat.even_or_odd (m₁ * m₂) with hev | hodd
  · rw [hev.neg_one_pow, hev.neg_one_pow, one_mul, one_mul]
  · rw [hodd.neg_one_pow, hodd.neg_one_pow, neg_one_mul, neg_one_mul]
    rcases lt_trichotomy d 0 with hlt | heq | hgt
    · have h1 : ¬ 0 < d := not_lt.2 hlt.le
      have h2 : 0 < -d := neg_pos.2 hlt
      simp [h1, hlt, h2]
    · simp [heq]
    · have h1 : ¬ 0 < -d := not_lt.2 (neg_nonpos.2 hgt.le)
      have h2 : -d < 0 := neg_lt_zero.2 hgt
      simp [hgt, h1, h2]

/-- In dimension `4 = 2 + 2`, swapping the two surfaces preserves the transverse intersection sign. -/
theorem transverseSign_swap_4d (f₁ f₂ : Euc 2 → Euc 4) (x₁ x₂ : Euc 2) :
    transverseSign (rfl : 2 + 2 = 4) f₂ f₁ x₂ x₁ =
      transverseSign (rfl : 2 + 2 = 4) f₁ f₂ x₁ x₂ := by
  simpa using transverseSign_swap (rfl : 2 + 2 = 4) (rfl : 2 + 2 = 4) f₁ f₂ x₁ x₂

/-- Algebraic intersection number of `f₁` on `K₁` and `f₂` on `K₂` in complementary dimensions
`m₁ + m₂ = n`, defined as the sum of `transverseSign` over intersection pairs in `K₁ × K₂`. -/
noncomputable def intersectionNumber {m₁ m₂ n : ℕ} (h : m₁ + m₂ = n)
    (f₁ : Euc m₁ → Euc n) (f₂ : Euc m₂ → Euc n)
    (K₁ : Set (Euc m₁)) (K₂ : Set (Euc m₂)) : ℤ :=
  ∑ᶠ p : {p : Euc m₁ × Euc m₂ // p.1 ∈ K₁ ∧ p.2 ∈ K₂ ∧ f₁ p.1 = f₂ p.2},
    transverseSign h f₁ f₂ p.1.1 p.1.2

lemma intersectionNumber_eq_sum {m₁ m₂ n : ℕ} (h : m₁ + m₂ = n)
    (f₁ : Euc m₁ → Euc n) (f₂ : Euc m₂ → Euc n)
    (K₁ : Set (Euc m₁)) (K₂ : Set (Euc m₂))
    (hfin : {p : Euc m₁ × Euc m₂ | p.1 ∈ K₁ ∧ p.2 ∈ K₂ ∧ f₁ p.1 = f₂ p.2}.Finite) :
    intersectionNumber h f₁ f₂ K₁ K₂ =
      ∑ p ∈ hfin.toFinset, transverseSign h f₁ f₂ p.1 p.2 := by
  let _ : Fintype {p : Euc m₁ × Euc m₂ // p.1 ∈ K₁ ∧ p.2 ∈ K₂ ∧ f₁ p.1 = f₂ p.2} :=
    hfin.fintype
  unfold intersectionNumber
  rw [finsum_eq_sum_of_fintype]
  refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
  · intro p _
    exact hfin.mem_toFinset.2 p.2
  · intro p _ q _ hpq
    exact Subtype.ext hpq
  · intro p hp
    exact ⟨⟨p, hfin.mem_toFinset.1 hp⟩, Finset.mem_univ _, rfl⟩
  · intro p _
    rfl

/-- Koszul symmetry of the algebraic intersection number:
`intersectionNumber f₂ f₁ K₂ K₁ = (-1)^(m₁ * m₂) * intersectionNumber f₁ f₂ K₁ K₂`. -/
theorem intersectionNumber_swap {m₁ m₂ n : ℕ} (h₁ : m₁ + m₂ = n) (h₂ : m₂ + m₁ = n)
    (f₁ : Euc m₁ → Euc n) (f₂ : Euc m₂ → Euc n)
    (K₁ : Set (Euc m₁)) (K₂ : Set (Euc m₂)) :
    intersectionNumber h₂ f₂ f₁ K₂ K₁ =
      (-1 : ℤ) ^ (m₁ * m₂) * intersectionNumber h₁ f₁ f₂ K₁ K₂ := by
  let S₁ := {p : Euc m₁ × Euc m₂ // p.1 ∈ K₁ ∧ p.2 ∈ K₂ ∧ f₁ p.1 = f₂ p.2}
  let S₂ := {p : Euc m₂ × Euc m₁ // p.1 ∈ K₂ ∧ p.2 ∈ K₁ ∧ f₂ p.1 = f₁ p.2}
  let e : S₁ ≃ S₂ :=
    { toFun := fun p => ⟨(p.1.2, p.1.1), ⟨p.2.2.1, p.2.1, p.2.2.2.symm⟩⟩
      invFun := fun q => ⟨(q.1.2, q.1.1), ⟨q.2.2.1, q.2.1, q.2.2.2.symm⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  unfold intersectionNumber
  rw [← finsum_comp_equiv e]
  have hpoint : ∀ p : S₁,
      transverseSign h₂ f₂ f₁ (e p).1.1 (e p).1.2 =
        (-1 : ℤ) ^ (m₁ * m₂) * transverseSign h₁ f₁ f₂ p.1.1 p.1.2 := fun p =>
    transverseSign_swap h₁ h₂ f₁ f₂ p.1.1 p.1.2
  simp_rw [hpoint]
  rcases Nat.even_or_odd (m₁ * m₂) with hev | hodd
  · simp [hev.neg_one_pow]
    rfl
  · simp [hodd.neg_one_pow, finsum_neg_distrib]
    rfl

/-- In dimension `4 = 2 + 2`, the algebraic intersection number is symmetric! -/
theorem intersectionNumber_swap_4d (f₁ f₂ : Euc 2 → Euc 4)
    (K₁ K₂ : Set (Euc 2)) :
    intersectionNumber (rfl : 2 + 2 = 4) f₂ f₁ K₂ K₁ =
      intersectionNumber (rfl : 2 + 2 = 4) f₁ f₂ K₁ K₂ := by
  simpa using intersectionNumber_swap (rfl : 2 + 2 = 4) (rfl : 2 + 2 = 4) f₁ f₂ K₁ K₂

end Transversality

/-! ### Part 3: Morse Perturbation Theorem in `ℝ^n` -/

section Morse

/-- `x` is a critical point of `f : Euc n → ℝ` if `df(x) = 0`. -/
def IsCriticalPoint {n : ℕ} (f : Euc n → ℝ) (x : Euc n) : Prop :=
  fderiv ℝ f x = 0

/-- `x` is a nondegenerate critical point of `f : Euc n → ℝ` if `df(x) = 0` and the Hessian
(represented as the derivative of the gradient map `y ↦ (toDual ℝ (Euc n)).symm (fderiv ℝ f y)`)
has nonzero determinant at `x`. -/
def IsNondegenerateCriticalPoint {n : ℕ} (f : Euc n → ℝ) (x : Euc n) : Prop :=
  IsCriticalPoint f x ∧
    LinearMap.det
      (fderiv ℝ (fun y => (InnerProductSpace.toDual ℝ (Euc n)).symm (fderiv ℝ f y)) x).toLinearMap
      ≠ 0

/-- `f : Euc n → ℝ` is a Morse function on `U` if every critical point in `U` is nondegenerate. -/
def IsMorseOn {n : ℕ} (f : Euc n → ℝ) (U : Set (Euc n)) : Prop :=
  ∀ x ∈ U, IsCriticalPoint f x → IsNondegenerateCriticalPoint f x

lemma contDiffOn_grad {n : ℕ} {f : Euc n → ℝ} {U : Set (Euc n)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) :
    ContDiffOn ℝ 1 (fun y => (InnerProductSpace.toDual ℝ (Euc n)).symm (fderiv ℝ f y)) U := by
  have h1 : ContDiffOn ℝ 1 (fderiv ℝ f) U :=
    hf.fderiv_of_isOpen hU (by norm_num)
  exact (InnerProductSpace.toDual ℝ (Euc n)).symm.toContinuousLinearMap.contDiff.comp_contDiffOn h1

lemma isCriticalPoint_iff_grad_eq_zero {n : ℕ} (f : Euc n → ℝ) (x : Euc n) :
    IsCriticalPoint f x ↔
      (InnerProductSpace.toDual ℝ (Euc n)).symm (fderiv ℝ f x) = 0 := by
  simp [IsCriticalPoint]

/-- Every critical point of a `C²` Morse function on an open set `U ⊆ Euc n` is isolated. -/
theorem morse_critical_points_discrete {n : ℕ} {f : Euc n → ℝ} {U : Set (Euc n)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) (hmorse : IsMorseOn f U) :
    ∀ x ∈ U, IsCriticalPoint f x →
      ∃ V : Set (Euc n), IsOpen V ∧ V ⊆ U ∧ x ∈ V ∧
        V ∩ {z ∈ U | IsCriticalPoint f z} = {x} := by
  let G : Euc n → Euc n := fun y => (InnerProductSpace.toDual ℝ (Euc n)).symm (fderiv ℝ f y)
  have hG : ContDiffOn ℝ 1 G U := contDiffOn_grad hU hf
  have hreg : IsRegularValueOn G U 0 := by
    intro x hxU hGx
    have hcrit : IsCriticalPoint f x := (isCriticalPoint_iff_grad_eq_zero f x).2 hGx
    exact (hmorse x hxU hcrit).2
  intro x hxU hcrit
  have hx_mem : x ∈ G ⁻¹' {0} ∩ U := ⟨(isCriticalPoint_iff_grad_eq_zero f x).1 hcrit, hxU⟩
  obtain ⟨V, hVopen, hVU, hxV, hVeq⟩ := regular_preimage_discrete hU hG hreg x hx_mem
  refine ⟨V, hVopen, hVU, hxV, ?_⟩
  ext z
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hzV, _, hzcrit⟩
    have hz_mem : z ∈ V ∩ G ⁻¹' {0} := ⟨hzV, (isCriticalPoint_iff_grad_eq_zero f z).1 hzcrit⟩
    rwa [hVeq, Set.mem_singleton_iff] at hz_mem
  · rintro rfl
    exact ⟨hxV, hxU, hcrit⟩

/-- A `C²` Morse function on an open set `U ⊆ Euc n` has finitely many critical points in any
compact subset `K ⊆ U`. -/
theorem morse_critical_points_finite_of_isCompact {n : ℕ} {f : Euc n → ℝ}
    {U K : Set (Euc n)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) (hmorse : IsMorseOn f U)
    (hK : IsCompact K) (hKU : K ⊆ U) :
    {x ∈ K | IsCriticalPoint f x}.Finite := by
  let G : Euc n → Euc n := fun y => (InnerProductSpace.toDual ℝ (Euc n)).symm (fderiv ℝ f y)
  have hG : ContDiffOn ℝ 1 G U := contDiffOn_grad hU hf
  have hreg : IsRegularValueOn G U 0 := by
    intro x hxU hGx
    exact (hmorse x hxU ((isCriticalPoint_iff_grad_eq_zero f x).2 hGx)).2
  have hfin : (G ⁻¹' {0} ∩ K).Finite :=
    regular_preimage_finite_of_isCompact hU hG hreg hK hKU
  refine hfin.subset ?_
  intro x ⟨hxK, hxcrit⟩
  exact ⟨(isCriticalPoint_iff_grad_eq_zero f x).1 hxcrit, hxK⟩

/-- **Morse Perturbation Theorem in `ℝ^n`**:
Given a `C²` function `f : Euc n → ℝ` on an open set `U` and `ε > 0`, there exists `a : Euc n`
with `‖a‖ < ε` such that `g(x) := f x - inner ℝ a x` is a Morse function on `U`, every critical
point of `g` in `U` is isolated, and `g` has finitely many critical points in every compact
subset `K ⊆ U`. -/
theorem exists_small_linear_morse_perturbation {n : ℕ} {f : Euc n → ℝ} {U : Set (Euc n)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 2 f U) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : Euc n, ‖a‖ < ε ∧
      let g : Euc n → ℝ := fun x => f x - inner ℝ a x
      IsMorseOn g U ∧
      (∀ x ∈ U, IsCriticalPoint g x →
        ∃ V : Set (Euc n), IsOpen V ∧ V ⊆ U ∧ x ∈ V ∧
          V ∩ {z ∈ U | IsCriticalPoint g z} = {x}) ∧
      (∀ K : Set (Euc n), IsCompact K → K ⊆ U →
        {x ∈ K | IsCriticalPoint g x}.Finite) := by
  let G : Euc n → Euc n := fun y => (InnerProductSpace.toDual ℝ (Euc n)).symm (fderiv ℝ f y)
  have hG_c1 : ContDiffOn ℝ 1 G U := contDiffOn_grad hU hf
  have hG_diff : DifferentiableOn ℝ G U := hG_c1.differentiableOn one_ne_zero
  obtain ⟨a, ha_norm, ha_reg⟩ := exists_small_regular_value hU hG_diff hε
  refine ⟨a, ha_norm, ?_⟩
  let g : Euc n → ℝ := fun x => f x - inner ℝ a x
  have hg_c2 : ContDiffOn ℝ 2 g U := by
    have hlin : ContDiff ℝ 2 (fun x : Euc n => inner ℝ a x) :=
      (InnerProductSpace.toDual ℝ (Euc n) a).contDiff
    exact hf.sub hlin.contDiffOn
  have hg_grad : ∀ y ∈ U,
      (InnerProductSpace.toDual ℝ (Euc n)).symm (fderiv ℝ g y) = G y - a := by
    intro y hyU
    have hf_diff : DifferentiableAt ℝ f y :=
      (hf.contDiffAt (hU.mem_nhds hyU)).differentiableAt (by norm_num)
    have hlin_fderiv : HasFDerivAt (fun x : Euc n => inner ℝ a x)
        (InnerProductSpace.toDual ℝ (Euc n) a) y :=
      (InnerProductSpace.toDual ℝ (Euc n) a).hasFDerivAt
    have hg_fderiv : fderiv ℝ g y = fderiv ℝ f y - InnerProductSpace.toDual ℝ (Euc n) a :=
      (hf_diff.hasFDerivAt.sub hlin_fderiv).fderiv
    rw [hg_fderiv, map_sub, LinearIsometryEquiv.symm_apply_apply]
  have hmorse : IsMorseOn g U := by
    intro x hxU hcrit
    refine ⟨hcrit, ?_⟩
    have hGx : G x = a := by
      have h0 : (InnerProductSpace.toDual ℝ (Euc n)).symm (fderiv ℝ g x) = 0 :=
        (isCriticalPoint_iff_grad_eq_zero g x).1 hcrit
      rw [hg_grad x hxU, sub_eq_zero] at h0
      exact h0
    have hev : (fun y => (InnerProductSpace.toDual ℝ (Euc n)).symm (fderiv ℝ g y)) =ᶠ[𝓝 x]
        (fun y => G y - a) :=
      Filter.eventuallyEq_iff_exists_mem.2 ⟨U, hU.mem_nhds hxU, hg_grad⟩
    rw [hev.fderiv_eq, fderiv_sub_const]
    exact ha_reg x hxU hGx
  exact ⟨hmorse,
    morse_critical_points_discrete hU hg_c2 hmorse,
    fun K hK hKU => morse_critical_points_finite_of_isCompact hU hg_c2 hmorse hK hKU⟩

end Morse

/-! ### Part 4: Immersions, 4D Self-Transverse Double Points, and Triple-Point Avoidance -/

section Immersions4D

/-- **Local injectivity of immersions**:
Every `C¹` map `f : Euc m → Euc n` on an open set `U` whose differential at `x₀ ∈ U` is
injective is injective on some open neighborhood `V ⊆ U` of `x₀`. -/
theorem immersion_locally_injective {m n : ℕ} {f : Euc m → Euc n} {U : Set (Euc m)} {x₀ : Euc m}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) (hx₀ : x₀ ∈ U)
    (hinj : Function.Injective (fderiv ℝ f x₀)) :
    ∃ V : Set (Euc m), IsOpen V ∧ V ⊆ U ∧ x₀ ∈ V ∧ Set.InjOn f V := by
  let A : Euc m →L[ℝ] Euc n := fderiv ℝ f x₀
  let W : Submodule ℝ (Euc n) := (LinearMap.range A.toLinearMap)ᗮ
  let Φ : Euc m × W → Euc n := fun p => f p.1 + (p.2 : Euc n)
  let DΦ : Euc m × W →L[ℝ] Euc n :=
    A.comp (ContinuousLinearMap.fst ℝ (Euc m) W) +
      W.subtypeL.comp (ContinuousLinearMap.snd ℝ (Euc m) W)
  have hDΦ_bij : Function.Bijective DΦ := by
    constructor
    · intro p q hpq
      have hsub : A (p.1 - q.1) + ((p.2 - q.2 : W) : Euc n) = 0 := by
        have h0 : DΦ (p - q) = 0 := by rw [map_sub, hpq, sub_self]
        simpa [DΦ] using h0
      have hw_mem : ((p.2 - q.2 : W) : Euc n) ∈ LinearMap.range A.toLinearMap := by
        refine ⟨-(p.1 - q.1), ?_⟩
        change A (-(p.1 - q.1)) = _
        rw [map_neg]
        exact eq_neg_of_add_eq_zero_right hsub |>.symm
      have hw_zero : ((p.2 - q.2 : W) : Euc n) = 0 := by
        have hbot : ((p.2 - q.2 : W) : Euc n) ∈
            LinearMap.range A.toLinearMap ⊓ (LinearMap.range A.toLinearMap)ᗮ :=
          ⟨hw_mem, (p.2 - q.2).2⟩
        rwa [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hbot
      have hp2 : p.2 = q.2 := sub_eq_zero.1 (Subtype.ext hw_zero)
      have hp1 : p.1 = q.1 := by
        rw [hw_zero, add_zero] at hsub
        exact sub_eq_zero.1 (hinj (by simpa [A] using hsub))
      exact Prod.ext hp1 hp2
    · intro y
      have hsup : LinearMap.range A.toLinearMap ⊔ W = ⊤ :=
        Submodule.sup_orthogonal_of_hasOrthogonalProjection
      have hy : y ∈ LinearMap.range A.toLinearMap ⊔ W := hsup ▸ Submodule.mem_top
      obtain ⟨a, ha, w, hw, rfl⟩ := Submodule.mem_sup.1 hy
      obtain ⟨u, rfl⟩ := ha
      exact ⟨(u, ⟨w, hw⟩), by simp [DΦ]⟩
  let e : (Euc m × W) ≃L[ℝ] Euc n :=
    (LinearEquiv.ofBijective DΦ.toLinearMap hDΦ_bij).toContinuousLinearEquiv
  have he_coe : (e : (Euc m × W) →L[ℝ] Euc n) = DΦ :=
    ContinuousLinearMap.ext fun _ => rfl
  have hf_strict : HasStrictFDerivAt f A x₀ :=
    (hf.contDiffAt (hU.mem_nhds hx₀)).hasStrictFDerivAt_fderiv one_ne_zero
  have hΦ_strict : HasStrictFDerivAt Φ (e : (Euc m × W) →L[ℝ] Euc n) (x₀, (0 : W)) := by
    rw [he_coe]
    have h1 : HasStrictFDerivAt (fun p : Euc m × W => f p.1)
        (A.comp (ContinuousLinearMap.fst ℝ (Euc m) W)) (x₀, (0 : W)) :=
      hf_strict.comp (x₀, (0 : W)) (ContinuousLinearMap.fst ℝ (Euc m) W).hasStrictFDerivAt
    have h2 : HasStrictFDerivAt (fun p : Euc m × W => (p.2 : Euc n))
        (W.subtypeL.comp (ContinuousLinearMap.snd ℝ (Euc m) W)) (x₀, (0 : W)) :=
      (W.subtypeL.comp (ContinuousLinearMap.snd ℝ (Euc m) W)).hasStrictFDerivAt
    exact h1.add h2
  let φ := hΦ_strict.toOpenPartialHomeomorph Φ
  let V : Set (Euc m) := U ∩ (fun u : Euc m => (u, (0 : W))) ⁻¹' φ.source
  have hV_open : IsOpen V :=
    hU.inter (φ.open_source.preimage (continuous_id.prodMk continuous_const))
  refine ⟨V, hV_open, Set.inter_subset_left,
    ⟨hx₀, hΦ_strict.mem_toOpenPartialHomeomorph_source⟩, ?_⟩
  intro u₁ hu₁ u₂ hu₂ hfu
  have hΦ_eq : φ (u₁, (0 : W)) = φ (u₂, (0 : W)) := by
    change f u₁ + (0 : Euc n) = f u₂ + (0 : Euc n)
    simp [hfu]
  have hpair := φ.injOn hu₁.2 hu₂.2 hΦ_eq
  exact congrArg Prod.fst hpair

/-- Uniform separation from the diagonal for distinct double points of a `C¹` immersion
on a compact set `K ⊆ U`. -/
theorem immersion_uniform_separation_of_isCompact {m n : ℕ} {f : Euc m → Euc n}
    {U K : Set (Euc m)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U)
    (himm : ∀ x ∈ U, Function.Injective (fderiv ℝ f x))
    (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, ∀ y ∈ K, x ≠ y → f x = f y → δ ≤ dist x y := by
  have hloc : ∀ x ∈ K, ∃ r : ℝ, 0 < r ∧ Set.InjOn f (Metric.ball x (2 * r)) := by
    intro x hxK
    obtain ⟨V, hVopen, _, hxV, hVinj⟩ :=
      immersion_locally_injective hU hf (hKU hxK) (himm x (hKU hxK))
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hVopen x hxV
    refine ⟨ε / 2, half_pos hε, hVinj.mono ?_⟩
    simpa [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using hball
  choose r hr_pos hr_inj using hloc
  obtain ⟨F, hFcov⟩ := hK.elim_nhds_subcover'
    (fun x hx => Metric.ball x (r x hx))
    (fun x hx => Metric.ball_mem_nhds x (hr_pos x hx))
  rcases F.eq_empty_or_nonempty with hFempty | hFnonempty
  · refine ⟨1, zero_lt_one, ?_⟩
    intro x hxK
    have hx_cov := hFcov hxK
    simp [hFempty] at hx_cov
  · let δ : ℝ := F.inf' hFnonempty (fun x => r x.1 x.2)
    have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hFnonempty).2 (fun x _ => hr_pos x.1 x.2)
    refine ⟨δ, hδ_pos, ?_⟩
    intro x hxK y hyK hxy hfxy
    by_contra hlt
    have hlt' : dist x y < δ := lt_of_not_ge hlt
    have hx_cov := hFcov hxK
    simp only [Set.mem_iUnion] at hx_cov
    obtain ⟨z, hzF, hxz⟩ := hx_cov
    have hδ_le : δ ≤ r z.1 z.2 := Finset.inf'_le (fun w : {w // w ∈ K} => r w.1 w.2) hzF
    have hx_ball : x ∈ Metric.ball z.1 (2 * r z.1 z.2) := by
      rw [Metric.mem_ball] at hxz ⊢
      linarith [hr_pos z.1 z.2]
    have hy_ball : y ∈ Metric.ball z.1 (2 * r z.1 z.2) := by
      rw [Metric.mem_ball] at hxz ⊢
      calc dist y z.1 ≤ dist y x + dist x z.1 := dist_triangle y x z.1
        _ = dist x y + dist x z.1 := by rw [dist_comm]
        _ < δ + r z.1 z.2 := add_lt_add hlt' hxz
        _ ≤ r z.1 z.2 + r z.1 z.2 := by linarith
        _ = 2 * r z.1 z.2 := by ring
    exact hxy (hr_inj z.1 z.2 hx_ball hy_ball hfxy)

/-- **Finiteness of double points for a self-transverse immersion** in half-dimension `m + m = n`:
every `C¹` immersion `f : U ⊆ Euc m → Euc n` whose off-diagonal self-intersections are transverse
has only finitely many self-intersection pairs `(x, y) ∈ K × K` (`x ≠ y`) on any compact `K ⊆ U`. -/
theorem generic_immersion_double_points_finite {m n : ℕ} (h : m + m = n)
    {f : Euc m → Euc n} {U K : Set (Euc m)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U)
    (himm : ∀ x ∈ U, Function.Injective (fderiv ℝ f x))
    (htrans : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → IsTransverseAt f f x y)
    (hK : IsCompact K) (hKU : K ⊆ U) :
    {p : Euc m × Euc m | p.1 ∈ K ∧ p.2 ∈ K ∧ p.1 ≠ p.2 ∧ f p.1 = f p.2}.Finite := by
  obtain ⟨δ, hδ_pos, hsep⟩ :=
    immersion_uniform_separation_of_isCompact hU hf himm hK hKU
  let U_off : Set (Euc m × Euc m) := {p | p.1 ∈ U ∧ p.2 ∈ U ∧ p.1 ≠ p.2}
  let K_off : Set (Euc m × Euc m) := {p | p.1 ∈ K ∧ p.2 ∈ K ∧ δ ≤ dist p.1 p.2}
  have hU_off_open : IsOpen U_off := by
    have hdiag : IsOpen {p : Euc m × Euc m | p.1 ≠ p.2} :=
      isOpen_ne_fun continuous_fst continuous_snd
    have heq : U_off = (U ×ˢ U) ∩ {p : Euc m × Euc m | p.1 ≠ p.2} := by
      ext p; simp [U_off, and_assoc]
    rw [heq]
    exact (hU.prod hU).inter hdiag
  have hK_off_compact : IsCompact K_off := by
    have hcl : IsClosed {p : Euc m × Euc m | δ ≤ dist p.1 p.2} :=
      isClosed_le continuous_const (continuous_fst.dist continuous_snd)
    have heq : K_off = (K ×ˢ K) ∩ {p : Euc m × Euc m | δ ≤ dist p.1 p.2} := by
      ext p; simp [K_off, and_assoc]
    rw [heq]
    exact (hK.prod hK).inter_right hcl
  have hK_off_sub : K_off ⊆ U_off := by
    rintro ⟨x, y⟩ ⟨hx, hy, hdist⟩
    refine ⟨hKU hx, hKU hy, ?_⟩
    intro heq
    rw [heq, dist_self] at hdist
    linarith
  let U' : Set (Euc n) := (prodEucEquiv h) '' U_off
  let K' : Set (Euc n) := (prodEucEquiv h) '' K_off
  have hU'_open : IsOpen U' := (prodEucEquiv h).toHomeomorph.isOpenMap _ hU_off_open
  have hK'_compact : IsCompact K' := hK_off_compact.image (prodEucEquiv h).continuous
  have hK'U' : K' ⊆ U' := Set.image_mono hK_off_sub
  have hF_c1 : ContDiffOn ℝ 1 (diffMap h f f) U' := by
    have h1 : ContDiffOn ℝ 1 (fun z => f (projLeft h z)) U' :=
      hf.comp (projLeft h).contDiff.contDiffOn (by
        rintro _ ⟨⟨x, y⟩, ⟨hx, _, _⟩, rfl⟩
        simpa using hx)
    have h2 : ContDiffOn ℝ 1 (fun z => f (projRight h z)) U' :=
      hf.comp (projRight h).contDiff.contDiffOn (by
        rintro _ ⟨⟨x, y⟩, ⟨_, hy, _⟩, rfl⟩
        simpa using hy)
    exact h1.sub h2
  have hreg : IsRegularValueOn (diffMap h f f) U' 0 := by
    intro z hz hFz
    rcases hz with ⟨⟨x, y⟩, ⟨hx, hy, hne⟩, rfl⟩
    have heq : f x = f y := by
      have : f x - f y = 0 := by simpa [diffMap] using hFz
      exact sub_eq_zero.1 this
    have hd₁ : DifferentiableAt ℝ f (projLeft h (prodEucEquiv h (x, y))) := by
      simpa using (hf.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
    have hd₂ : DifferentiableAt ℝ f (projRight h (prodEucEquiv h (x, y))) := by
      simpa using (hf.contDiffAt (hU.mem_nhds hy)).differentiableAt one_ne_zero
    rw [fderiv_diffMap_det_ne_zero_iff h hd₁ hd₂]
    simpa using htrans x hx y hy hne heq
  have hfin : (diffMap h f f ⁻¹' {0} ∩ K').Finite :=
    regular_preimage_finite_of_isCompact hU'_open hF_c1 hreg hK'_compact hK'U'
  refine (hfin.image (prodEucEquiv h).symm).subset ?_
  rintro ⟨x, y⟩ ⟨hxK, hyK, hne, hfxy⟩
  refine ⟨prodEucEquiv h (x, y), ⟨?_, ⟨(x, y), ⟨hxK, hyK, hsep x hxK y hyK hne hfxy⟩, rfl⟩⟩,
    by simp⟩
  simp [diffMap, hfxy]

/-- 4D specialization (`Euc 2 → Euc 4`): a self-transverse `C¹` immersion of a surface in `ℝ⁴`
has finitely many double-point pairs on any compact subset `K ⊆ U`. -/
theorem self_transverse_double_points_finite
    {f : Euc 2 → Euc 4} {U K : Set (Euc 2)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U)
    (himm : ∀ x ∈ U, Function.Injective (fderiv ℝ f x))
    (htrans : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → IsTransverseAt f f x y)
    (hK : IsCompact K) (hKU : K ⊆ U) :
    {p : Euc 2 × Euc 2 | p.1 ∈ K ∧ p.2 ∈ K ∧ p.1 ≠ p.2 ∧ f p.1 = f p.2}.Finite :=
  generic_immersion_double_points_finite (rfl : 2 + 2 = 4) hU hf himm htrans hK hKU

/-- **Triple-point avoidance in 4D by arbitrarily small translations**:
For any three differentiable surface maps `f₁, f₂, f₃ : Euc 2 → Euc 4` on sets `s₁, s₂, s₃`,
there exist arbitrarily small translations `v₂, v₃ : Euc 4` (`‖v₂‖ < ε`, `‖v₃‖ < ε`) such that
`f₁`, `f₂ + v₂`, and `f₃ + v₃` have NO triple intersection points on `s₁ × s₂ × s₃`.
(Follows from lower-to-higher Sard with `6 < 8`!) -/
theorem exists_small_perturbation_no_triple_points_4d
    {s₁ s₂ s₃ : Set (Euc 2)}
    {f₁ f₂ f₃ : Euc 2 → Euc 4}
    (hf₁ : DifferentiableOn ℝ f₁ s₁)
    (hf₂ : DifferentiableOn ℝ f₂ s₂)
    (hf₃ : DifferentiableOn ℝ f₃ s₃)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ v₂ v₃ : Euc 4, ‖v₂‖ < ε ∧ ‖v₃‖ < ε ∧
      ∀ x₁ ∈ s₁, ∀ x₂ ∈ s₂, ∀ x₃ ∈ s₃,
        ¬ (f₁ x₁ = f₂ x₂ + v₂ ∧ f₁ x₁ = f₃ x₃ + v₃) := by
  let eDom : ((Euc 2 × Euc 2) × Euc 2) ≃L[ℝ] Euc 6 :=
    ((prodEucEquiv (rfl : 2 + 2 = 4)).prodCongr (ContinuousLinearEquiv.refl ℝ (Euc 2))).trans
      (prodEucEquiv (rfl : 4 + 2 = 6))
  let eCod : (Euc 4 × Euc 4) ≃L[ℝ] Euc 8 := prodEucEquiv (rfl : 4 + 4 = 8)
  let p₁ : Euc 6 →L[ℝ] Euc 2 :=
    (ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2)).comp
      ((ContinuousLinearMap.fst ℝ (Euc 2 × Euc 2) (Euc 2)).comp eDom.symm.toContinuousLinearMap)
  let p₂ : Euc 6 →L[ℝ] Euc 2 :=
    (ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2)).comp
      ((ContinuousLinearMap.fst ℝ (Euc 2 × Euc 2) (Euc 2)).comp eDom.symm.toContinuousLinearMap)
  let p₃ : Euc 6 →L[ℝ] Euc 2 :=
    (ContinuousLinearMap.snd ℝ (Euc 2 × Euc 2) (Euc 2)).comp eDom.symm.toContinuousLinearMap
  let S : Set (Euc 6) := eDom '' ((s₁ ×ˢ s₂) ×ˢ s₃)
  let T : Euc 6 → Euc 8 := fun z =>
    eCod (f₁ (p₁ z) - f₂ (p₂ z), f₁ (p₁ z) - f₃ (p₃ z))
  have hT_diff : DifferentiableOn ℝ T S := by
    have hp₁ : DifferentiableOn ℝ (fun z => f₁ (p₁ z)) S :=
      hf₁.comp p₁.differentiable.differentiableOn (by
        rintro _ ⟨⟨⟨x₁, x₂⟩, x₃⟩, ⟨⟨hx₁, _⟩, _⟩, rfl⟩
        simpa [p₁, eDom] using hx₁)
    have hp₂ : DifferentiableOn ℝ (fun z => f₂ (p₂ z)) S :=
      hf₂.comp p₂.differentiable.differentiableOn (by
        rintro _ ⟨⟨⟨x₁, x₂⟩, x₃⟩, ⟨⟨_, hx₂⟩, _⟩, rfl⟩
        simpa [p₂, eDom] using hx₂)
    have hp₃ : DifferentiableOn ℝ (fun z => f₃ (p₃ z)) S :=
      hf₃.comp p₃.differentiable.differentiableOn (by
        rintro _ ⟨⟨⟨x₁, x₂⟩, x₃⟩, ⟨_, hx₃⟩, rfl⟩
        simpa [p₃, eDom] using hx₃)
    exact eCod.toContinuousLinearMap.differentiable.comp_differentiableOn
      ((hp₁.sub hp₂).prodMk (hp₁.sub hp₃))
  obtain ⟨w, hw_norm, hw_not⟩ :=
    exists_small_avoiding_image_of_lt (by norm_num : 6 < 8) hT_diff hε
  let v₂ : Euc 4 := projLeft (rfl : 4 + 4 = 8) w
  let v₃ : Euc 4 := projRight (rfl : 4 + 4 = 8) w
  have hv₂_le : ‖v₂‖ ≤ ‖w‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt ?_
    have hsum : ∑ i : Fin 4, ‖w (Fin.cast rfl (Fin.castAdd 4 i))‖ ^ 2 ≤
        ∑ j : Fin 8, ‖w j‖ ^ 2 := by
      have hsplit := Fin.sum_univ_add (f := fun j : Fin 8 => ‖w j‖ ^ 2) (a := 4) (b := 4)
      rw [hsplit]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    simpa [v₂, projLeft_apply] using hsum
  have hv₃_le : ‖v₃‖ ≤ ‖w‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt ?_
    have hsum : ∑ i : Fin 4, ‖w (Fin.cast rfl (Fin.natAdd 4 i))‖ ^ 2 ≤
        ∑ j : Fin 8, ‖w j‖ ^ 2 := by
      have hsplit := Fin.sum_univ_add (f := fun j : Fin 8 => ‖w j‖ ^ 2) (a := 4) (b := 4)
      rw [hsplit]
      exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    simpa [v₃, projRight_apply] using hsum
  refine ⟨v₂, v₃, lt_of_le_of_lt hv₂_le hw_norm, lt_of_le_of_lt hv₃_le hw_norm, ?_⟩
  intro x₁ hx₁ x₂ hx₂ x₃ hx₃ ⟨h12, h13⟩
  apply hw_not
  refine ⟨eDom ((x₁, x₂), x₃), ⟨((x₁, x₂), x₃), ⟨⟨hx₁, hx₂⟩, hx₃⟩, rfl⟩, ?_⟩
  have hv2_eq : f₁ x₁ - f₂ x₂ = v₂ := by rw [h12, add_sub_cancel_left]
  have hv3_eq : f₁ x₁ - f₃ x₃ = v₃ := by rw [h13, add_sub_cancel_left]
  have hp1_eq : p₁ (eDom ((x₁, x₂), x₃)) = x₁ := by simp [p₁]
  have hp2_eq : p₂ (eDom ((x₁, x₂), x₃)) = x₂ := by simp [p₂]
  have hp3_eq : p₃ (eDom ((x₁, x₂), x₃)) = x₃ := by simp [p₃]
  change eCod (f₁ (p₁ (eDom ((x₁, x₂), x₃))) - f₂ (p₂ (eDom ((x₁, x₂), x₃))),
    f₁ (p₁ (eDom ((x₁, x₂), x₃))) - f₃ (p₃ (eDom ((x₁, x₂), x₃)))) = w
  rw [hp1_eq, hp2_eq, hp3_eq, hv2_eq, hv3_eq]
  exact prodEucEquiv_projLeft_projRight (rfl : 4 + 4 = 8) w

/-- **Avoiding finite double points in 4D by a single small translation**:
If `f₁, f₂ : Euc 2 → Euc 4` are `C¹` and transverse on open `U₁, U₂`, and `K₁ ⊆ U₁`, `K₂ ⊆ U₂`
are compact, then for any differentiable `f₃ : Euc 2 → Euc 4` on `s₃` and `ε > 0`, there exists
`v : Euc 4` with `‖v‖ < ε` such that `f₃ + v` avoids all intersection points of `f₁(K₁)` and
`f₂(K₂)`. -/
theorem exists_small_translation_avoiding_double_points_4d
    {U₁ K₁ : Set (Euc 2)} {U₂ K₂ : Set (Euc 2)} {s₃ : Set (Euc 2)}
    {f₁ f₂ f₃ : Euc 2 → Euc 4}
    (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    (hf₁ : ContDiffOn ℝ 1 f₁ U₁) (hf₂ : ContDiffOn ℝ 1 f₂ U₂)
    (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (hKU₁ : K₁ ⊆ U₁) (hKU₂ : K₂ ⊆ U₂)
    (htrans : ∀ x₁ ∈ U₁, ∀ x₂ ∈ U₂, IsTransverseAt f₁ f₂ x₁ x₂)
    (hf₃ : DifferentiableOn ℝ f₃ s₃)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ v : Euc 4, ‖v‖ < ε ∧
      ∀ x₁ ∈ K₁, ∀ x₂ ∈ K₂, ∀ x₃ ∈ s₃,
        ¬ (f₁ x₁ = f₂ x₂ ∧ f₁ x₁ = f₃ x₃ + v) := by
  let P := {p : Euc 2 × Euc 2 | p.1 ∈ K₁ ∧ p.2 ∈ K₂ ∧ f₁ p.1 = f₂ p.2}
  have hP_fin : P.Finite :=
    finite_transverse_intersections (rfl : 2 + 2 = 4) hU₁ hU₂ hf₁ hf₂ hK₁ hK₂ hKU₁ hKU₂ htrans
  let D : Set (Euc 4) := (fun p : Euc 2 × Euc 2 => f₁ p.1) '' P
  have hD_fin : D.Finite := hP_fin.image _
  let bad : Set (Euc 4) := ⋃ y ∈ D, (fun x₃ => y - f₃ x₃) '' s₃
  have hbad_zero : volume bad = 0 := by
    have hD_cnt : D.Countable := hD_fin.countable
    rw [measure_biUnion_null_iff hD_cnt]
    intro y _
    exact volume_image_eq_zero_of_lt (by norm_num : 2 < 4) ((differentiableOn_const y).sub hf₃)
  have hball_ne : volume (Metric.ball (0 : Euc 4) ε) ≠ 0 :=
    Metric.isOpen_ball.measure_ne_zero volume (Metric.nonempty_ball.2 hε)
  have hnot_sub : ¬ Metric.ball (0 : Euc 4) ε ⊆ bad := by
    intro hsub
    exact hball_ne (measure_mono_null hsub hbad_zero)
  obtain ⟨v, hv_ball, hv_not⟩ := Set.not_subset.1 hnot_sub
  refine ⟨v, by simpa [Metric.mem_ball, dist_zero_right] using hv_ball, ?_⟩
  intro x₁ hx₁ x₂ hx₂ x₃ hx₃ ⟨h12, h13⟩
  apply hv_not
  refine Set.mem_biUnion ⟨(x₁, x₂), ⟨hx₁, hx₂, h12⟩, rfl⟩ ?_
  refine ⟨x₃, hx₃, ?_⟩
  dsimp only
  rw [h13, add_sub_cancel_left]

end Immersions4D

end Poincare4DModern.DiffTop
