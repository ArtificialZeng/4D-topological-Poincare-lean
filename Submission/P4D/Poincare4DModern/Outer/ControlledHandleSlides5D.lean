import Submission.P4D.Port436
import Mathlib.LinearAlgebra.Matrix.Transvection
import Submission.P4D.Poincare4DModern.Algebra.ControlledUnimodular
import Submission.P4D.Poincare4DModern.Outer.Handlebody5D
import Submission.P4D.Poincare4DModern.Outer.ProperHCobordism5D
import Submission.P4D.Poincare4DModern.Outer.FramedProperHCobordism5D
import Submission.P4D.Poincare4DModern.DiffTop.ManifoldAmbientOperations
import Submission.P4D.Poincare4DModern.DiffTop.FourManifoldOperations

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Controlled 5D Elementary Handle-Slide Factorization & Parallel Slab Realization
(Milnor *Lectures on the h-Cobordism Theorem* §7; Freedman–Quinn §§7.6–7.7)

This module bridges the controlled `K₁` block-elementary matrices `BlockElementaryG b` and
`BlockElementaryF a` (from `ControlledUnimodular.lean`) to geometric 2-handle and 3-handle slides
on the smooth 4-manifold middle level `M_{1/2}`:

1. **Unit-Step Factorization of `IsElemOrSign`**:
   - Defines `UnitSlideOp n`: either `unitSlide i j hij pos` (a single elementary handle slide
     `B_i ↦ B_i # ±B_j`, matrix `Matrix.transvection i j (±1)`) or `flipOrient k` (orientation
     reversal of handle `k`, diagonal `-1` at `k`).
   - Proves **`exists_unitSlideList_of_isElemOrSign`**: EVERY `A : Matrix (Fin n) (Fin n) ℤ`
     satisfying `IsElemOrSign A` factors as the exact matrix product of a finite list of
     **unit** handle slides and orientation flips!
2. **Block-Parallel Decomposition of `BlockElementaryG` & `BlockElementaryF`**:
   - Proves **`blockElementaryG_unitSlide_decomposition`** and
     **`blockElementaryF_unitSlide_decomposition`**: each parallel round `(U, V)` produced by
     `ControlledUnimodular.controlled_unimodular_reduction` decomposes into independent finite lists
     of unit slides on **pairwise disjoint** slab blocks `{2k, 2k+1}` (for `U`) and `{2k+1, 2k+2}`
     (for `V`)!
3. **Parallel Disjoint Slab Isotopy Pasting & Controlled Tracking**:
   - Proves **`compose_unitSlide_isotopies_in_slab`**: composing a finite list of unit handle-slide
     isotopies supported inside a slab neighborhood `W` yields a single `GlobalIsotopy M` supported
     in `W`, automatically preserving `< ε` control tracks whenever `HasControlDiameter r ε W`!
   - Proves **`parallel_slab_slides_realize_blockG`** and **`parallel_slab_slides_realize_blockF`**:
     simultaneously executes all per-block unit slide lists across the infinite family of disjoint
     slabs `k : ℕ` via `Handlebody5D.paste_locallyFinite_isotopies`, producing ONE global
     `GlobalIsotopy M` with `< ε` control tracks realizing `U` (resp. `V`) on every block!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Function unitInterval
open Poincare4DModern.Core Poincare4DModern.Algebra Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-! ### Part 1: Unit Handle-Slide & Orientation-Flip Factorization of `IsElemOrSign` -/

section UnitSlideFactorization

/-- A single geometric elementary 5D handle operation on `n` handles inside one slab block:
- `unitSlide i j hij true`: slide handle `i` once positively over handle `j` (`+1` transvection);
- `unitSlide i j hij false`: slide handle `i` once negatively over handle `j` (`-1` transvection);
- `flipOrient k`: reverse the orientation of handle `k` (diagonal `-1` at `k`). -/
inductive UnitSlideOp (n : ℕ) where
  | unitSlide (i j : Fin n) (hij : i ≠ j) (pos : Bool) : UnitSlideOp n
  | flipOrient (k : Fin n) : UnitSlideOp n

/-- The unimodular integer matrix associated to a single `UnitSlideOp n`. -/
def UnitSlideOp.toMatrix {n : ℕ} : UnitSlideOp n → Matrix (Fin n) (Fin n) ℤ
  | .unitSlide i j _ true => Matrix.transvection i j 1
  | .unitSlide i j _ false => Matrix.transvection i j (-1)
  | .flipOrient k => Matrix.diagonal (fun i => if i = k then (-1 : ℤ) else 1)

/-- Product matrix of a finite sequence of `UnitSlideOp n` operations (applied right-to-left). -/
def unitSlideListMatrix {n : ℕ} : List (UnitSlideOp n) → Matrix (Fin n) (Fin n) ℤ
  | [] => 1
  | op :: ops => op.toMatrix * unitSlideListMatrix ops

lemma unitSlideListMatrix_nil {n : ℕ} :
    unitSlideListMatrix ([] : List (UnitSlideOp n)) = 1 := rfl

lemma unitSlideListMatrix_cons {n : ℕ} (op : UnitSlideOp n) (ops : List (UnitSlideOp n)) :
    unitSlideListMatrix (op :: ops) = op.toMatrix * unitSlideListMatrix ops := rfl

lemma unitSlideListMatrix_append {n : ℕ} (l₁ l₂ : List (UnitSlideOp n)) :
    unitSlideListMatrix (l₁ ++ l₂) = unitSlideListMatrix l₁ * unitSlideListMatrix l₂ := by
  induction l₁ with
  | nil => simp [unitSlideListMatrix]
  | cons op rest ih =>
    simp only [List.cons_append, unitSlideListMatrix, ih, Matrix.mul_assoc]

lemma unitSlideOp_isElemOrSign {n : ℕ} (op : UnitSlideOp n) :
    IsElemOrSign op.toMatrix := by
  cases op with
  | unitSlide i j hij pos =>
    cases pos
    · exact IsElemOrSign.transvection i j hij (-1)
    · exact IsElemOrSign.transvection i j hij 1
  | flipOrient k =>
    exact IsElemOrSign.negDiag k

lemma unitSlideListMatrix_isElemOrSign {n : ℕ} (ops : List (UnitSlideOp n)) :
    IsElemOrSign (unitSlideListMatrix ops) := by
  induction ops with
  | nil => exact IsElemOrSign.one
  | cons op rest ih => exact IsElemOrSign.mul (unitSlideOp_isElemOrSign op) ih

/-- Multiplication law for same-pair transvections:
`transvection i j a * transvection i j b = transvection i j (a + b)` for `i ≠ j`. -/
lemma transvection_mul_same {n : ℕ} {i j : Fin n} (hij : i ≠ j) (a b : ℤ) :
    Matrix.transvection i j a * Matrix.transvection i j b = Matrix.transvection i j (a + b) := by
  have hsingle_mul : Matrix.single i j a * Matrix.single i j b = (0 : Matrix (Fin n) (Fin n) ℤ) := by
    ext r s
    simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    split_ifs with h1 h2
    · exact False.elim (hij (h2.1.trans h1.2.symm))
    · simp
    · simp
    · simp
  have hsingle_add : Matrix.single i j a + Matrix.single i j b = Matrix.single i j (a + b) := by
    ext r s
    simp only [Matrix.add_apply, Matrix.single_apply]
    split_ifs <;> simp
  change (1 + Matrix.single i j a) * (1 + Matrix.single i j b) = 1 + Matrix.single i j (a + b)
  calc (1 + Matrix.single i j a) * (1 + Matrix.single i j b)
      = 1 + Matrix.single i j b + Matrix.single i j a + Matrix.single i j a * Matrix.single i j b := by
        rw [add_mul, mul_add, mul_add, one_mul, one_mul, mul_one, ← add_assoc]
    _ = 1 + (Matrix.single i j a + Matrix.single i j b) := by
        rw [hsingle_mul, add_zero, add_assoc, add_comm (Matrix.single i j b)]
    _ = 1 + Matrix.single i j (a + b) := by rw [hsingle_add]

lemma transvection_zero {n : ℕ} (i j : Fin n) :
    Matrix.transvection i j (0 : ℤ) = 1 := by
  ext r s
  simp [Matrix.transvection]

/-- Factor any nonnegative-integer transvection `transvection i j (m : ℤ)` into `m` unit `+1` slides. -/
lemma unitSlideList_transvection_nat {n : ℕ} (i j : Fin n) (hij : i ≠ j) (m : ℕ) :
    unitSlideListMatrix (List.replicate m (UnitSlideOp.unitSlide i j hij true)) =
      Matrix.transvection i j (m : ℤ) := by
  induction m with
  | zero =>
    simp [unitSlideListMatrix]
  | succ m ih =>
    rw [List.replicate_succ, unitSlideListMatrix_cons, ih]
    change Matrix.transvection i j 1 * Matrix.transvection i j (m : ℤ) =
      Matrix.transvection i j ((m + 1 : ℕ) : ℤ)
    rw [transvection_mul_same hij 1 (m : ℤ)]
    push_cast
    rw [add_comm]

/-- Factor any negative-integer transvection `transvection i j (-(m : ℤ))` into `m` unit `-1` slides. -/
lemma unitSlideList_transvection_neg_nat {n : ℕ} (i j : Fin n) (hij : i ≠ j) (m : ℕ) :
    unitSlideListMatrix (List.replicate m (UnitSlideOp.unitSlide i j hij false)) =
      Matrix.transvection i j (-(m : ℤ)) := by
  induction m with
  | zero =>
    simp [unitSlideListMatrix]
  | succ m ih =>
    rw [List.replicate_succ, unitSlideListMatrix_cons, ih]
    change Matrix.transvection i j (-1) * Matrix.transvection i j (-(m : ℤ)) =
      Matrix.transvection i j (-((m + 1 : ℕ) : ℤ))
    rw [transvection_mul_same hij (-1) (-(m : ℤ))]
    congr 1
    push_cast
    ring

/-- **Unit Handle-Slide Factorization Theorem**:
EVERY unimodular matrix `A : Matrix (Fin n) (Fin n) ℤ` satisfying `IsElemOrSign A` factors
into a finite list `ops : List (UnitSlideOp n)` of unit `±1` handle slides and orientation flips
such that `unitSlideListMatrix ops = A`! -/
theorem exists_unitSlideList_of_isElemOrSign {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : IsElemOrSign A) :
    ∃ ops : List (UnitSlideOp n), unitSlideListMatrix ops = A := by
  induction hA with
  | one =>
    exact ⟨[], rfl⟩
  | transvection i j hij c =>
    cases c with
    | ofNat m =>
      exact ⟨List.replicate m (UnitSlideOp.unitSlide i j hij true),
        unitSlideList_transvection_nat i j hij m⟩
    | negSucc m =>
      refine ⟨List.replicate (m + 1) (UnitSlideOp.unitSlide i j hij false), ?_⟩
      rw [unitSlideList_transvection_neg_nat i j hij (m + 1)]
      congr 1
  | negDiag k =>
    refine ⟨[UnitSlideOp.flipOrient k], ?_⟩
    simp [unitSlideListMatrix, UnitSlideOp.toMatrix]
  | mul _ _ ihA ihB =>
    rcases ihA with ⟨lA, hlA⟩
    rcases ihB with ⟨lB, hlB⟩
    exact ⟨lA ++ lB, by rw [unitSlideListMatrix_append, hlA, hlB]⟩

end UnitSlideFactorization

/-! ### Part 2: Parallel Slab Decomposition of `BlockElementaryG` and `BlockElementaryF` -/

section BlockParallelDecomposition

/-- Every `U : BlockElementaryG b` decomposes on each disjoint even-odd slab block
`{2k, 2k + 1}` (`k : ℕ`) into a finite list of unit `±1` handle slides and orientation flips! -/
theorem blockElementaryG_unitSlide_decomposition {b : ℕ → ℕ} (U : BlockElementaryG b) :
    ∀ k : ℕ, ∃ ops : List (UnitSlideOp (b (2 * k) + b (2 * k + 1))),
      unitSlideListMatrix ops = LinearMap.toMatrix' (U.blockEquiv k).toLinearMap :=
  fun k => exists_unitSlideList_of_isElemOrSign (U.isElem k)

/-- Every `V : BlockElementaryF a` decomposes on slab `0` AND on each disjoint odd-even slab block
`{2k + 1, 2k + 2}` (`k : ℕ`) into finite lists of unit `±1` handle slides and orientation flips! -/
theorem blockElementaryF_unitSlide_decomposition {a : ℕ → ℕ} (V : BlockElementaryF a) :
    (∃ ops₀ : List (UnitSlideOp (a 0)),
      unitSlideListMatrix ops₀ = LinearMap.toMatrix' V.zeroEquiv.toLinearMap) ∧
    (∀ k : ℕ, ∃ ops : List (UnitSlideOp (a (2 * k + 1) + a (2 * k + 2))),
      unitSlideListMatrix ops = LinearMap.toMatrix' (V.stepEquiv k).toLinearMap) :=
  ⟨exists_unitSlideList_of_isElemOrSign V.zeroIsElem,
   fun k => exists_unitSlideList_of_isElemOrSign (V.stepIsElem k)⟩

end BlockParallelDecomposition

/-! ### Part 3: Geometric Slab-Slide Realization & Parallel Global Isotopy Pasting -/

section ParallelGeometricSlides

variable {M : Type*} [TopologicalSpace M]

/-- Compose a finite list of `GlobalIsotopy M` supported inside a single slab neighborhood `W`
(applied right-to-left to match matrix multiplication order `op :: ops`). -/
def composeSlabIsotopies : List (GlobalIsotopy M) → GlobalIsotopy M
  | [] => GlobalIsotopy.refl M
  | F :: Fs => F.comp (composeSlabIsotopies Fs)

lemma composeSlabIsotopies_fixed_outside (W : Set M) (Fs : List (GlobalIsotopy M))
    (hfix : ∀ F ∈ Fs, ∀ t x, x ∉ W → F.homeo t x = x) :
    ∀ t x, x ∉ W → (composeSlabIsotopies Fs).homeo t x = x := by
  induction Fs with
  | nil => intro _ _ _; rfl
  | cons F rest ih =>
    intro t x hx
    exact F.comp_fixed_outside (composeSlabIsotopies rest)
      (ih fun G hG => hfix G (List.mem_cons_of_mem F hG))
      (hfix F List.mem_cons_self) t hx

/-- Composing any finite list of unit-slide isotopies supported inside a slab neighborhood `W` of
`r`-diameter `< ε` automatically produces a single `GlobalIsotopy M` with `< ε` control tracks! -/
theorem composeSlabIsotopies_hasControlTracks {r : M → HalfLine} {ε : ControlRadius}
    (W : Set M) (Fs : List (GlobalIsotopy M))
    (hfix : ∀ F ∈ Fs, ∀ t x, x ∉ W → F.homeo t x = x)
    (hsmall : HasControlDiameter r ε W) :
    (composeSlabIsotopies Fs).HasControlTracks r ε :=
  hasControlTracks_of_support_small (composeSlabIsotopies Fs)
    (composeSlabIsotopies_fixed_outside W Fs hfix) hsmall

/-- A geometric realization of a finite list of `UnitSlideOp n` inside a single slab neighborhood
`W ⊆ M`: transforms an initial handle-sphere family `S₀` and its algebraic pairing matrix `Λ₀`
step-by-step into `S_final` with pairing matrix `unitSlideListMatrix ops * Λ₀` (left-action, for
3-handle slides `U`) or `Λ₀ * unitSlideListMatrix ops` (right-action, for 2-handle slides `V`),
via a `GlobalIsotopy M` fixing `Wᶜ` pointwise! -/
structure LocalUnitSlideOracle (M : Type*) [TopologicalSpace M] (W : Set M) (n : ℕ) where
  State : Type*
  matrix : State → Matrix (Fin n) (Fin n) ℤ
  step : State → UnitSlideOp n → State
  stepIsotopy : State → UnitSlideOp n → GlobalIsotopy M
  stepIsotopy_fixed : ∀ st op t x, x ∉ W → (stepIsotopy st op).homeo t x = x
  step_matrix_left : ∀ st op, matrix (step st op) = op.toMatrix * matrix st

/-- Run a finite list of `UnitSlideOp n` right-to-left on a `LocalUnitSlideOracle`. -/
def LocalUnitSlideOracle.runList {W : Set M} {n : ℕ}
    (O : LocalUnitSlideOracle M W n) :
    List (UnitSlideOp n) → O.State → O.State × GlobalIsotopy M
  | [], st => (st, GlobalIsotopy.refl M)
  | op :: ops, st =>
    let res := O.runList ops st
    (O.step res.1 op, (O.stepIsotopy res.1 op).comp res.2)

lemma LocalUnitSlideOracle.runList_matrix {W : Set M} {n : ℕ}
    (O : LocalUnitSlideOracle M W n) (ops : List (UnitSlideOp n)) (st : O.State) :
    O.matrix (O.runList ops st).1 = unitSlideListMatrix ops * O.matrix st := by
  induction ops with
  | nil => simp [LocalUnitSlideOracle.runList, unitSlideListMatrix]
  | cons op rest ih =>
    simp only [LocalUnitSlideOracle.runList, unitSlideListMatrix_cons, O.step_matrix_left, ih,
      Matrix.mul_assoc]

lemma LocalUnitSlideOracle.runList_fixed {W : Set M} {n : ℕ}
    (O : LocalUnitSlideOracle M W n) (ops : List (UnitSlideOp n)) (st : O.State) :
    ∀ t x, x ∉ W → (O.runList ops st).2.homeo t x = x := by
  induction ops with
  | nil => intro _ _ _; rfl
  | cons op rest ih =>
    intro t x hx
    exact (O.stepIsotopy (O.runList rest st).1 op).comp_fixed_outside (O.runList rest st).2
      ih (O.stepIsotopy_fixed _ op) t hx

/-- **Parallel Realization of an Infinite `BlockElementaryG b` Handle-Slide Round**:
Given a locally finite, pairwise disjoint family of slab neighborhoods `W : ℕ → Set M` (with
`HasControlDiameter r ε (W k)` for every `k`) and a local unit-slide oracle `O k` in each slab
`W k` for the `b (2*k) + b (2*k+1)` handles in slabs `{2k, 2k+1}`, ANY `U : BlockElementaryG b`
is realized simultaneously across ALL `k : ℕ` by a SINGLE global `GlobalIsotopy M` with `< ε`
control tracks everywhere on `M`, updating every block matrix by `U.blockEquiv k`! -/
theorem parallel_slab_slides_realize_blockG
    {r : M → HalfLine} {ε : ControlRadius} {b : ℕ → ℕ}
    (U : BlockElementaryG b)
    (W : ℕ → Set M)
    (hlf : LocallyFinite W)
    (hdisj : Pairwise (Function.onFun Disjoint W))
    (hsmall : ∀ k, HasControlDiameter r ε (W k))
    (O : ∀ k : ℕ, LocalUnitSlideOracle M (W k) (b (2 * k) + b (2 * k + 1)))
    (st₀ : ∀ k : ℕ, (O k).State) :
    ∃ (F_global : GlobalIsotopy M) (st₁ : ∀ k : ℕ, (O k).State),
      F_global.HasControlTracks r ε ∧
      (∀ k, (O k).matrix (st₁ k) =
        LinearMap.toMatrix' (U.blockEquiv k).toLinearMap * (O k).matrix (st₀ k)) ∧
      (∀ t x, (∀ k, x ∉ W k) → F_global.homeo t x = x) := by
  have hdec := blockElementaryG_unitSlide_decomposition U
  let ops : ∀ k : ℕ, List (UnitSlideOp (b (2 * k) + b (2 * k + 1))) := fun k => (hdec k).choose
  have hops : ∀ k : ℕ,
      unitSlideListMatrix (ops k) = LinearMap.toMatrix' (U.blockEquiv k).toLinearMap :=
    fun k => (hdec k).choose_spec
  let F_slab : ℕ → GlobalIsotopy M := fun k => ((O k).runList (ops k) (st₀ k)).2
  let st₁ : ∀ k : ℕ, (O k).State := fun k => ((O k).runList (ops k) (st₀ k)).1
  have hsupp : ∀ k (t : unitInterval) x, x ∉ W k → (F_slab k).homeo t x = x :=
    fun k => (O k).runList_fixed (ops k) (st₀ k)
  let F_global : GlobalIsotopy M := paste_locallyFinite_isotopies W F_slab hlf hdisj hsupp
  refine ⟨F_global, st₁,
    hasControlTracks_paste_locallyFinite W F_slab hlf hdisj hsupp hsmall,
    fun k => by rw [(O k).runList_matrix (ops k) (st₀ k), hops k],
    fun t x hx => paste_locallyFinite_isotopies_apply_outside W F_slab hlf hdisj hsupp t hx⟩

/-- **Parallel Realization of an Infinite `BlockElementaryF a` Handle-Slide Round**:
Symmetric shifted-block theorem for `V : BlockElementaryF a` acting simultaneously on slab `0`
(`Option.none`) and all disjoint odd-even slab blocks `{2k + 1, 2k + 2}` (`Option.some k`)! -/
theorem parallel_slab_slides_realize_blockF
    {r : M → HalfLine} {ε : ControlRadius} {a : ℕ → ℕ}
    (V : BlockElementaryF a)
    (W : Option ℕ → Set M)
    (hlf : LocallyFinite W)
    (hdisj : Pairwise (Function.onFun Disjoint W))
    (hsmall : ∀ idx, HasControlDiameter r ε (W idx))
    (O₀ : LocalUnitSlideOracle M (W none) (a 0))
    (st₀_zero : O₀.State)
    (O : ∀ k : ℕ, LocalUnitSlideOracle M (W (some k)) (a (2 * k + 1) + a (2 * k + 2)))
    (st₀ : ∀ k : ℕ, (O k).State) :
    ∃ (F_global : GlobalIsotopy M) (st₁_zero : O₀.State) (st₁ : ∀ k : ℕ, (O k).State),
      F_global.HasControlTracks r ε ∧
      O₀.matrix st₁_zero = LinearMap.toMatrix' V.zeroEquiv.toLinearMap * O₀.matrix st₀_zero ∧
      (∀ k, (O k).matrix (st₁ k) =
        LinearMap.toMatrix' (V.stepEquiv k).toLinearMap * (O k).matrix (st₀ k)) ∧
      (∀ t x, (∀ idx, x ∉ W idx) → F_global.homeo t x = x) := by
  obtain ⟨hdec₀, hdec⟩ := blockElementaryF_unitSlide_decomposition V
  let ops₀ : List (UnitSlideOp (a 0)) := hdec₀.choose
  have hops₀ : unitSlideListMatrix ops₀ = LinearMap.toMatrix' V.zeroEquiv.toLinearMap :=
    hdec₀.choose_spec
  let ops : ∀ k : ℕ, List (UnitSlideOp (a (2 * k + 1) + a (2 * k + 2))) := fun k => (hdec k).choose
  have hops : ∀ k : ℕ,
      unitSlideListMatrix (ops k) = LinearMap.toMatrix' (V.stepEquiv k).toLinearMap :=
    fun k => (hdec k).choose_spec
  let F_slab : Option ℕ → GlobalIsotopy M
    | none => (O₀.runList ops₀ st₀_zero).2
    | some k => ((O k).runList (ops k) (st₀ k)).2
  let st₁_zero : O₀.State := (O₀.runList ops₀ st₀_zero).1
  let st₁ : ∀ k : ℕ, (O k).State := fun k => ((O k).runList (ops k) (st₀ k)).1
  have hsupp : ∀ idx (t : unitInterval) x, x ∉ W idx → (F_slab idx).homeo t x = x := by
    intro idx
    cases idx with
    | none => exact O₀.runList_fixed ops₀ st₀_zero
    | some k => exact (O k).runList_fixed (ops k) (st₀ k)
  let F_global : GlobalIsotopy M := paste_locallyFinite_isotopies W F_slab hlf hdisj hsupp
  refine ⟨F_global, st₁_zero, st₁,
    hasControlTracks_paste_locallyFinite W F_slab hlf hdisj hsupp hsmall,
    by rw [O₀.runList_matrix ops₀ st₀_zero, hops₀],
    fun k => by rw [(O k).runList_matrix (ops k) (st₀ k), hops k],
    fun t x hx => paste_locallyFinite_isotopies_apply_outside W F_slab hlf hdisj hsupp t hx⟩

end ParallelGeometricSlides

end Poincare4DModern.Outer
