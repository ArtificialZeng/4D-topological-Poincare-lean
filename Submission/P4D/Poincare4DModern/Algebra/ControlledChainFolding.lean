import Submission.P4D.Port436
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.Pi
import Submission.P4D.Poincare4DModern.Algebra.ControlledUnimodular

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Controlled 5D Handlebody Chain-Complex Folding & Coarse-Graining to Spread-1
(Milnor *Lectures on the h-Cobordism Theorem* §6, Freedman–Quinn §§7.6–7.7, Ranicki)

In a 5-dimensional proper h-cobordism `(W; M₀, M₁)` with a controlled Morse handlebody over
`[0, ∞)`, handles of indices `0, 1, 2, 3, 4, 5` form a locally finite `ℕ`-graded free `ℤ`-chain
complex
`0 ← C₀ ←^{∂₁} C₁ ←^{∂₂} C₂ ←^{∂₃} C₃ ←^{∂₄} C₄ ←^{∂₅} C₅ ← 0`
with bounded `[0, ∞)`-spread `≤ d`, equipped with a bounded-spread contracting homotopy
`s_k : C_k → C_{k+1}` (`∂_{k+1} ∘ s_k + s_{k-1} ∘ ∂_k = id`) induced by the `< δ` deformation
retraction from `ProperControlMap.exists_proper_control_map`.

This module proves the complete algebraic reduction to `ControlledUnimodular`:
1. **Whitehead–Milnor–Ranicki Folding Isomorphism (`ContractibleComplex6.foldingEquiv`)**:
   For ANY 6-term chain complex `(C₀..C₅, ∂)` with contracting homotopy `s`, the odd-to-even
   folding map `Φ = ∂ + s : C₁ × C₃ × C₅ → C₀ × C₂ × C₄` is a linear isomorphism with explicit
   inverse `Φ⁻¹ = (∂ + s) ∘ (id - s² + s⁴)` (using `∂ ∘ s² = s² ∘ ∂` and `s⁶ = 0`)!
2. **Exact Graded Folding Spread Control (`ControlledComplex6.foldingGradedEquiv`,
   `foldingGradedEquiv_fwd_spread`, `foldingGradedEquiv_inv_spread`)**:
   If `∂` and `s` have `[0, ∞)`-spread `≤ d`, then `Φ` has spread `≤ d` and `Φ⁻¹` has spread
   `≤ 5 * d`!
3. **Coarse-Graining / Rebinning to Spread-1 (`rebin_to_spreadOneIso`)**:
   Grouping `D ≥ 1` consecutive integer slabs `[k·D, (k+1)·D)` into a single coarse slab `k`
   converts ANY spread-`D` isomorphism `GradedFreeZ a ≃ₗ[ℤ] GradedFreeZ b` into an exact
   `SpreadOneIso (rebinRank D a) (rebinRank D b)`.
4. **Master Controlled 5D Algebraic Diagonalization (`controlled_5d_chain_diagonalization`)**:
   Composing (1), (2), (3), and `ControlledUnimodular.controlled_unimodular_reduction` yields
   two parallel disjoint rounds of bounded-spread elementary/sign handle slides `(U, V)` and
   a bounded-spread bijection `perm` diagonalizing the rebinned folded 2/3-handle intersection
   matrix to the exact Kronecker delta!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Algebra

open DirectSum

/-! ### Part 1: General 6-Term Chain Complex Folding (`(∂ + s)⁻¹ = (∂ + s)(1 - s² + s⁴)`) -/

section AbstractFolding

variable {C₀ C₁ C₂ C₃ C₄ C₅ : Type*}
  [AddCommGroup C₀]
  [AddCommGroup C₁]
  [AddCommGroup C₂]
  [AddCommGroup C₃]
  [AddCommGroup C₄]
  [AddCommGroup C₅]

/-- A 6-term `ℤ`-module chain complex `0 ← C₀ ← C₁ ← C₂ ← C₃ ← C₄ ← C₅ ← 0` equipped with a
contracting homotopy `s₀..s₄`. -/
structure ContractibleComplex6 (C₀ C₁ C₂ C₃ C₄ C₅ : Type*)
    [AddCommGroup C₀]
    [AddCommGroup C₁]
    [AddCommGroup C₂]
    [AddCommGroup C₃]
    [AddCommGroup C₄]
    [AddCommGroup C₅] where
  d₁ : C₁ →ₗ[ℤ] C₀
  d₂ : C₂ →ₗ[ℤ] C₁
  d₃ : C₃ →ₗ[ℤ] C₂
  d₄ : C₄ →ₗ[ℤ] C₃
  d₅ : C₅ →ₗ[ℤ] C₄
  d₁₂ : d₁.comp d₂ = 0
  d₂₃ : d₂.comp d₃ = 0
  d₃₄ : d₃.comp d₄ = 0
  d₄₅ : d₄.comp d₅ = 0
  s₀ : C₀ →ₗ[ℤ] C₁
  s₁ : C₁ →ₗ[ℤ] C₂
  s₂ : C₂ →ₗ[ℤ] C₃
  s₃ : C₃ →ₗ[ℤ] C₄
  s₄ : C₄ →ₗ[ℤ] C₅
  h₀ : d₁.comp s₀ = LinearMap.id
  h₁ : d₂.comp s₁ + s₀.comp d₁ = LinearMap.id
  h₂ : d₃.comp s₂ + s₁.comp d₂ = LinearMap.id
  h₃ : d₄.comp s₃ + s₂.comp d₃ = LinearMap.id
  h₄ : d₅.comp s₄ + s₃.comp d₄ = LinearMap.id
  h₅ : s₄.comp d₅ = LinearMap.id

namespace ContractibleComplex6

variable (K : ContractibleComplex6 C₀ C₁ C₂ C₃ C₄ C₅)

/-- Forward folding map `Φ = ∂ + s : C₁ × C₃ × C₅ → C₀ × C₂ × C₄`. -/
def foldFwd : (C₁ × C₃ × C₅) →ₗ[ℤ] (C₀ × C₂ × C₄) where
  toFun p := (K.d₁ p.1, K.s₁ p.1 + K.d₃ p.2.1, K.s₃ p.2.1 + K.d₅ p.2.2)
  map_add' p q := Prod.ext (by simp [map_add]) (Prod.ext (by simp [map_add]; abel) (by simp [map_add]; abel))
  map_smul' r p := Prod.ext (by change K.d₁ (r • p.1) = r • K.d₁ p.1; rw [map_smul])
    (Prod.ext
      (by change K.s₁ (r • p.1) + K.d₃ (r • p.2.1) = r • (K.s₁ p.1 + K.d₃ p.2.1); rw [map_smul, map_smul, smul_add])
      (by change K.s₃ (r • p.2.1) + K.d₅ (r • p.2.2) = r • (K.s₃ p.2.1 + K.d₅ p.2.2); rw [map_smul, map_smul, smul_add]))

/-- Dual folding map `Ψ = ∂ + s : C₀ × C₂ × C₄ → C₁ × C₃ × C₅`. -/
def foldDual : (C₀ × C₂ × C₄) →ₗ[ℤ] (C₁ × C₃ × C₅) where
  toFun q := (K.s₀ q.1 + K.d₂ q.2.1, K.s₂ q.2.1 + K.d₄ q.2.2, K.s₄ q.2.2)
  map_add' p q := Prod.ext (by simp [map_add]; abel) (Prod.ext (by simp [map_add]; abel) (by simp [map_add]))
  map_smul' r p := Prod.ext
    (by change K.s₀ (r • p.1) + K.d₂ (r • p.2.1) = r • (K.s₀ p.1 + K.d₂ p.2.1); rw [map_smul, map_smul, smul_add])
    (Prod.ext
      (by change K.s₂ (r • p.2.1) + K.d₄ (r • p.2.2) = r • (K.s₂ p.2.1 + K.d₄ p.2.2); rw [map_smul, map_smul, smul_add])
      (by change K.s₄ (r • p.2.2) = r • K.s₄ p.2.2; rw [map_smul]))

/-- Nilpotent degree-2 shift `s²` on `EvenSum`: `(c₀, c₂, c₄) ↦ (0, s₁(s₀ c₀), s₃(s₂ c₂))`. -/
def shiftEven : (C₀ × C₂ × C₄) →ₗ[ℤ] (C₀ × C₂ × C₄) where
  toFun q := (0, K.s₁ (K.s₀ q.1), K.s₃ (K.s₂ q.2.1))
  map_add' p q := Prod.ext (by simp) (Prod.ext (by simp [map_add]) (by simp [map_add]))
  map_smul' r p := Prod.ext (by change (0 : C₀) = r • (0 : C₀); rw [smul_zero])
    (Prod.ext
      (by change K.s₁ (K.s₀ (r • p.1)) = r • K.s₁ (K.s₀ p.1); rw [map_smul, map_smul])
      (by change K.s₃ (K.s₂ (r • p.2.1)) = r • K.s₃ (K.s₂ p.2.1); rw [map_smul, map_smul]))

/-- Nilpotent degree-2 shift `s²` on `OddSum`: `(c₁, c₃, c₅) ↦ (0, s₂(s₁ c₁), s₄(s₃ c₃))`. -/
def shiftOdd : (C₁ × C₃ × C₅) →ₗ[ℤ] (C₁ × C₃ × C₅) where
  toFun p := (0, K.s₂ (K.s₁ p.1), K.s₄ (K.s₃ p.2.1))
  map_add' p q := Prod.ext (by simp) (Prod.ext (by simp [map_add]) (by simp [map_add]))
  map_smul' r p := Prod.ext (by change (0 : C₁) = r • (0 : C₁); rw [smul_zero])
    (Prod.ext
      (by change K.s₂ (K.s₁ (r • p.1)) = r • K.s₂ (K.s₁ p.1); rw [map_smul, map_smul])
      (by change K.s₄ (K.s₃ (r • p.2.1)) = r • K.s₄ (K.s₃ p.2.1); rw [map_smul, map_smul]))

lemma foldFwd_comp_foldDual (q : C₀ × C₂ × C₄) :
    K.foldFwd (K.foldDual q) = q + K.shiftEven q := by
  rcases q with ⟨c₀, c₂, c₄⟩
  have hd₁s₀ : K.d₁ (K.s₀ c₀) = c₀ := LinearMap.congr_fun K.h₀ c₀
  have hd₁d₂ : K.d₁ (K.d₂ c₂) = 0 := LinearMap.congr_fun K.d₁₂ c₂
  have h2 : K.d₃ (K.s₂ c₂) + K.s₁ (K.d₂ c₂) = c₂ := LinearMap.congr_fun K.h₂ c₂
  have hd₃d₄ : K.d₃ (K.d₄ c₄) = 0 := LinearMap.congr_fun K.d₃₄ c₄
  have h4 : K.d₅ (K.s₄ c₄) + K.s₃ (K.d₄ c₄) = c₄ := LinearMap.congr_fun K.h₄ c₄
  ext
  · change K.d₁ (K.s₀ c₀ + K.d₂ c₂) = c₀ + 0
    rw [map_add, hd₁s₀, hd₁d₂, add_zero]
  · change K.s₁ (K.s₀ c₀ + K.d₂ c₂) + K.d₃ (K.s₂ c₂ + K.d₄ c₄) = c₂ + K.s₁ (K.s₀ c₀)
    rw [map_add, map_add, hd₃d₄, add_zero]
    calc K.s₁ (K.s₀ c₀) + K.s₁ (K.d₂ c₂) + K.d₃ (K.s₂ c₂)
        = (K.d₃ (K.s₂ c₂) + K.s₁ (K.d₂ c₂)) + K.s₁ (K.s₀ c₀) := by abel
      _ = c₂ + K.s₁ (K.s₀ c₀) := by rw [h2]
  · change K.s₃ (K.s₂ c₂ + K.d₄ c₄) + K.d₅ (K.s₄ c₄) = c₄ + K.s₃ (K.s₂ c₂)
    rw [map_add]
    calc K.s₃ (K.s₂ c₂) + K.s₃ (K.d₄ c₄) + K.d₅ (K.s₄ c₄)
        = (K.d₅ (K.s₄ c₄) + K.s₃ (K.d₄ c₄)) + K.s₃ (K.s₂ c₂) := by abel
      _ = c₄ + K.s₃ (K.s₂ c₂) := by rw [h4]

lemma foldDual_comp_foldFwd (p : C₁ × C₃ × C₅) :
    K.foldDual (K.foldFwd p) = p + K.shiftOdd p := by
  rcases p with ⟨c₁, c₃, c₅⟩
  have h1 : K.d₂ (K.s₁ c₁) + K.s₀ (K.d₁ c₁) = c₁ := LinearMap.congr_fun K.h₁ c₁
  have hd₂d₃ : K.d₂ (K.d₃ c₃) = 0 := LinearMap.congr_fun K.d₂₃ c₃
  have h3 : K.d₄ (K.s₃ c₃) + K.s₂ (K.d₃ c₃) = c₃ := LinearMap.congr_fun K.h₃ c₃
  have hd₄d₅ : K.d₄ (K.d₅ c₅) = 0 := LinearMap.congr_fun K.d₄₅ c₅
  have h5 : K.s₄ (K.d₅ c₅) = c₅ := LinearMap.congr_fun K.h₅ c₅
  ext
  · change K.s₀ (K.d₁ c₁) + K.d₂ (K.s₁ c₁ + K.d₃ c₃) = c₁ + 0
    rw [map_add, hd₂d₃, add_zero]
    calc K.s₀ (K.d₁ c₁) + K.d₂ (K.s₁ c₁)
        = K.d₂ (K.s₁ c₁) + K.s₀ (K.d₁ c₁) := by abel
      _ = c₁ := h1
      _ = c₁ + 0 := (add_zero c₁).symm
  · change K.s₂ (K.s₁ c₁ + K.d₃ c₃) + K.d₄ (K.s₃ c₃ + K.d₅ c₅) = c₃ + K.s₂ (K.s₁ c₁)
    rw [map_add, map_add, hd₄d₅, add_zero]
    calc K.s₂ (K.s₁ c₁) + K.s₂ (K.d₃ c₃) + K.d₄ (K.s₃ c₃)
        = (K.d₄ (K.s₃ c₃) + K.s₂ (K.d₃ c₃)) + K.s₂ (K.s₁ c₁) := by abel
      _ = c₃ + K.s₂ (K.s₁ c₁) := by rw [h3]
  · change K.s₄ (K.s₃ c₃ + K.d₅ c₅) = c₅ + K.s₄ (K.s₃ c₃)
    rw [map_add, h5]
    abel

lemma shiftEven_cube (q : C₀ × C₂ × C₄) :
    K.shiftEven (K.shiftEven (K.shiftEven q)) = 0 := by
  ext <;> simp [shiftEven]

lemma shiftOdd_cube (p : C₁ × C₃ × C₅) :
    K.shiftOdd (K.shiftOdd (K.shiftOdd p)) = 0 := by
  ext <;> simp [shiftOdd]

lemma foldDual_shiftEven (q : C₀ × C₂ × C₄) :
    K.foldDual (K.shiftEven q) = K.shiftOdd (K.foldDual q) := by
  have h1 := congrArg K.foldDual (K.foldFwd_comp_foldDual q)
  have h2 := K.foldDual_comp_foldFwd (K.foldDual q)
  rw [h2, map_add] at h1
  exact add_left_cancel h1.symm

/-- Explicit polynomial inverse `(1 - s² + s⁴) : EvenSum → EvenSum` to `1 + shiftEven`. -/
def invOnePlusShiftEven : (C₀ × C₂ × C₄) →ₗ[ℤ] (C₀ × C₂ × C₄) :=
  LinearMap.id - K.shiftEven + K.shiftEven.comp K.shiftEven

/-- Explicit inverse `foldInv = foldDual ∘ (1 - s² + s⁴) : C₀ × C₂ × C₄ → C₁ × C₃ × C₅`! -/
def foldInv : (C₀ × C₂ × C₄) →ₗ[ℤ] (C₁ × C₃ × C₅) :=
  K.foldDual.comp K.invOnePlusShiftEven

lemma foldFwd_comp_foldInv (q : C₀ × C₂ × C₄) :
    K.foldFwd (K.foldInv q) = q := by
  change K.foldFwd (K.foldDual (q - K.shiftEven q + K.shiftEven (K.shiftEven q))) = q
  rw [K.foldFwd_comp_foldDual]
  simp only [map_add, map_sub, K.shiftEven_cube]
  abel

lemma foldInv_comp_foldFwd (p : C₁ × C₃ × C₅) :
    K.foldInv (K.foldFwd p) = p := by
  change K.foldDual (K.foldFwd p - K.shiftEven (K.foldFwd p) +
    K.shiftEven (K.shiftEven (K.foldFwd p))) = p
  rw [map_add, map_sub, K.foldDual_comp_foldFwd, K.foldDual_shiftEven,
    K.foldDual_shiftEven, K.foldDual_shiftEven, K.foldDual_comp_foldFwd]
  simp only [map_add, K.shiftOdd_cube]
  abel

/-- **Whitehead–Milnor–Ranicki Folding Linear Equivalence**:
Every contractible 6-term `ℤ`-chain complex folds to an explicit linear equivalence
`C₁ × C₃ × C₅ ≃ₗ[ℤ] C₀ × C₂ × C₄` via `Φ = ∂ + s` and `Φ⁻¹ = (∂ + s)(1 - s² + s⁴)`! -/
def foldingEquiv : (C₁ × C₃ × C₅) ≃ₗ[ℤ] (C₀ × C₂ × C₄) :=
  LinearEquiv.ofLinearMap K.foldFwd K.foldInv
    (LinearMap.ext K.foldFwd_comp_foldInv)
    (LinearMap.ext K.foldInv_comp_foldFwd)

end ContractibleComplex6

end AbstractFolding

/-! ### Part 2: Bounded-Spread Maps on `GradedFreeZ` & Graded Folding Spread Control -/

section BoundedSpread

/-- A linear map `L : GradedFreeZ a →ₗ[ℤ] GradedFreeZ b` has `[0, ∞)`-spread `≤ D` if
every generator in slab `n` maps into slabs `m` with `|(m : ℤ) - (n : ℤ)| ≤ D`. -/
def HasSpread {a b : ℕ → ℕ} (D : ℕ) (L : GradedFreeZ a →ₗ[ℤ] GradedFreeZ b) : Prop :=
  ∀ (n m : ℕ) (v : Fin (a n) → ℤ),
    (D : ℤ) < |(m : ℤ) - (n : ℤ)| →
    L (DirectSum.of (fun k => Fin (a k) → ℤ) n v) m = 0

lemma HasSpread.zero {a b : ℕ → ℕ} (D : ℕ) :
    HasSpread D (0 : GradedFreeZ a →ₗ[ℤ] GradedFreeZ b) := fun _ _ _ _ => rfl

lemma HasSpread.id {a : ℕ → ℕ} (D : ℕ) :
    HasSpread D (LinearMap.id : GradedFreeZ a →ₗ[ℤ] GradedFreeZ a) := by
  intro n m v hnm
  have hne : m ≠ n := fun h => by subst h; simp at hnm; omega
  exact DirectSum.of_eq_of_ne (β := fun k => Fin (a k) → ℤ) n m v hne

lemma HasSpread.mono {a b : ℕ → ℕ} {D₁ D₂ : ℕ} (hD : D₁ ≤ D₂)
    {L : GradedFreeZ a →ₗ[ℤ] GradedFreeZ b} (hL : HasSpread D₁ L) :
    HasSpread D₂ L := fun n m v hnm =>
  hL n m v (lt_of_le_of_lt (by exact_mod_cast hD) hnm)

lemma HasSpread.add {a b : ℕ → ℕ} {D : ℕ} {L₁ L₂ : GradedFreeZ a →ₗ[ℤ] GradedFreeZ b}
    (h₁ : HasSpread D L₁) (h₂ : HasSpread D L₂) :
    HasSpread D (L₁ + L₂) := fun n m v hnm => by
  change (L₁ (DirectSum.of _ n v) + L₂ (DirectSum.of _ n v)) m = 0
  rw [DirectSum.add_apply, h₁ n m v hnm, h₂ n m v hnm, add_zero]

lemma HasSpread.sub {a b : ℕ → ℕ} {D : ℕ} {L₁ L₂ : GradedFreeZ a →ₗ[ℤ] GradedFreeZ b}
    (h₁ : HasSpread D L₁) (h₂ : HasSpread D L₂) :
    HasSpread D (L₁ - L₂) := fun n m v hnm => by
  change (L₁ (DirectSum.of _ n v) - L₂ (DirectSum.of _ n v)) m = 0
  rw [DirectSum.sub_apply, h₁ n m v hnm, h₂ n m v hnm, sub_zero]

/-- Spread is subadditive under composition of linear maps (`D₁ + D₂`)! -/
lemma HasSpread.comp {a b c : ℕ → ℕ} {D₁ D₂ : ℕ}
    {L₂ : GradedFreeZ b →ₗ[ℤ] GradedFreeZ c} {L₁ : GradedFreeZ a →ₗ[ℤ] GradedFreeZ b}
    (h₂ : HasSpread D₂ L₂) (h₁ : HasSpread D₁ L₁) :
    HasSpread (D₁ + D₂) (L₂.comp L₁) := by
  intro n m v hnm
  change L₂ (L₁ (DirectSum.of (fun k => Fin (a k) → ℤ) n v)) m = 0
  set y : GradedFreeZ b := L₁ (DirectSum.of (fun k => Fin (a k) → ℤ) n v)
  have hy_eq : y = ∑ k ∈ y.support, DirectSum.of (fun j => Fin (b j) → ℤ) k (y k) :=
    (DFinsupp.sum_single (f := y)).symm
  rw [hy_eq, map_sum, DFinsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hkn : (D₁ : ℤ) < |(k : ℤ) - (n : ℤ)|
  · have hyk : y k = 0 := h₁ n k v hkn
    rw [hyk, map_zero, map_zero]
    exact DirectSum.zero_apply m
  · have hkn' : |(k : ℤ) - (n : ℤ)| ≤ (D₁ : ℤ) := not_lt.mp hkn
    have hmk : (D₂ : ℤ) < |(m : ℤ) - (k : ℤ)| := by
      have htri : |(m : ℤ) - (n : ℤ)| ≤ |(m : ℤ) - (k : ℤ)| + |(k : ℤ) - (n : ℤ)| := by
        have := abs_add_le ((m : ℤ) - (k : ℤ)) ((k : ℤ) - (n : ℤ))
        simpa [sub_add_sub_cancel] using this
      push_cast at hnm
      linarith
    exact h₂ k m (y k) hmk

/-- Slab-wise sum of three rank functions. -/
abbrev tripleSumRank (a b c : ℕ → ℕ) (n : ℕ) : ℕ := a n + b n + c n

/-- Local slab linear equivalence `(Fin p → ℤ) × (Fin q → ℤ) × (Fin r → ℤ) ≃ₗ[ℤ] (Fin (p + q + r) → ℤ)`. -/
def tripleSlabEquiv (p q r : ℕ) :
    ((Fin p → ℤ) × (Fin q → ℤ) × (Fin r → ℤ)) ≃ₗ[ℤ] (Fin (p + q + r) → ℤ) :=
  ((LinearEquiv.refl ℤ (Fin p → ℤ)).prodCongr (prodFinEquiv q r)).trans
    ((prodFinEquiv p (q + r)).trans
      (castFun (by omega : p + (q + r) = p + q + r)))

/-- Slab-wise linear equivalence
`(GradedFreeZ a × GradedFreeZ b × GradedFreeZ c) ≃ₗ[ℤ] GradedFreeZ (tripleSumRank a b c)`. -/
private def tripleIn1 (a b c : ℕ → ℕ) (n : ℕ) :
    (Fin (a n) → ℤ) →ₗ[ℤ] (Fin (tripleSumRank a b c n) → ℤ) :=
  (tripleSlabEquiv (a n) (b n) (c n)).toLinearMap.comp
    (LinearMap.inl ℤ (Fin (a n) → ℤ) ((Fin (b n) → ℤ) × (Fin (c n) → ℤ)))

private def tripleIn2 (a b c : ℕ → ℕ) (n : ℕ) :
    (Fin (b n) → ℤ) →ₗ[ℤ] (Fin (tripleSumRank a b c n) → ℤ) :=
  (tripleSlabEquiv (a n) (b n) (c n)).toLinearMap.comp
    ((LinearMap.inr ℤ (Fin (a n) → ℤ) ((Fin (b n) → ℤ) × (Fin (c n) → ℤ))).comp
      (LinearMap.inl ℤ (Fin (b n) → ℤ) (Fin (c n) → ℤ)))

private def tripleIn3 (a b c : ℕ → ℕ) (n : ℕ) :
    (Fin (c n) → ℤ) →ₗ[ℤ] (Fin (tripleSumRank a b c n) → ℤ) :=
  (tripleSlabEquiv (a n) (b n) (c n)).toLinearMap.comp
    ((LinearMap.inr ℤ (Fin (a n) → ℤ) ((Fin (b n) → ℤ) × (Fin (c n) → ℤ))).comp
      (LinearMap.inr ℤ (Fin (b n) → ℤ) (Fin (c n) → ℤ)))

private def tripleLift1 (a b c : ℕ → ℕ) :
    GradedFreeZ a →ₗ[ℤ] GradedFreeZ (tripleSumRank a b c) :=
  DirectSum.toModule ℤ ℕ _ fun n =>
    (DirectSum.lof ℤ ℕ (fun k => Fin (tripleSumRank a b c k) → ℤ) n).comp (tripleIn1 a b c n)

private def tripleLift2 (a b c : ℕ → ℕ) :
    GradedFreeZ b →ₗ[ℤ] GradedFreeZ (tripleSumRank a b c) :=
  DirectSum.toModule ℤ ℕ _ fun n =>
    (DirectSum.lof ℤ ℕ (fun k => Fin (tripleSumRank a b c k) → ℤ) n).comp (tripleIn2 a b c n)

private def tripleLift3 (a b c : ℕ → ℕ) :
    GradedFreeZ c →ₗ[ℤ] GradedFreeZ (tripleSumRank a b c) :=
  DirectSum.toModule ℤ ℕ _ fun n =>
    (DirectSum.lof ℤ ℕ (fun k => Fin (tripleSumRank a b c k) → ℤ) n).comp (tripleIn3 a b c n)

private def tripleToF (a b c : ℕ → ℕ) :
    (GradedFreeZ a × GradedFreeZ b × GradedFreeZ c) →ₗ[ℤ]
      GradedFreeZ (tripleSumRank a b c) where
  toFun x := tripleLift1 a b c x.1 + tripleLift2 a b c x.2.1 + tripleLift3 a b c x.2.2
  map_add' x y := by simp [map_add]; abel
  map_smul' r x := by simp [map_smul, smul_add]

private def tripleInvBlock (a b c : ℕ → ℕ) (n : ℕ) :
    (Fin (tripleSumRank a b c n) → ℤ) →ₗ[ℤ]
      (GradedFreeZ a × GradedFreeZ b × GradedFreeZ c) where
  toFun v :=
    let t := (tripleSlabEquiv (a n) (b n) (c n)).symm v
    (DirectSum.lof ℤ ℕ _ n t.1, DirectSum.lof ℤ ℕ _ n t.2.1, DirectSum.lof ℤ ℕ _ n t.2.2)
  map_add' u v := Prod.ext (by simp [map_add])
    (Prod.ext (by simp [map_add]) (by simp [map_add]))
  map_smul' r v := by
    have hs := map_smul (tripleSlabEquiv (a n) (b n) (c n)).symm r v
    exact Prod.ext
      (by dsimp only [RingHom.id_apply]; rw [hs]; exact map_smul _ r _)
      (Prod.ext
        (by dsimp only [RingHom.id_apply]; rw [hs]; exact map_smul _ r _)
        (by dsimp only [RingHom.id_apply]; rw [hs]; exact map_smul _ r _))

private def tripleInvF (a b c : ℕ → ℕ) :
    GradedFreeZ (tripleSumRank a b c) →ₗ[ℤ]
      (GradedFreeZ a × GradedFreeZ b × GradedFreeZ c) :=
  DirectSum.toModule ℤ ℕ _ (tripleInvBlock a b c)

def tripleGradedEquiv (a b c : ℕ → ℕ) :
    (GradedFreeZ a × GradedFreeZ b × GradedFreeZ c) ≃ₗ[ℤ]
      GradedFreeZ (tripleSumRank a b c) := by
  have h1 : (tripleInvF a b c).comp (tripleLift1 a b c) =
      LinearMap.inl ℤ (GradedFreeZ a) (GradedFreeZ b × GradedFreeZ c) := by
    apply DirectSum.linearMap_ext; intro n; apply LinearMap.ext; intro v
    simp only [LinearMap.comp_apply, tripleLift1, tripleInvF, DirectSum.toModule_lof,
      tripleInvBlock, tripleIn1, LinearMap.inl_apply, LinearEquiv.coe_coe,
      LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.symm_apply_apply]
    exact Prod.ext rfl (Prod.ext (map_zero _) (map_zero _))
  have h2 : (tripleInvF a b c).comp (tripleLift2 a b c) =
      (LinearMap.inr ℤ (GradedFreeZ a) (GradedFreeZ b × GradedFreeZ c)).comp
        (LinearMap.inl ℤ (GradedFreeZ b) (GradedFreeZ c)) := by
    apply DirectSum.linearMap_ext; intro n; apply LinearMap.ext; intro v
    simp only [LinearMap.comp_apply, tripleLift2, tripleInvF, DirectSum.toModule_lof,
      tripleInvBlock, tripleIn2, LinearMap.inl_apply, LinearMap.inr_apply, LinearEquiv.coe_coe,
      LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.symm_apply_apply]
    exact Prod.ext (map_zero _) (Prod.ext rfl (map_zero _))
  have h3 : (tripleInvF a b c).comp (tripleLift3 a b c) =
      (LinearMap.inr ℤ (GradedFreeZ a) (GradedFreeZ b × GradedFreeZ c)).comp
        (LinearMap.inr ℤ (GradedFreeZ b) (GradedFreeZ c)) := by
    apply DirectSum.linearMap_ext; intro n; apply LinearMap.ext; intro v
    simp only [LinearMap.comp_apply, tripleLift3, tripleInvF, DirectSum.toModule_lof,
      tripleInvBlock, tripleIn3, LinearMap.inr_apply, LinearEquiv.coe_coe,
      LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.symm_apply_apply]
    exact Prod.ext (map_zero _) (Prod.ext (map_zero _) rfl)
  refine LinearEquiv.ofLinearMap (tripleToF a b c) (tripleInvF a b c) ?_ ?_
  · apply DirectSum.linearMap_ext; intro n; apply LinearMap.ext; intro v
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    set t := (tripleSlabEquiv (a n) (b n) (c n)).symm v
    have hinv : tripleInvF a b c (DirectSum.lof ℤ ℕ (fun k => Fin (tripleSumRank a b c k) → ℤ) n v) =
        (DirectSum.lof ℤ ℕ _ n t.1, DirectSum.lof ℤ ℕ _ n t.2.1, DirectSum.lof ℤ ℕ _ n t.2.2) := by
      dsimp only [tripleInvF]
      rw [DirectSum.toModule_lof]
      rfl
    have hl1 : tripleLift1 a b c (DirectSum.lof ℤ ℕ _ n t.1) =
        DirectSum.lof ℤ ℕ (fun k => Fin (tripleSumRank a b c k) → ℤ) n
          (tripleSlabEquiv (a n) (b n) (c n) (t.1, 0)) := by
      dsimp only [tripleLift1]; rw [DirectSum.toModule_lof]; rfl
    have hl2 : tripleLift2 a b c (DirectSum.lof ℤ ℕ _ n t.2.1) =
        DirectSum.lof ℤ ℕ (fun k => Fin (tripleSumRank a b c k) → ℤ) n
          (tripleSlabEquiv (a n) (b n) (c n) (0, (t.2.1, 0))) := by
      dsimp only [tripleLift2]; rw [DirectSum.toModule_lof]; rfl
    have hl3 : tripleLift3 a b c (DirectSum.lof ℤ ℕ _ n t.2.2) =
        DirectSum.lof ℤ ℕ (fun k => Fin (tripleSumRank a b c k) → ℤ) n
          (tripleSlabEquiv (a n) (b n) (c n) (0, (0, t.2.2))) := by
      dsimp only [tripleLift3]; rw [DirectSum.toModule_lof]; rfl
    rw [hinv]
    change tripleLift1 a b c (DirectSum.lof ℤ ℕ _ n t.1) +
        tripleLift2 a b c (DirectSum.lof ℤ ℕ _ n t.2.1) +
        tripleLift3 a b c (DirectSum.lof ℤ ℕ _ n t.2.2) = _
    rw [hl1, hl2, hl3, ← map_add, ← map_add, ← map_add, ← map_add]
    have hsum : (t.1, 0) + (0, (t.2.1, 0)) + (0, (0, t.2.2)) = t := by ext <;> simp
    rw [hsum]
    exact congrArg (DirectSum.lof ℤ ℕ (fun k => Fin (tripleSumRank a b c k) → ℤ) n)
      ((tripleSlabEquiv (a n) (b n) (c n)).apply_symm_apply v)
  · apply LinearMap.ext; rintro ⟨x₁, x₂, x₃⟩
    have e1 := LinearMap.congr_fun h1 x₁
    have e2 := LinearMap.congr_fun h2 x₂
    have e3 := LinearMap.congr_fun h3 x₃
    change tripleInvF a b c (tripleLift1 a b c x₁ + tripleLift2 a b c x₂ + tripleLift3 a b c x₃) =
      (x₁, x₂, x₃)
    rw [map_add, map_add]
    have e1' : tripleInvF a b c (tripleLift1 a b c x₁) = (x₁, 0, 0) := e1
    have e2' : tripleInvF a b c (tripleLift2 a b c x₂) = (0, x₂, 0) := e2
    have e3' : tripleInvF a b c (tripleLift3 a b c x₃) = (0, 0, x₃) := e3
    rw [e1', e2', e3']
    exact Prod.ext (by simp) (Prod.ext (by simp) (by simp))

lemma tripleGradedEquiv_apply_slab {a b c : ℕ → ℕ}
    (x : GradedFreeZ a × GradedFreeZ b × GradedFreeZ c) (m : ℕ) :
    tripleGradedEquiv a b c x m = tripleSlabEquiv (a m) (b m) (c m) (x.1 m, x.2.1 m, x.2.2 m) := by
  have h1 : ∀ (y : GradedFreeZ a),
      tripleLift1 a b c y m = tripleSlabEquiv (a m) (b m) (c m) (y m, (0, 0)) := by
    intro y
    induction y using DirectSum.induction_on with
    | zero =>
      rw [map_zero, DirectSum.zero_apply, DirectSum.zero_apply]
      exact (map_zero (tripleSlabEquiv (a m) (b m) (c m))).symm
    | of n v =>
      dsimp only [tripleLift1]
      rw [← DirectSum.lof_eq_of ℤ, DirectSum.toModule_lof]
      simp only [LinearMap.comp_apply, DirectSum.lof_eq_of, tripleIn1, LinearEquiv.coe_coe,
        LinearMap.inl_apply]
      by_cases hnm : m = n
      · subst hnm; simp; rfl
      · rw [DirectSum.of_eq_of_ne (β := fun k => Fin (tripleSumRank a b c k) → ℤ) n m _ hnm,
            DirectSum.of_eq_of_ne (β := fun k => Fin (a k) → ℤ) n m _ hnm]
        exact (map_zero (tripleSlabEquiv (a m) (b m) (c m))).symm
    | add y₁ y₂ ih₁ ih₂ =>
      rw [map_add, DirectSum.add_apply, ih₁, ih₂, DirectSum.add_apply, ← map_add]
      congr 1
  have h2 : ∀ (y : GradedFreeZ b),
      tripleLift2 a b c y m = tripleSlabEquiv (a m) (b m) (c m) (0, (y m, 0)) := by
    intro y
    induction y using DirectSum.induction_on with
    | zero =>
      rw [map_zero, DirectSum.zero_apply, DirectSum.zero_apply]
      exact (map_zero (tripleSlabEquiv (a m) (b m) (c m))).symm
    | of n v =>
      dsimp only [tripleLift2]
      rw [← DirectSum.lof_eq_of ℤ, DirectSum.toModule_lof]
      simp only [LinearMap.comp_apply, DirectSum.lof_eq_of, tripleIn2, LinearEquiv.coe_coe,
        LinearMap.inl_apply, LinearMap.inr_apply]
      by_cases hnm : m = n
      · subst hnm; simp
      · rw [DirectSum.of_eq_of_ne (β := fun k => Fin (tripleSumRank a b c k) → ℤ) n m _ hnm,
            DirectSum.of_eq_of_ne (β := fun k => Fin (b k) → ℤ) n m _ hnm]
        exact (map_zero (tripleSlabEquiv (a m) (b m) (c m))).symm
    | add y₁ y₂ ih₁ ih₂ =>
      rw [map_add, DirectSum.add_apply, ih₁, ih₂, DirectSum.add_apply, ← map_add]
      congr 1
  have h3 : ∀ (y : GradedFreeZ c),
      tripleLift3 a b c y m = tripleSlabEquiv (a m) (b m) (c m) (0, (0, y m)) := by
    intro y
    induction y using DirectSum.induction_on with
    | zero =>
      rw [map_zero, DirectSum.zero_apply, DirectSum.zero_apply]
      exact (map_zero (tripleSlabEquiv (a m) (b m) (c m))).symm
    | of n v =>
      dsimp only [tripleLift3]
      rw [← DirectSum.lof_eq_of ℤ, DirectSum.toModule_lof]
      simp only [LinearMap.comp_apply, DirectSum.lof_eq_of, tripleIn3, LinearEquiv.coe_coe,
        LinearMap.inr_apply]
      by_cases hnm : m = n
      · subst hnm; simp
      · rw [DirectSum.of_eq_of_ne (β := fun k => Fin (tripleSumRank a b c k) → ℤ) n m _ hnm,
            DirectSum.of_eq_of_ne (β := fun k => Fin (c k) → ℤ) n m _ hnm]
        exact (map_zero (tripleSlabEquiv (a m) (b m) (c m))).symm
    | add y₁ y₂ ih₁ ih₂ =>
      rw [map_add, DirectSum.add_apply, ih₁, ih₂, DirectSum.add_apply, ← map_add]
      congr 1
  change (tripleLift1 a b c x.1 + tripleLift2 a b c x.2.1 + tripleLift3 a b c x.2.2) m = _
  rw [DirectSum.add_apply, DirectSum.add_apply, h1 x.1, h2 x.2.1, h3 x.2.2, ← map_add, ← map_add]
  congr 1
  exact Prod.ext (by simp) (Prod.ext (by simp) (by simp))

lemma tripleGradedEquiv_symm_of {a b c : ℕ → ℕ} (n : ℕ) (v : Fin (tripleSumRank a b c n) → ℤ) :
    (tripleGradedEquiv a b c).symm (DirectSum.of (fun k => Fin (tripleSumRank a b c k) → ℤ) n v) =
      (DirectSum.of _ n ((tripleSlabEquiv (a n) (b n) (c n)).symm v).1,
       DirectSum.of _ n ((tripleSlabEquiv (a n) (b n) (c n)).symm v).2.1,
       DirectSum.of _ n ((tripleSlabEquiv (a n) (b n) (c n)).symm v).2.2) := by
  apply (tripleGradedEquiv a b c).injective
  rw [LinearEquiv.apply_symm_apply]
  ext m i
  rw [tripleGradedEquiv_apply_slab]
  by_cases hnm : m = n
  · subst hnm
    simp
  · rw [DirectSum.of_eq_of_ne (β := fun k => Fin (a k) → ℤ) n m _ hnm,
        DirectSum.of_eq_of_ne (β := fun k => Fin (b k) → ℤ) n m _ hnm,
        DirectSum.of_eq_of_ne (β := fun k => Fin (c k) → ℤ) n m _ hnm,
        DirectSum.of_eq_of_ne (β := fun k => Fin (tripleSumRank a b c k) → ℤ) n m _ hnm]
    have hzero : ((0 : Fin (a m) → ℤ), (0 : Fin (b m) → ℤ), (0 : Fin (c m) → ℤ)) = 0 := rfl
    rw [hzero, map_zero]

/-- A spread-`d` contractible 6-term graded free `ℤ`-chain complex over `[0, ∞)` representing
the controlled 5D handlebody of a proper h-cobordism. -/
structure ControlledComplex6 (r₀ r₁ r₂ r₃ r₄ r₅ : ℕ → ℕ) (d : ℕ) where
  complex : ContractibleComplex6
    (GradedFreeZ r₀) (GradedFreeZ r₁) (GradedFreeZ r₂)
    (GradedFreeZ r₃) (GradedFreeZ r₄) (GradedFreeZ r₅)
  spread_d₁ : HasSpread d complex.d₁
  spread_d₂ : HasSpread d complex.d₂
  spread_d₃ : HasSpread d complex.d₃
  spread_d₄ : HasSpread d complex.d₄
  spread_d₅ : HasSpread d complex.d₅
  spread_s₀ : HasSpread d complex.s₀
  spread_s₁ : HasSpread d complex.s₁
  spread_s₂ : HasSpread d complex.s₂
  spread_s₃ : HasSpread d complex.s₃
  spread_s₄ : HasSpread d complex.s₄

/-- The folded graded isomorphism `GradedFreeZ (r₁ + r₃ + r₅) ≃ₗ[ℤ] GradedFreeZ (r₀ + r₂ + r₄)`. -/
def ControlledComplex6.foldingGradedEquiv {r₀ r₁ r₂ r₃ r₄ r₅ : ℕ → ℕ} {d : ℕ}
    (K : ControlledComplex6 r₀ r₁ r₂ r₃ r₄ r₅ d) :
    GradedFreeZ (tripleSumRank r₁ r₃ r₅) ≃ₗ[ℤ] GradedFreeZ (tripleSumRank r₀ r₂ r₄) :=
  ((tripleGradedEquiv r₁ r₃ r₅).symm.trans K.complex.foldingEquiv).trans
    (tripleGradedEquiv r₀ r₂ r₄)

/-- Forward spread of the folded isomorphism is `≤ d`! -/
theorem ControlledComplex6.foldingGradedEquiv_fwd_spread {r₀ r₁ r₂ r₃ r₄ r₅ : ℕ → ℕ} {d : ℕ}
    (K : ControlledComplex6 r₀ r₁ r₂ r₃ r₄ r₅ d) :
    HasSpread d K.foldingGradedEquiv.toLinearMap := by
  intro n m v hnm
  change tripleGradedEquiv r₀ r₂ r₄
    (K.complex.foldFwd ((tripleGradedEquiv r₁ r₃ r₅).symm (DirectSum.of _ n v))) m = 0
  rw [tripleGradedEquiv_apply_slab, tripleGradedEquiv_symm_of]
  set t := (tripleSlabEquiv (r₁ n) (r₃ n) (r₅ n)).symm v
  have h0 : K.complex.d₁ (DirectSum.of _ n t.1) m = 0 := K.spread_d₁ n m t.1 hnm
  have h2 : (K.complex.s₁ (DirectSum.of _ n t.1) + K.complex.d₃ (DirectSum.of _ n t.2.1)) m = 0 := by
    rw [DirectSum.add_apply, K.spread_s₁ n m t.1 hnm, K.spread_d₃ n m t.2.1 hnm, add_zero]
  have h4 : (K.complex.s₃ (DirectSum.of _ n t.2.1) + K.complex.d₅ (DirectSum.of _ n t.2.2)) m = 0 := by
    rw [DirectSum.add_apply, K.spread_s₃ n m t.2.1 hnm, K.spread_d₅ n m t.2.2 hnm, add_zero]
  change tripleSlabEquiv (r₀ m) (r₂ m) (r₄ m)
    (K.complex.d₁ (DirectSum.of _ n t.1) m,
     (K.complex.s₁ (DirectSum.of _ n t.1) + K.complex.d₃ (DirectSum.of _ n t.2.1)) m,
     (K.complex.s₃ (DirectSum.of _ n t.2.1) + K.complex.d₅ (DirectSum.of _ n t.2.2)) m) = 0
  rw [h0, h2, h4]
  exact map_zero _

/-- Inverse spread of the folded isomorphism `(∂ + s)(1 - s² + s⁴)` is `≤ 5 * d`! -/
theorem ControlledComplex6.foldingGradedEquiv_inv_spread {r₀ r₁ r₂ r₃ r₄ r₅ : ℕ → ℕ} {d : ℕ}
    (K : ControlledComplex6 r₀ r₁ r₂ r₃ r₄ r₅ d) :
    HasSpread (5 * d) K.foldingGradedEquiv.symm.toLinearMap := by
  let gDual : GradedFreeZ (tripleSumRank r₀ r₂ r₄) →ₗ[ℤ] GradedFreeZ (tripleSumRank r₁ r₃ r₅) :=
    ((tripleGradedEquiv r₁ r₃ r₅).toLinearMap.comp K.complex.foldDual).comp
      (tripleGradedEquiv r₀ r₂ r₄).symm.toLinearMap
  let gShift : GradedFreeZ (tripleSumRank r₀ r₂ r₄) →ₗ[ℤ] GradedFreeZ (tripleSumRank r₀ r₂ r₄) :=
    ((tripleGradedEquiv r₀ r₂ r₄).toLinearMap.comp K.complex.shiftEven).comp
      (tripleGradedEquiv r₀ r₂ r₄).symm.toLinearMap
  have hgDual : HasSpread d gDual := by
    intro n m v hnm
    change tripleGradedEquiv r₁ r₃ r₅
      (K.complex.foldDual ((tripleGradedEquiv r₀ r₂ r₄).symm (DirectSum.of _ n v))) m = 0
    rw [tripleGradedEquiv_apply_slab, tripleGradedEquiv_symm_of]
    set t := (tripleSlabEquiv (r₀ n) (r₂ n) (r₄ n)).symm v
    have h1 : (K.complex.s₀ (DirectSum.of _ n t.1) + K.complex.d₂ (DirectSum.of _ n t.2.1)) m = 0 := by
      rw [DirectSum.add_apply, K.spread_s₀ n m t.1 hnm, K.spread_d₂ n m t.2.1 hnm, add_zero]
    have h3 : (K.complex.s₂ (DirectSum.of _ n t.2.1) + K.complex.d₄ (DirectSum.of _ n t.2.2)) m = 0 := by
      rw [DirectSum.add_apply, K.spread_s₂ n m t.2.1 hnm, K.spread_d₄ n m t.2.2 hnm, add_zero]
    have h5 : K.complex.s₄ (DirectSum.of _ n t.2.2) m = 0 := K.spread_s₄ n m t.2.2 hnm
    change tripleSlabEquiv (r₁ m) (r₃ m) (r₅ m)
      ((K.complex.s₀ (DirectSum.of _ n t.1) + K.complex.d₂ (DirectSum.of _ n t.2.1)) m,
       (K.complex.s₂ (DirectSum.of _ n t.2.1) + K.complex.d₄ (DirectSum.of _ n t.2.2)) m,
       K.complex.s₄ (DirectSum.of _ n t.2.2) m) = 0
    rw [h1, h3, h5]
    exact map_zero _
  have hgShift : HasSpread (2 * d) gShift := by
    intro n m v hnm
    change tripleGradedEquiv r₀ r₂ r₄
      (K.complex.shiftEven ((tripleGradedEquiv r₀ r₂ r₄).symm (DirectSum.of _ n v))) m = 0
    rw [tripleGradedEquiv_apply_slab, tripleGradedEquiv_symm_of]
    set t := (tripleSlabEquiv (r₀ n) (r₂ n) (r₄ n)).symm v
    have hs10 : HasSpread (d + d) (K.complex.s₁.comp K.complex.s₀) := K.spread_s₁.comp K.spread_s₀
    have hs32 : HasSpread (d + d) (K.complex.s₃.comp K.complex.s₂) := K.spread_s₃.comp K.spread_s₂
    have hnm' : ((d + d : ℕ) : ℤ) < |(m : ℤ) - (n : ℤ)| := by
      have : d + d = 2 * d := by omega
      rwa [this]
    have h2 : K.complex.s₁ (K.complex.s₀ (DirectSum.of _ n t.1)) m = 0 := hs10 n m t.1 hnm'
    have h4 : K.complex.s₃ (K.complex.s₂ (DirectSum.of _ n t.2.1)) m = 0 := hs32 n m t.2.1 hnm'
    change tripleSlabEquiv (r₀ m) (r₂ m) (r₄ m)
      ((0 : GradedFreeZ r₀) m,
       K.complex.s₁ (K.complex.s₀ (DirectSum.of _ n t.1)) m,
       K.complex.s₃ (K.complex.s₂ (DirectSum.of _ n t.2.1)) m) = 0
    rw [DirectSum.zero_apply, h2, h4]
    exact map_zero _
  have hpoly : HasSpread (4 * d) (LinearMap.id - gShift + gShift.comp gShift) := by
    have h1 : HasSpread (4 * d) (LinearMap.id : GradedFreeZ (tripleSumRank r₀ r₂ r₄) →ₗ[ℤ] _) :=
      HasSpread.id (4 * d)
    have h2 : HasSpread (4 * d) gShift := hgShift.mono (by omega)
    have h3 : HasSpread (4 * d) (gShift.comp gShift) := by
      have := hgShift.comp hgShift
      rwa [show 2 * d + 2 * d = 4 * d by omega] at this
    exact (h1.sub h2).add h3
  have hcomp : HasSpread (5 * d) (gDual.comp (LinearMap.id - gShift + gShift.comp gShift)) := by
    have := hgDual.comp hpoly
    rwa [show 4 * d + d = 5 * d by omega] at this
  have heq : K.foldingGradedEquiv.symm.toLinearMap =
      gDual.comp (LinearMap.id - gShift + gShift.comp gShift) := by
    apply LinearMap.ext; intro x
    change tripleGradedEquiv r₁ r₃ r₅ (K.complex.foldDual
      ((tripleGradedEquiv r₀ r₂ r₄).symm x -
       K.complex.shiftEven ((tripleGradedEquiv r₀ r₂ r₄).symm x) +
       K.complex.shiftEven (K.complex.shiftEven ((tripleGradedEquiv r₀ r₂ r₄).symm x)))) =
      tripleGradedEquiv r₁ r₃ r₅ (K.complex.foldDual ((tripleGradedEquiv r₀ r₂ r₄).symm
        (x - gShift x + gShift (gShift x))))
    congr 2
    simp only [map_add, map_sub, gShift, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply]
  rw [heq]
  exact hcomp

end BoundedSpread

/-! ### Part 3: Coarse-Graining (Rebinning) Spread-`D` Isomorphisms into `SpreadOneIso` -/

section Rebinning

/-- Coarse-grained slab rank summing `D` consecutive fine slabs `k·D, k·D + 1, ..., k·D + D - 1`. -/
abbrev rebinRank (D : ℕ) (a : ℕ → ℕ) (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range D, a (k * D + j)

/-- Sum of `Finset.range m` ranks splits as `Fin m → ...` via induction on `m`! -/
def rangeBlockEquiv (f : ℕ → ℕ) :
    ∀ m : ℕ, (∀ j : Fin m, Fin (f j.1) → ℤ) ≃ₗ[ℤ] (Fin (∑ j ∈ Finset.range m, f j) → ℤ)
  | 0 =>
    { toFun := fun _ i => Fin.elim0 i
      invFun := fun _ j => Fin.elim0 j
      left_inv := fun _ => by funext j; exact Fin.elim0 j
      right_inv := fun _ => by funext i; exact Fin.elim0 i
      map_add' := fun _ _ => by funext i; exact Fin.elim0 i
      map_smul' := fun _ _ => by funext i; exact Fin.elim0 i }
  | m + 1 =>
    let split : (∀ j : Fin (m + 1), Fin (f j.1) → ℤ) ≃ₗ[ℤ]
        ((∀ j : Fin m, Fin (f j.1) → ℤ) × (Fin (f m) → ℤ)) :=
      { toFun := fun g => (fun j => g j.castSucc, g (Fin.last m))
        invFun := fun p j => Fin.lastCases p.2 (fun j' => p.1 j') j
        left_inv := fun g => by
          funext j
          refine Fin.lastCases ?_ ?_ j
          · simp
          · intro j'; simp
        right_inv := fun p => by
          ext j i
          · simp
          · simp
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    ((split.trans ((rangeBlockEquiv f m).prodCongr (LinearEquiv.refl ℤ _))).trans
      (prodFinEquiv (∑ j ∈ Finset.range m, f j) (f m))).trans
      (castFun (Finset.sum_range_succ f m).symm)

/-- Single fine-slab inclusion into the coarse block `k`: maps `Fin (a (k*D + r)) → ℤ` into
`Fin (rebinRank D a k) → ℤ` at position `r < D`. -/
def rebinInBlock (D : ℕ) (a : ℕ → ℕ) (k : ℕ) (r : Fin D) :
    (Fin (a (k * D + r.1)) → ℤ) →ₗ[ℤ] (Fin (rebinRank D a k) → ℤ) :=
  (rangeBlockEquiv (fun j => a (k * D + j)) D).toLinearMap.comp
    (LinearMap.single ℤ (fun j : Fin D => Fin (a (k * D + j.1)) → ℤ) r)

/-- Projection from coarse block `k` back to fine sub-slab `r : Fin D`. -/
def rebinOutBlock (D : ℕ) (a : ℕ → ℕ) (k : ℕ) (r : Fin D) :
    (Fin (rebinRank D a k) → ℤ) →ₗ[ℤ] (Fin (a (k * D + r.1)) → ℤ) :=
  (LinearMap.proj (R := ℤ) (φ := fun j : Fin D => Fin (a (k * D + j.1)) → ℤ) r).comp
    (rangeBlockEquiv (fun j => a (k * D + j)) D).symm.toLinearMap

lemma rebinOutBlock_comp_rebinInBlock_eq (D : ℕ) (a : ℕ → ℕ) (k : ℕ) (r : Fin D)
    (v : Fin (a (k * D + r.1)) → ℤ) :
    rebinOutBlock D a k r (rebinInBlock D a k r v) = v := by
  simp only [rebinOutBlock, rebinInBlock, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, LinearMap.proj_apply, LinearMap.single_apply, Pi.single_eq_same]

lemma rebinOutBlock_comp_rebinInBlock_ne (D : ℕ) (a : ℕ → ℕ) (k : ℕ) {r s : Fin D} (hsr : s ≠ r)
    (v : Fin (a (k * D + r.1)) → ℤ) :
    rebinOutBlock D a k s (rebinInBlock D a k r v) = 0 := by
  simp only [rebinOutBlock, rebinInBlock, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, LinearMap.proj_apply, LinearMap.single_apply,
    Pi.single_eq_of_ne hsr]

lemma rebinSum_in_out (D : ℕ) (a : ℕ → ℕ) (k : ℕ) (w : Fin (rebinRank D a k) → ℤ) :
    ∑ r : Fin D, rebinInBlock D a k r (rebinOutBlock D a k r w) = w := by
  set g := (rangeBlockEquiv (fun j => a (k * D + j)) D).symm w
  have hg : ∑ r : Fin D,
      LinearMap.single ℤ (fun j : Fin D => Fin (a (k * D + j.1)) → ℤ) r (g r) = g := by
    funext j
    rw [Finset.sum_apply]
    rw [Finset.sum_eq_single j]
    · simp [LinearMap.single_apply]
    · intro r _ hrj; simp [LinearMap.single_apply, Pi.single_eq_of_ne (Ne.symm hrj)]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  calc ∑ r : Fin D, rebinInBlock D a k r (rebinOutBlock D a k r w)
      = ∑ r : Fin D, (rangeBlockEquiv (fun j => a (k * D + j)) D)
          (LinearMap.single ℤ (fun j : Fin D => Fin (a (k * D + j.1)) → ℤ) r (g r)) := rfl
    _ = rangeBlockEquiv (fun j => a (k * D + j)) D
          (∑ r : Fin D, LinearMap.single ℤ (fun j : Fin D => Fin (a (k * D + j.1)) → ℤ) r (g r)) :=
        (map_sum _ _ _).symm
    _ = rangeBlockEquiv (fun j => a (k * D + j)) D g := by rw [hg]
    _ = w := LinearEquiv.apply_symm_apply _ w

private def rebinToF (D : ℕ) (hD : 0 < D) (a : ℕ → ℕ) :
    GradedFreeZ a →ₗ[ℤ] GradedFreeZ (rebinRank D a) :=
  DirectSum.toModule ℤ ℕ _ fun n =>
    let k := n / D
    let r : Fin D := ⟨n % D, Nat.mod_lt n hD⟩
    have hkr : k * D + r.1 = n := by
      dsimp [k, r]
      have := Nat.div_add_mod n D
      linarith [Nat.mul_comm D (n / D)]
    (DirectSum.lof ℤ ℕ (fun j => Fin (rebinRank D a j) → ℤ) k).comp
      ((rebinInBlock D a k r).comp (castFun (congrArg a hkr.symm)).toLinearMap)

private def rebinInvF (D : ℕ) (a : ℕ → ℕ) :
    GradedFreeZ (rebinRank D a) →ₗ[ℤ] GradedFreeZ a :=
  DirectSum.toModule ℤ ℕ _ fun k =>
    ∑ r : Fin D,
      (DirectSum.lof ℤ ℕ (fun n => Fin (a n) → ℤ) (k * D + r.1)).comp (rebinOutBlock D a k r)

/-- **Global Rebinning Linear Equivalence** (`D ≥ 1`):
`GradedFreeZ a ≃ₗ[ℤ] GradedFreeZ (rebinRank D a)` grouping every `D` consecutive fine slabs
`k*D, ..., k*D + D - 1` into coarse slab `k`! -/
def rebinEquiv (D : ℕ) (hD : 0 < D) (a : ℕ → ℕ) :
    GradedFreeZ a ≃ₗ[ℤ] GradedFreeZ (rebinRank D a) := by
  refine LinearEquiv.ofLinearMap (rebinToF D hD a) (rebinInvF D a) ?_ ?_
  · apply DirectSum.linearMap_ext; intro k; apply LinearMap.ext; intro w
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    have hinv_k : rebinInvF D a (DirectSum.lof ℤ ℕ (fun j => Fin (rebinRank D a j) → ℤ) k w) =
        ∑ r : Fin D, DirectSum.lof ℤ ℕ (fun n => Fin (a n) → ℤ) (k * D + r.1) (rebinOutBlock D a k r w) := by
      dsimp only [rebinInvF]
      rw [DirectSum.toModule_lof]
      simp only [LinearMap.sum_apply, LinearMap.comp_apply]
    rw [hinv_k, map_sum]
    have hterm : ∀ r : Fin D,
        rebinToF D hD a (DirectSum.lof ℤ ℕ (fun n => Fin (a n) → ℤ) (k * D + r.1) (rebinOutBlock D a k r w)) =
        DirectSum.lof ℤ ℕ (fun j => Fin (rebinRank D a j) → ℤ) k
          (rebinInBlock D a k r (rebinOutBlock D a k r w)) := by
      intro r
      dsimp only [rebinToF]
      rw [DirectSum.toModule_lof]
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      have hdiv : (k * D + r.1) / D = k := by
        rw [Nat.mul_comm, Nat.mul_add_div hD, Nat.div_eq_of_lt r.2, add_zero]
      have hmod : (k * D + r.1) % D = r.1 := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.2]
      have hcast : ∀ (k' : ℕ) (r' : Fin D) (hk' : k' = k) (hr' : r'.1 = r.1)
          (hkr' : k' * D + r'.1 = k * D + r.1),
          DirectSum.lof ℤ ℕ (fun j => Fin (rebinRank D a j) → ℤ) k'
            (rebinInBlock D a k' r' (castFun (congrArg a hkr'.symm) (rebinOutBlock D a k r w))) =
          DirectSum.lof ℤ ℕ (fun j => Fin (rebinRank D a j) → ℤ) k
            (rebinInBlock D a k r (rebinOutBlock D a k r w)) := by
        intro k' r' hk' hr' hkr'
        subst hk'
        have hr_eq : r' = r := Fin.ext hr'
        subst hr_eq
        congr 1
      exact hcast ((k * D + r.1) / D) ⟨(k * D + r.1) % D, Nat.mod_lt _ hD⟩ hdiv hmod
        (by dsimp only; rw [hdiv, hmod])
    calc ∑ r : Fin D, rebinToF D hD a (DirectSum.lof ℤ ℕ (fun n => Fin (a n) → ℤ) (k * D + r.1) (rebinOutBlock D a k r w))
        = ∑ r : Fin D, DirectSum.lof ℤ ℕ (fun j => Fin (rebinRank D a j) → ℤ) k
            (rebinInBlock D a k r (rebinOutBlock D a k r w)) :=
          Finset.sum_congr rfl fun r _ => hterm r
      _ = DirectSum.lof ℤ ℕ (fun j => Fin (rebinRank D a j) → ℤ) k
            (∑ r : Fin D, rebinInBlock D a k r (rebinOutBlock D a k r w)) := by
          rw [← map_sum]
      _ = DirectSum.lof ℤ ℕ (fun j => Fin (rebinRank D a j) → ℤ) k w := by
          rw [rebinSum_in_out]
  · apply DirectSum.linearMap_ext; intro n; apply LinearMap.ext; intro v
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    set k := n / D
    set r : Fin D := ⟨n % D, Nat.mod_lt n hD⟩
    have hkr : k * D + r.1 = n := by
      change (n / D) * D + n % D = n
      have := Nat.div_add_mod n D
      linarith [Nat.mul_comm D (n / D)]
    have hto : rebinToF D hD a (DirectSum.lof ℤ ℕ (fun j => Fin (a j) → ℤ) n v) =
        DirectSum.lof ℤ ℕ (fun j => Fin (rebinRank D a j) → ℤ) k
          (rebinInBlock D a k r (castFun (congrArg a hkr.symm) v)) := by
      dsimp only [rebinToF]
      rw [DirectSum.toModule_lof]
      rfl
    rw [hto]
    dsimp only [rebinInvF]
    rw [DirectSum.toModule_lof]
    simp only [LinearMap.sum_apply, LinearMap.comp_apply]
    rw [Finset.sum_eq_single r]
    · rw [rebinOutBlock_comp_rebinInBlock_eq]
      clear hto
      revert hkr
      generalize k * D + r.1 = n'
      rintro rfl
      congr 1
    · intro s _ hsr
      rw [rebinOutBlock_comp_rebinInBlock_ne D a k hsr, map_zero]
    · intro hr; exact False.elim (hr (Finset.mem_univ r))

lemma rebinEquiv_of_eq_zero {D : ℕ} (hD : 0 < D) (a : ℕ → ℕ) (n : ℕ) (v : Fin (a n) → ℤ) (k : ℕ)
    (hk : k ≠ n / D) :
    rebinEquiv D hD a (DirectSum.of (fun j => Fin (a j) → ℤ) n v) k = 0 := by
  have h1 : rebinEquiv D hD a (DirectSum.of (fun j => Fin (a j) → ℤ) n v) =
      DirectSum.of (fun j => Fin (rebinRank D a j) → ℤ) (n / D)
        (rebinInBlock D a (n / D) ⟨n % D, Nat.mod_lt n hD⟩
          (castFun (congrArg a (by
            have := Nat.div_add_mod n D
            linarith [Nat.mul_comm D (n / D)] : (n / D) * D + n % D = n).symm) v)) := by
    rw [← DirectSum.lof_eq_of ℤ]
    change rebinToF D hD a (DirectSum.lof ℤ ℕ (fun j => Fin (a j) → ℤ) n v) = _
    dsimp only [rebinToF]
    rw [DirectSum.toModule_lof]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, DirectSum.lof_eq_of]
  rw [h1]
  exact DirectSum.of_eq_of_ne (β := fun j => Fin (rebinRank D a j) → ℤ) (n / D) k _ hk

lemma rebinEquiv_symm_of {D : ℕ} (hD : 0 < D) (a : ℕ → ℕ) (k : ℕ) (w : Fin (rebinRank D a k) → ℤ) :
    (rebinEquiv D hD a).symm (DirectSum.of (fun j => Fin (rebinRank D a j) → ℤ) k w) =
      ∑ r : Fin D, DirectSum.of (fun n => Fin (a n) → ℤ) (k * D + r.1) (rebinOutBlock D a k r w) := by
  rw [← DirectSum.lof_eq_of ℤ]
  change rebinInvF D a (DirectSum.lof ℤ ℕ (fun j => Fin (rebinRank D a j) → ℤ) k w) = _
  dsimp only [rebinInvF]
  rw [DirectSum.toModule_lof]
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, DirectSum.lof_eq_of]

/-- **Coarse-Graining Theorem (`rebin_to_spreadOneIso`)**:
Given ANY linear equivalence `E : GradedFreeZ a ≃ₗ[ℤ] GradedFreeZ b` whose forward and inverse
maps have spread `≤ D` (with `D ≥ 1`), rebinning slabs into width `D` produces an EXACT
`SpreadOneIso (rebinRank D a) (rebinRank D b)`! -/
def rebin_to_spreadOneIso {a b : ℕ → ℕ} {D : ℕ} (hD : 0 < D)
    (E : GradedFreeZ a ≃ₗ[ℤ] GradedFreeZ b)
    (hfwd : HasSpread D E.toLinearMap)
    (hinv : HasSpread D E.symm.toLinearMap) :
    SpreadOneIso (rebinRank D a) (rebinRank D b) := by
  let E' : GradedFreeZ (rebinRank D a) ≃ₗ[ℤ] GradedFreeZ (rebinRank D b) :=
    ((rebinEquiv D hD a).symm.trans E).trans (rebinEquiv D hD b)
  have hslab : ∀ {a₁ b₁ : ℕ → ℕ} (L : GradedFreeZ a₁ →ₗ[ℤ] GradedFreeZ b₁)
      (hL : HasSpread D L) (k m : ℕ) (w : Fin (rebinRank D a₁ k) → ℤ),
      (m + 1 < k ∨ k + 1 < m) →
      rebinEquiv D hD b₁ (L ((rebinEquiv D hD a₁).symm (DirectSum.of _ k w))) m = 0 := by
    intro a₁ b₁ L hL k m w hkm
    rw [rebinEquiv_symm_of, map_sum, map_sum, DFinsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun r _ => ?_
    set y : GradedFreeZ b₁ := L (DirectSum.of (fun n => Fin (a₁ n) → ℤ) (k * D + r.1)
      (rebinOutBlock D a₁ k r w))
    have hy : y = ∑ q ∈ y.support, DirectSum.of (fun j => Fin (b₁ j) → ℤ) q (y q) :=
      (DFinsupp.sum_single (f := y)).symm
    rw [hy, map_sum, DFinsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun q _ => ?_
    by_cases hqm : m = q / D
    · have hfar : (D : ℤ) < |(q : ℤ) - ((k * D + r.1 : ℕ) : ℤ)| := by
        have hq_lo : m * D ≤ q := by
          rw [hqm, Nat.mul_comm]; exact Nat.mul_div_le q D
        have hq_hi : q < (m + 1) * D := by
          have := Nat.div_add_mod q D
          have hmod := Nat.mod_lt q hD
          rw [← hqm] at this
          nlinarith [Nat.mul_comm D m]
        have hr_lt : r.1 < D := r.2
        rcases hkm with hlt | hgt
        · have hpos : (D : ℤ) < ((k * D + r.1 : ℕ) : ℤ) - (q : ℤ) := by
            push_cast
            have hkge : (m : ℤ) + 2 ≤ (k : ℤ) := by omega
            nlinarith
          have : |(q : ℤ) - ((k * D + r.1 : ℕ) : ℤ)| = ((k * D + r.1 : ℕ) : ℤ) - (q : ℤ) := by
            rw [abs_of_neg (by linarith)]; ring
          linarith
        · have hpos : (D : ℤ) < (q : ℤ) - ((k * D + r.1 : ℕ) : ℤ) := by
            push_cast
            have hmge : (k : ℤ) + 2 ≤ (m : ℤ) := by omega
            nlinarith
          exact lt_of_lt_of_le hpos (le_abs_self _)
      have hyq : y q = 0 := hL (k * D + r.1) q (rebinOutBlock D a₁ k r w) hfar
      rw [hyq, map_zero, map_zero]
      exact DirectSum.zero_apply m
    · exact rebinEquiv_of_eq_zero hD b₁ q (y q) m hqm
  refine
    { equiv := E'
      fwd_spread := fun k w m hkm => hslab E.toLinearMap hfwd k m w hkm
      bwd_spread := fun m w k hkm => hslab E.symm.toLinearMap hinv m k w hkm }

/-! ### Part 4: Master Controlled 5D Algebraic Diagonalization -/

/-- **Master Controlled 5D Algebraic h-Cobordism Diagonalization Theorem**:
Every bounded-spread (`≤ d`) contractible 6-term graded free `ℤ`-chain complex over `[0, ∞)`
(representing the 0/1/2/3/4/5-handles of a controlled 5D proper h-cobordism) folds via
Whitehead–Milnor–Ranicki (`C₁⊕C₃⊕C₅ ≃ C₀⊕C₂⊕C₄`), rebins into coarse slabs of width
`D = max 1 (5 * d)`, and diagonalizes via TWO parallel disjoint rounds of elementary/sign
handle slides `(U, V)` to a coarse spread-`≤ 2` bijection `perm` with exact Kronecker delta
pairing! -/
theorem controlled_5d_chain_diagonalization
    {r₀ r₁ r₂ r₃ r₄ r₅ : ℕ → ℕ} {d : ℕ}
    (K : ControlledComplex6 r₀ r₁ r₂ r₃ r₄ r₅ d) :
    let D := max 1 (5 * d)
    let a' := rebinRank D (tripleSumRank r₁ r₃ r₅)
    let b' := rebinRank D (tripleSumRank r₀ r₂ r₄)
    let S : SpreadOneIso a' b' :=
      rebin_to_spreadOneIso (lt_of_lt_of_le zero_lt_one (le_max_left 1 (5 * d)))
        K.foldingGradedEquiv
        (K.foldingGradedEquiv_fwd_spread.mono (le_trans (by omega : d ≤ 5 * d) (le_max_right 1 (5 * d))))
        (K.foldingGradedEquiv_inv_spread.mono (le_max_right 1 (5 * d)))
    ∃ (U : BlockElementaryG b') (V : BlockElementaryF a')
      (perm : (Σ k : ℕ, Fin (a' k)) ≃ (Σ m : ℕ, Fin (b' m))),
      (∀ (k : ℕ) (i : Fin (a' k)), |((perm ⟨k, i⟩).1 : ℤ) - (k : ℤ)| ≤ 2) ∧
      (∀ (k : ℕ) (i : Fin (a' k)),
        U.toLinearEquiv (S.equiv (V.toLinearEquiv (DirectSum.of _ k (Pi.single i 1)))) =
          DirectSum.of _ (perm ⟨k, i⟩).1 (Pi.single (perm ⟨k, i⟩).2 1)) := by
  intro D a' b' S
  exact controlled_unimodular_reduction S

end Rebinning

end Poincare4DModern.Algebra
