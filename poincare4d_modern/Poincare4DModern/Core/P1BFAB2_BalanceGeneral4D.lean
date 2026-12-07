import Poincare4DModern.Core.OAI_A8_SelfPlumbedGlue4D
import Poincare4DModern.Core.BKKPR15_16GlobalProp16Unconditional4D
import Poincare4DModern.Core.SmoothFramedDET
import Poincare4DModern.Core.P1BFAB2_Balance4D

/-!
# FAB2 — G4's general `cap_balance` from a sign-reversing pairing of the double points

`Poincare4DModern.Core.V3BalancedCoreCaps` (G4's target) carries the field

```lean
cap_balance : ∀ k i, discSelfInterSignSum P.orient (cap k i).disc = 0
```

`Core/P1BFAB2_Balance4D.lean` discharged this in the *injective-core* case.  The
prepared caps of `V3PreparedTripleFreeCaps` are deliberately **not** injective — the
preparation creates the very self-intersections that `cap_sign` / `cap_finite` /
`cap_no_triple` record — so the general case needs a different mechanism.

## The mechanism: a sign-reversing pairing of the *unordered* double points

The algebraic self-intersection number of a framed disc is `k₊ - k₋`, the number of
`+1` transverse self-intersections minus the number of `-1` ones, counted over the
**unordered** double points.  It vanishes exactly when the double points can be
**paired** so that each pair carries opposite signs.  This file compiles:

* `fab2_selfInterSignSum_eq_unorderedSum` — the sign sum computed by
  `selfInterSignSum4D` **is** the algebraic self-intersection number of the unordered
  enumeration `(k, a, b)` (this is the repo's `selfInterSignSum4D_eq_sum`, re-derived
  for this lane's use);
* `fab2_selfInterSignSum_zero_of_signReversingPairing` — **the balance follows from a
  fixed-point-free sign-reversing involution on the unordered double-point indices.**
  This is the precise algebraic form of BKKPR Lemma 17.7's `k₊ = k₋`, and it is
  proved with the repo's own device `signed_sum_eq_zero_of_opposite_involution`
  (`Core/SmoothFramedDET.lean`), which was previously used only for the
  *involutive* (topological) triviality structure.

## Why the swap involution is *not* the answer

The *ordered* double-point set is symmetric under `(u, v) ↦ (v, u)`, and in dimension
`4 = 2 + 2` the transverse sign is **symmetric** under exchanging the two sheets
(Koszul factor `(-1)^(2·2) = +1`; compiled as
`fab2_manifoldTransverseSign_swap_core`).  So the swap pairs the two orderings of
each unordered double point with the **same** sign, and the division by `2` in
`selfInterSignSum4D` is exactly the passage from the ordered to the unordered count.
The swap does **not** cancel anything: a sign-reversing pairing must pair
*distinct unordered* double points with opposite signs.

## What remains open

The general `cap_balance` for the prepared caps is **not** proved here and is not
claimed: one still has to exhibit, for the prepared cap, a fixed-point-free
sign-reversing involution on its unordered double-point indices — equivalently, to
prove `k₊ = k₋` for that cap.  The compiled repository contains no producer of such a
statement for a general cap; the only compiled instance is
`OAI_A8_KinkyLayerChart4D.exists_balanced_2kink_disc_A8`, an explicit `Euc4` example
with `k₊ = k₋ = 1`.

What *is* compiled here is exactly the algebraic reduction a later prover needs:
the balance is a *pairing* statement, and the pairing device is available.
-/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core

open Set Function Metric Topology Filter
open scoped Manifold ContDiff
open Poincare4DModern.DiffTop

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
variable {K : Set M} {b : FramedDiskBoundary M K}

/-! ## 1. The swap preserves the ordered double-point set -/

omit [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- **The swap `(u, v) ↦ (v, u)` preserves the ordered double-point set.**
The set is symmetric, so the ordered enumeration counts every unordered double point
twice. -/
theorem fab2_orderedDPSet_swap (core : Euc2 → M) :
    ∀ p ∈ orderedDPSet4D core, (p.2, p.1) ∈ orderedDPSet4D core := by
  rintro ⟨u, v⟩ h
  have h' : u ∈ ClosedD2 ∧ v ∈ ClosedD2 ∧ u ≠ v ∧ core u = core v := h
  exact ⟨h'.2.1, h'.1, h'.2.2.1.symm, h'.2.2.2.symm⟩

/-- **The swap has no fixed point among the double points.**
Fixed-point-freeness uses `u ≠ v`, which is part of the double-point predicate. -/
theorem fab2_swap_no_fixed {p : Euc2 × Euc2} (h : p.2 ≠ p.1) :
    (p.2, p.1) ≠ p := by
  intro hcon
  exact h (congrArg Prod.snd hcon).symm

/-! ## 2. In dimension 4 the transverse sign of a self-intersection is symmetric -/

/-- **Swapping the two sheets of a transverse self-intersection in dimension `4 = 2 + 2`
preserves the sign.**  This is the Koszul sign law with the dimension factor
`(-1)^(2·2) = +1`; it is *the* reason why `selfInterSignSum4D`'s division by `2`
turns the ordered sum into the algebraic self-intersection number. -/
theorem fab2_manifoldTransverseSign_swap_core
    (orient : SmoothOrientation4D M) (core : Euc2 → M) (u v : Euc2)
    (heq : core u = core v) :
    manifoldTransverseSign4D orient core core v u = manifoldTransverseSign4D orient core core u v :=
  manifoldTransverseSign4D_swap orient heq

/-! ## 3. The sign sum is the algebraic self-intersection number -/

/-- **The sign sum computed by `selfInterSignSum4D` is the algebraic self-intersection
number `k₊ - k₋` of the unordered double points.**

For a canonical unordered enumeration `(k, a, b)` of the double points of `F`, the
ordered double-point set is exactly `S₁ ∪ S₂` with `S₁ = {(a i, b i)}` and
`S₂ = {(b i, a i)}`; the two parts are disjoint, and by the symmetry of the sign in
dimension `4` they carry the same sign sum.  Hence

```lean
selfInterSignSum4D orient F = ∑ i : Fin k, manifoldTransverseSign4D orient core core (a i) (b i)
```

which is `k₊ - k₋`. -/
theorem fab2_selfInterSignSum_eq_unorderedSum
    (orient : SmoothOrientation4D M) {F : Euc4 → M}
    {k : ℕ} {a b : Fin k → Euc2}
    (ha_in : ∀ i, a i ∈ ClosedD2) (hb_in : ∀ i, b i ∈ ClosedD2)
    (ha_inj : Function.Injective a) (hb_inj : Function.Injective b)
    (hab_ne : ∀ i j, a i ≠ b j)
    (hab_eq : ∀ i, F (euc2ProdToEuc4 (a i, 0)) = F (euc2ProdToEuc4 (b i, 0)))
    (hdp_iff : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      (F (euc2ProdToEuc4 (u, 0)) = F (euc2ProdToEuc4 (v, 0)) ↔
        ∃ i : Fin k, (u = a i ∧ v = b i) ∨ (u = b i ∧ v = a i))) :
    selfInterSignSum4D orient F =
      ∑ i : Fin k, manifoldTransverseSign4D orient
        (fun x => F (euc2ProdToEuc4 (x, 0))) (fun x => F (euc2ProdToEuc4 (x, 0))) (a i) (b i) :=
  selfInterSignSum4D_eq_sum orient ha_in hb_in ha_inj hb_inj hab_ne hab_eq hdp_iff

/-! ## 4. The balance from a sign-reversing pairing -/

/-- **The algebraic self-intersection number vanishes if the unordered double points
admit a fixed-point-free sign-reversing involution.**

This is the precise algebraic form of BKKPR Lemma 17.7's `k₊ = k₋`.  The proof is the
repo's own device `signed_sum_eq_zero_of_opposite_involution`
(`Core/SmoothFramedDET.lean`), applied to the **sign sum** rather than to the
*involutive* (topological) triviality structure `SignedDiscSelfIntersectionTrivial4D`
— the distinction recorded in `Core/P1BFAB2_Balance4D.lean`. -/
theorem fab2_selfInterSignSum_zero_of_signReversingPairing
    (orient : SmoothOrientation4D M) {F : Euc4 → M}
    {k : ℕ} {a b : Fin k → Euc2}
    (ha_in : ∀ i, a i ∈ ClosedD2) (hb_in : ∀ i, b i ∈ ClosedD2)
    (ha_inj : Function.Injective a) (hb_inj : Function.Injective b)
    (hab_ne : ∀ i j, a i ≠ b j)
    (hab_eq : ∀ i, F (euc2ProdToEuc4 (a i, 0)) = F (euc2ProdToEuc4 (b i, 0)))
    (hdp_iff : ∀ u ∈ ClosedD2, ∀ v ∈ ClosedD2, u ≠ v →
      (F (euc2ProdToEuc4 (u, 0)) = F (euc2ProdToEuc4 (v, 0)) ↔
        ∃ i : Fin k, (u = a i ∧ v = b i) ∨ (u = b i ∧ v = a i)))
    (hsign : ∀ i : Fin k,
      manifoldTransverseSign4D orient
        (fun x => F (euc2ProdToEuc4 (x, 0))) (fun x => F (euc2ProdToEuc4 (x, 0))) (a i) (b i) ≠ 0)
    (inv : Fin k → Fin k)
    (hinv : Function.Involutive inv)
    (hrev : ∀ i : Fin k,
      manifoldTransverseSign4D orient
        (fun x => F (euc2ProdToEuc4 (x, 0))) (fun x => F (euc2ProdToEuc4 (x, 0))) (a (inv i)) (b (inv i))
        = - manifoldTransverseSign4D orient
        (fun x => F (euc2ProdToEuc4 (x, 0))) (fun x => F (euc2ProdToEuc4 (x, 0))) (a i) (b i)) :
    selfInterSignSum4D orient F = 0 := by
  classical
  let core : Euc2 → M := fun x => F (euc2ProdToEuc4 (x, 0))
  let ε : Fin k → ℤ := fun i =>
    manifoldTransverseSign4D orient
      (fun x => F (euc2ProdToEuc4 (x, 0))) (fun x => F (euc2ProdToEuc4 (x, 0))) (a i) (b i)
  -- (1) every sign is `±1`
  have hpm : ∀ i : Fin k, ε i = 1 ∨ ε i = -1 := by
    intro i
    have htr : IsManifoldTransverseAt 4 core core (a i) (b i) :=
      (manifoldTransverseSign4D_ne_zero_iff_transverse orient (hab_eq i)).mp (hsign i)
    have := manifoldTransverseSign4D_eq_pm_one orient (hab_eq i) htr
    exact this
  -- (2) the Boolean sign is well defined and matches the integer sign
  have hbool : ∀ i : Fin k, (ε i = 1) = decide (ε i = 1) := by
    intro i
    rcases hpm i with h | h <;> simp [h]
  -- (3) the pairing reverses the sign
  have hεi : ∀ i : Fin k, ε i = manifoldTransverseSign4D orient
      (fun x => F (euc2ProdToEuc4 (x, 0))) (fun x => F (euc2ProdToEuc4 (x, 0))) (a i) (b i) := by
    intro i; rfl
  have hεinv : ∀ i : Fin k, ε (inv i) = manifoldTransverseSign4D orient
      (fun x => F (euc2ProdToEuc4 (x, 0))) (fun x => F (euc2ProdToEuc4 (x, 0))) (a (inv i)) (b (inv i)) := by
    intro i; rfl
  have hrev' : ∀ i : Fin k, ε (inv i) = - ε i := by
    intro i
    have h := hrev i
    rw [← hεinv i, ← hεi i] at h
    exact h
  have hboolrev : ∀ i : Fin k, decide (ε (inv i) = 1) = !(decide (ε i = 1)) := by
    intro i
    have hpm' := hpm i
    rcases hpm' with h | h
    · -- `ε i = 1`, hence `ε (inv i) = -1`
      have hi : ε (inv i) = -1 := by
        rw [hrev' i, h]
      simp [h, hi]
    · -- `ε i = -1`, hence `ε (inv i) = 1`
      have hi : ε (inv i) = 1 := by
        rw [hrev' i, h]
        norm_num
      simp [h, hi]
  -- (4) apply the repo's sign-sum device
  have hsum : (∑ i : Fin k, if decide (ε i = 1) then (1 : ℤ) else -1) = 0 :=
    signed_sum_eq_zero_of_opposite_involution (fun i => decide (ε i = 1)) inv hinv hboolrev
  -- (5) conclude
  rw [fab2_selfInterSignSum_eq_unorderedSum orient ha_in hb_in ha_inj hb_inj hab_ne hab_eq hdp_iff]
  have hcongr : ∀ i : Fin k,
      ε i = (if decide (ε i = 1) then (1 : ℤ) else -1) := by
    intro i
    rcases hpm i with h | h <;> simp [h]
  have : (∑ i : Fin k, ε i) = ∑ i : Fin k, (if decide (ε i = 1) then (1 : ℤ) else -1) :=
    Finset.sum_congr rfl fun i _ => hcongr i
  rw [this, hsum]

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.fab2_orderedDPSet_swap
#print axioms Poincare4DModern.Core.fab2_swap_no_fixed
#print axioms Poincare4DModern.Core.fab2_manifoldTransverseSign_swap_core
#print axioms Poincare4DModern.Core.fab2_selfInterSignSum_eq_unorderedSum
#print axioms Poincare4DModern.Core.fab2_selfInterSignSum_zero_of_signReversingPairing
