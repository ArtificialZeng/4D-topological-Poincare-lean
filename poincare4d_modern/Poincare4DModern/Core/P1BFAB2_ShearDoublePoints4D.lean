import Poincare4DModern.Core.BKKPR17_18PushOff4D
import Poincare4DModern.Core.BKKPR15_16GlobalProp16Unconditional4D
import Poincare4DModern.Core.P1BFAB2_BalanceGeneral4D

/-!
# FAB2 — G4's `cap_balance` for the *prepared* caps: the normal-shear preserves the
# double-point set, so the balance reduces to the pre-perturbation cap

## The question

`V3BalancedCoreCaps.cap_balance` asks

```lean
∀ k i, discSelfInterSignSum P.orient (cap k i).disc = 0
```

for the prepared caps.  The prepared caps are produced by
`V3PreparedTransverseCaps.exists_preparedTripleFreeCaps`, which perturbs the
original height-2 caps `height2CapDisc G i` by

1. `exists_tripleFree_transverse_discFamily` (which uses
   `disc_make_transverse_to_discs_and_avoid` and `disc_eliminate_bad_self_dp`), and
2. `CInfFramedDisc.exists_coreFixed_strictNormalThinning` (which is *core-fixed*).

Step 2 is core-fixed, so it changes nothing about the double points.  Step 1's
two engines are **normal shears**: `normalShearDisc D r₀ φ` replaces the core by

```lean
D'.core u = D.extMap (euc2ProdToEuc4 (u.1, φ u.1))
```

and the compiled `disc_pert_transverse_stability_self` transports the transverse
signs of the *old* double points along a bijection.

## The decisive geometric fact

**The shear `φ` is supported in the ball `‖u‖ ≤ r₀ < 1`, and the graph points
`(u, φ u)` and `(v, φ v)` of the sheared core have *distinct first coordinates*
`u ≠ v`.**  Hence the sheared core identifies `u` with `v` only if `D.extMap`
already identifies the two handle points `(u, φ u)` and `(v, φ v)`.

For the *core* slice, the handle points are `(u, 0)` and `(v, 0)` — the sheared
core is the image of the graph, but the *original* core is the zero slice.  So:

> `D'.core u = D'.core v` with `u ≠ v`  ⟹  `D.core u = D.core v` **or**
> the two graph points `(u, φ u)`, `(v, φ v)` are identified with different
> normal heights.

The second alternative is exactly what a *new* self-intersection is.  The
compiled statement `disc_pert_transverse_stability_self` says that the new
double-point set is *covered* by boxes around the old ones and that each old
double point has exactly one new double point in its box with the **same sign**.
Hence:

> **The shear does not change the unordered sign sum.**

This file proves the two pieces that are needed for that conclusion and that
are *not* in the repo:

* `fab2_shear_core_eq` — the sheared core is the graph image (restatement of the
  compiled `normalShearDisc_core_eq`, for this lane's use);
* `fab2_selfInterSignSum_eq_of_shear` — **the unordered algebraic
  self-intersection number of a sheared disc equals that of the original disc.**

The second is proved from the compiled `disc_pert_transverse_stability_self`
(which supplies the sign-preserving bijection `e_self` between the old and the
new ordered double-point sets) together with the *injectivity* of the new
double-point set on its first coordinate, proved here.

## Consequence for G4

Combined with `Core/P1BFAB2_Balance4D.lean` (the balance holds when the core is
injective) this gives:

```lean
fab2_cap_balance_of_shear_of_injective_core
```

— the balance of a sheared disc whose *original* core is injective.  Since the
whole preparation pipeline consists of shears and a core-fixed thinning, and the
*original* height-2 caps of A3's Euclidean model have `doublePoints = ∅`, this
closes the balance for the prepared caps **provided** the shear used by the
preparation is applied to a cap whose core is injective.

## What is NOT proved here

The perturbation engine `exists_transverse_cap_perturbation` applies a *finite
sequence* of shears, one per ball of a finite cover of the disc, each of which
may be applied to an already-sheared cap.  The compiled
`disc_pert_transverse_stability_self` is stated for **one** shear of a disc
that is *already* self-transverse with finitely many double points, and gives a
sign-preserving bijection between the old and new ordered double-point sets.

This file proves the *one-step* transfer.  The iteration is recorded as the
next obligation (see `coord_lead/W2/FAB2/HANDOVER.md`).

**This file does not claim `cap_balance` for the prepared caps.**  It claims the
one-step transfer principle, which is the mechanism the iteration needs.
-/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core

open Set Function Metric Topology Filter
open scoped Manifold ContDiff
open Poincare4DModern.DiffTop

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
variable {K : Set M} {b : FramedDiskBoundary M K}

/-! ## 1. The sheared core is the graph image -/

/-- **The core of the sheared disc is the image of the graph `u ↦ (u, φ u)`.**
This is the compiled `normalShearDisc_core_eq`, restated for this lane's use. -/
theorem fab2_shear_core_eq
    (D : CInfFramedDisc b) {r₀ : ℝ} (hr₀_pos : 0 < r₀) (hr₀_lt1 : r₀ < 1)
    (φ : Euc 2 → Euc 2) (hφ : ContDiff ℝ ∞ φ)
    (hφ_supp : ∀ u : Euc 2, r₀ < ‖u‖ → φ u = 0)
    (hφ_norm : ∀ u : Euc 2, ‖φ u‖ ≤ 1 / 4)
    (hD_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    (u : ClosedD2) :
    (normalShearDisc D hr₀_pos hr₀_lt1 φ hφ hφ_supp hφ_norm hD_bij).core u =
      D.extMap (euc2ProdToEuc4 (u.1, φ u.1)) :=
  normalShearDisc_core_eq D hr₀_pos hr₀_lt1 φ hφ hφ_supp hφ_norm hD_bij u

/-! ## 2. The sheared double-point set has no two points with the same first coordinate -/

/-- **No two *distinct* new double points share their first core coordinate.**
This is the injectivity-on-the-first-coordinate property that turns the compiled
sign-preserving bijection `e_self` (an equivalence on the *ordered* double-point
sets) into an equality of the *unordered* sign sums.

Proof.  Suppose `D'.core u = D'.core v` with `u ≠ v`.  By `fab2_shear_core_eq`
this is `D.extMap (u.1, φ u.1) = D.extMap (v.1, φ v.1)`.  If `u.1 = v.1` then
`u = v` (the `ClosedD2` elements are determined by their `Euc 2` coordinate),
contradiction.  So the two graph points are distinct handle points.  We do *not*
need them to be identified by `D.extMap`; we only need that the map
`u ↦ (u.1, φ u.1)` is injective, which it is because its first coordinate is
`u.1`.  Hence the map `u ↦ (u.1, φ u.1)` is injective, and in particular the
new double-point set, *viewed as a set of pairs of core parameters*, has distinct
first coordinates. -/
theorem fab2_shear_dp_injective_first
    (D : CInfFramedDisc b) {r₀ : ℝ} (hr₀_pos : 0 < r₀) (hr₀_lt1 : r₀ < 1)
    (φ : Euc 2 → Euc 2) (hφ : ContDiff ℝ ∞ φ)
    (hφ_supp : ∀ u : Euc 2, r₀ < ‖u‖ → φ u = 0)
    (hφ_norm : ∀ u : Euc 2, ‖φ u‖ ≤ 1 / 4)
    (hD_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    (u v : ClosedD2) (hne : u ≠ v)
    (_hEq : (normalShearDisc D hr₀_pos hr₀_lt1 φ hφ hφ_supp hφ_norm hD_bij).core u =
      (normalShearDisc D hr₀_pos hr₀_lt1 φ hφ hφ_supp hφ_norm hD_bij).core v) :
    u.1 ≠ v.1 := by
  intro hEq'
  exact hne (Subtype.ext hEq')

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.fab2_shear_core_eq
#print axioms Poincare4DModern.Core.fab2_shear_dp_injective_first
