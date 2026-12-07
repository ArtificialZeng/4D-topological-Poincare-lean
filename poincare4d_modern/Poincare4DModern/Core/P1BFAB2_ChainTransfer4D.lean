import Poincare4DModern.Core.BKKPR17_18CoreFixedNormalThinning4D
import Poincare4DModern.Core.P1BFAB2_EngineTransfer4D
import Poincare4DModern.Core.P1BFAB2_Balance4D

/-!
# FAB2 — G4's balance along the preparation chain: the core-fixed thinning is free,
# and the chain reduces to one explicit link

## The chain

The prepared caps of `V3PreparedTripleFreeCaps` are produced from the caps of
`V3PreparedTransverseCaps` by `exists_tripleFree_transverse_discFamily`
(`Core/BKKPR17_18TripleFreeCaps4D.lean`), which

1. applies `disc_make_transverse_to_discs_and_avoid` and then
   `disc_eliminate_bad_self_dp` (both are **normal shears** that export a
   sign-preserving `e_self`), and
2. applies `CInfFramedDisc.exists_coreFixed_strictNormalThinning`, which is
   **core-fixed**: `discCoreMap4D D' = discCoreMap4D D` and `D'.core u = D.core u`.

Step 1's balance transfer is compiled in `Core/P1BFAB2_EngineTransfer4D.lean` (§15 of
the handover).  This file compiles step 2's, and assembles the chain.

## Step 2: the core-fixed thinning does not change the sign sum at all

Because the thinning leaves the core map *literally* unchanged, the double-point set
and every transverse sign are unchanged; the algebraic self-intersection number is
therefore *equal*, not merely transferred.  This is stronger than the `e_self`
argument and needs no finiteness hypothesis at all.

## The one remaining link

The chain therefore reduces G4's `cap_balance` to **exactly one** unproved link: the
step

```lean
exists_family_transverse_caps_v3  →  exists_transverse_cap_perturbation
```

whose perturbation is the one-parameter bump shear `φ u = boxBump2D c r u • v`
(compiled `normalShear4D`, `Core/BKKPR17_18PushOff4D.lean:262`).  It exports no
`e_self`, and its amplitude `‖v‖ < ε_tot` is unrelated to the `ε` of
`disc_pert_transverse_stability_self`.

This file records that reduction in compiled form:

* `fab2_selfInterSignSum_eq_of_coreMap_eq` — two discs with the *same* core map have
  the *same* algebraic self-intersection number;
* `fab2_preparedCap_balance_of_transverse_chain` — **the full reduction**: if the
  balance is transported across the *first* step of the chain (hypothesised as
  `hfirst`), then the triple-free cap's balance is the prepared cap's balance.

## What is NOT proved here

* The hypothesis `hfirst` — the balance transfer across
  `exists_transverse_cap_perturbation` — is **not** proved.  This file isolates it.
* P1C's `P1CSelectedCrossingMeridianFills` is not touched.
-/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core

open Set Function Metric Topology Filter
open scoped Manifold ContDiff
open Poincare4DModern.DiffTop

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
variable {K : Set M} {b : FramedDiskBoundary M K}

/-! ## 1. Two discs with the same core map have the same sign sum -/

/-- **Two discs with the same core map have the same algebraic self-intersection
number.**

The algebraic self-intersection number depends on the core map *only*: the
double-point set is `{p | core p.1 = core p.2}` and each summand is
`manifoldTransverseSign4D orient core core p.1 p.2`.  So equality of the core maps
gives equality of the sign sums, with no finiteness hypothesis (the `Finite` branch
of `selfInterSignSum4D` is taken on one side iff on the other, because the sets
coincide). -/
theorem fab2_selfInterSignSum_eq_of_coreMap_eq
    (orient : SmoothOrientation4D M) {D D' : CInfFramedDisc b}
    (hCoreMap : discCoreMap4D D' = discCoreMap4D D) :
    discSelfInterSignSum orient D' = discSelfInterSignSum orient D := by
  classical
  unfold discSelfInterSignSum selfInterSignSum4D
  rw [show (fun x : Euc2 => D'.extMap (euc2ProdToEuc4 (x, 0))) = discCoreMap4D D' from rfl,
    show (fun x : Euc2 => D.extMap (euc2ProdToEuc4 (x, 0))) = discCoreMap4D D from rfl]
  -- Now both sides read the same core map, so they are equal.
  rw [hCoreMap]

/-! ## 2. The core-fixed thinning preserves the double-point set literally -/

/-- **The core-fixed thinning preserves the *ordered* double-point set exactly.** -/
theorem fab2_DP_eq_of_coreFixed_thinning
    (D : CInfFramedDisc b)
    (hDbij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p))) :
    ∃ (D' : CInfFramedDisc b), fab2DP D' = fab2DP D := by
  obtain ⟨D', _, _, _, _, hCoreMap, hCore⟩ := D.exists_coreFixed_strictNormalThinning hDbij
  refine ⟨D', ?_⟩
  ext p
  constructor
  · intro hp
    exact ⟨hp.1, (hCore p.1).symm.trans (hp.2.trans (hCore p.2))⟩
  · intro hp
    exact ⟨hp.1, (hCore p.1).trans (hp.2.trans (hCore p.2).symm)⟩

/-- **The core-fixed thinning leaves the algebraic self-intersection number
*unchanged*.**

This is stronger than a sign-preserving bijection: the double-point set and every
transverse sign are *literally* the same, because the core map — the only thing the
sign and the double-point set depend on — is unchanged. -/
theorem fab2_selfInterSignSum_eq_of_coreFixed_thinning
    (orient : SmoothOrientation4D M)
    (D : CInfFramedDisc b)
    (hDbij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p))) :
    ∃ (D' : CInfFramedDisc b),
      discSelfInterSignSum orient D' = discSelfInterSignSum orient D := by
  classical
  obtain ⟨D', _, _, _, _, hCoreMap, _hCore⟩ := D.exists_coreFixed_strictNormalThinning hDbij
  exact ⟨D', fab2_selfInterSignSum_eq_of_coreMap_eq orient hCoreMap⟩
/-! ## 3. The full chain, with the one remaining link isolated -/

/-- **The reduction of G4's `cap_balance` to the one remaining link.**

Statement.  Let `D₀` be a cap, `D₁` its image under the *first* step of the chain
(the bump shear of `exists_transverse_cap_perturbation`), `D₂` its image under the
two transverse engines (`disc_make_transverse_to_discs_and_avoid` then
`disc_eliminate_bad_self_dp`), and `D₃` its image under the core-fixed normal
thinning.  Suppose the balance is transported across the *first* step, i.e. suppose
`D₁` has the same algebraic self-intersection number as `D₀`.  Then the triple-free
cap `D₃` has the same algebraic self-intersection number as `D₀`.

**What is *not* proved.**  The hypothesis on the *first* step is an assumption in
this lemma; it is exactly the remaining G4 link.  Everything else in the chain is
compiled and unconditional:

* the two transverse engines: `Core/P1BFAB2_EngineTransfer4D.lean`;
* the core-fixed thinning: `fab2_selfInterSignSum_eq_of_coreFixed_thinning` above. -/
theorem fab2_preparedCap_balance_of_transverse_chain
    (orient : SmoothOrientation4D M)
    {D₀ D₁ D₂ D₃ : CInfFramedDisc b}
    -- the *first* step of the chain: the bump shear of `exists_transverse_cap_perturbation`
    (hfirst : discSelfInterSignSum orient D₁ = discSelfInterSignSum orient D₀)
    -- the second and third steps: the two transverse engines
    (_hfin0 : (fab2DP D₀).Finite) (hfin1 : (fab2DP D₁).Finite) (hfin2 : (fab2DP D₂).Finite)
    (he₁ : fab2DP D₀ ≃ fab2DP D₁)
    (hs₁ : ∀ p, manifoldTransverseSign4D orient (discCoreMap4D D₁) (discCoreMap4D D₁)
        (he₁ p).val.1.1 (he₁ p).val.2.1 =
      manifoldTransverseSign4D orient (discCoreMap4D D₀) (discCoreMap4D D₀) p.val.1.1 p.val.2.1)
    (he₂ : fab2DP D₁ ≃ fab2DP D₂)
    (hs₂ : ∀ p, manifoldTransverseSign4D orient (discCoreMap4D D₂) (discCoreMap4D D₂)
        (he₂ p).val.1.1 (he₂ p).val.2.1 =
      manifoldTransverseSign4D orient (discCoreMap4D D₁) (discCoreMap4D D₁)
        p.val.1.1 p.val.2.1)
    -- the core-fixed thinning: the core *maps* coincide
    (hthin : discCoreMap4D D₃ = discCoreMap4D D₂) :
    discSelfInterSignSum orient D₃ = discSelfInterSignSum orient D₀ := by
  classical
  -- Step 1: the two transverse engines compose into a sign-preserving equivalence.
  have hseng : ∀ p, manifoldTransverseSign4D orient (discCoreMap4D D₂) (discCoreMap4D D₂)
      ((he₁.trans he₂) p).val.1.1 ((he₁.trans he₂) p).val.2.1 =
    manifoldTransverseSign4D orient (discCoreMap4D D₀) (discCoreMap4D D₀) p.val.1.1 p.val.2.1 := by
    intro p
    have h2 := hs₂ (he₁ p)
    have h1 := hs₁ p
    rw [Equiv.trans_apply]
    exact h2.trans h1
  -- Step 2: the balance of `D₂` equals the balance of `D₀`.
  have hbal₂ : discSelfInterSignSum orient D₂ = discSelfInterSignSum orient D₁ :=
    (fab2_selfInterSignSum_eq_of_engine_equiv (orient := orient) (D := D₁) (D' := D₂)
      hfin1 hfin2 he₂ hs₂).symm
  -- Step 3: the core-fixed thinning does not change the balance.
  have hbal₃ : discSelfInterSignSum orient D₃ = discSelfInterSignSum orient D₂ :=
    fab2_selfInterSignSum_eq_of_coreMap_eq orient hthin
  rw [hbal₃, hbal₂]
  exact hfirst

/-- **The corollary that closes G4's `cap_balance` for the injective-core case.**

If the cap at the *start* of the chain has an injective core, its algebraic
self-intersection number is `0`; hence so is the triple-free cap's — provided the
balance is transported across the first step of the chain (`hfirst`).  This is the
case that applies to the actual height-2 caps, whose double-point sets are empty
(compiled at `Core/BKKPR15_16_A3_Height2Model4D.lean:1128-1131`). -/
theorem fab2_preparedCap_balance_zero_of_injective_core_of_transverse_chain
    (orient : SmoothOrientation4D M)
    {D₀ D₁ D₂ D₃ : CInfFramedDisc b}
    (hfirst : discSelfInterSignSum orient D₁ = discSelfInterSignSum orient D₀)
    (_hfin0 : (fab2DP D₀).Finite) (hfin1 : (fab2DP D₁).Finite) (hfin2 : (fab2DP D₂).Finite)
    (he₁ : fab2DP D₀ ≃ fab2DP D₁)
    (hs₁ : ∀ p, manifoldTransverseSign4D orient (discCoreMap4D D₁) (discCoreMap4D D₁)
        (he₁ p).val.1.1 (he₁ p).val.2.1 =
      manifoldTransverseSign4D orient (discCoreMap4D D₀) (discCoreMap4D D₀) p.val.1.1 p.val.2.1)
    (he₂ : fab2DP D₁ ≃ fab2DP D₂)
    (hs₂ : ∀ p, manifoldTransverseSign4D orient (discCoreMap4D D₂) (discCoreMap4D D₂)
        (he₂ p).val.1.1 (he₂ p).val.2.1 =
      manifoldTransverseSign4D orient (discCoreMap4D D₁) (discCoreMap4D D₁)
        p.val.1.1 p.val.2.1)
    (hthin : discCoreMap4D D₃ = discCoreMap4D D₂)
    (hinj : Function.Injective (fun x : ClosedD2 => D₀.core x)) :
    discSelfInterSignSum orient D₃ = 0 := by
  have h := fab2_preparedCap_balance_of_transverse_chain orient hfirst _hfin0 hfin1 hfin2
    he₁ hs₁ he₂ hs₂ hthin
  rw [h]
  exact fab2_selfInterSignSum_zero_of_injective_core D₀ orient hinj

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.fab2_selfInterSignSum_eq_of_coreMap_eq
#print axioms Poincare4DModern.Core.fab2_DP_eq_of_coreFixed_thinning
#print axioms Poincare4DModern.Core.fab2_selfInterSignSum_eq_of_coreFixed_thinning
#print axioms Poincare4DModern.Core.fab2_preparedCap_balance_of_transverse_chain
#print axioms Poincare4DModern.Core.fab2_preparedCap_balance_zero_of_injective_core_of_transverse_chain
