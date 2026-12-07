import Poincare4DModern.Core.BKKPR15_16GlobalProp16Unconditional4D
import Poincare4DModern.Core.P1BFAB2_SignSumInvariant4D

/-!
# FAB2 — G4's balance transfer along the compiled perturbation engines

## What this file adds to `Core/P1BFAB2_SignSumInvariant4D.lean`

`Core/P1BFAB2_SignSumInvariant4D.lean` compiles the *algebraic* statement:

```lean
fab2_selfInterSignSum_eq_of_engine_equiv
    … (e : fab2DP D ≃ fab2DP D')
    (hsign : ∀ p, manifoldTransverseSign4D … (e p).val.1.1 (e p).val.2.1 =
              manifoldTransverseSign4D … p.val.1.1 p.val.2.1) :
    discSelfInterSignSum orient D = discSelfInterSignSum orient D'
```

This file makes that statement **directly usable with the two compiled engines of the
preparation chain**, so that a later prover does not have to re-do the glue:

* `disc_make_transverse_to_discs_and_avoid`
  (`Core/BKKPR15_16GlobalProp16Unconditional4D.lean:7665`) — the *first* engine of
  `exists_tripleFree_transverse_discFamily`;
* `disc_eliminate_bad_self_dp`
  (`Core/BKKPR15_16GlobalProp16Unconditional4D.lean:7183`) — the *second* engine of
  `exists_tripleFree_transverse_discFamily`.

Both export, in their conclusion, exactly

```lean
(∃ e_self : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D.core p.1 = D.core p.2} ≃
             {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D'.core p.1 = D'.core p.2},
  ∀ p, manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D D')
        (e_self p).1.1.1 (e_self p).1.2.1 =
    manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D D) p.1.1.1 p.1.2.1)
```

i.e. exactly the `fab2DP` form with exactly the sign clause that
`fab2_selfInterSignSum_eq_of_engine_equiv` wants.

## The finiteness bookkeeping

`discSelfInterSignSum` is defined through the `if h : (orderedDPSet4D core).Finite`
branch, so the finiteness of *both* double-point sets is needed.  The old set's
finiteness is a hypothesis (it comes from the prepared packet's `cap_self_finite`);
the new set's finiteness **follows from the equivalence**, because the new set is
the image of the old one under `e_self`.  That is `fab2_DP_finite_of_equiv` below.

## The chain

```lean
fab2_selfInterSignSum_eq_of_transverse_engines
    … : discSelfInterSignSum orient D = discSelfInterSignSum orient D₂
```

composes the two engines of `exists_tripleFree_transverse_discFamily` and yields
**the balance of the triple-free cap equals the balance of the prepared cap**.

## What is NOT proved here

This file does **not** close G4.  Two links are still missing:

1. the *first* step of the chain, `exists_family_transverse_caps_v3` →
   `exists_transverse_cap_perturbation` (`Core/BKKPR17_18PushOff4D.lean:710`), which
   perturbs by the one-parameter bump shear `φ u = boxBump2D c r u • v` and exports
   **no** `e_self`;
2. P1C's `P1CSelectedCrossingMeridianFills`.

For link 1 see `coord_lead/W2/FAB2/HANDOVER.md` §14, routes (a)/(b)/(c).
-/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core

open Set Function Metric Topology Filter
open scoped Manifold ContDiff
open Poincare4DModern.DiffTop

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
variable {K : Set M} {b : FramedDiskBoundary M K}

/-! ## 1. Finiteness is transported along the engines' equivalence -/

/-- **A finite double-point set stays finite under the engines' `e_self`.**

This is what makes `discSelfInterSignSum`'s `Finite` branch legitimate on the *new*
side of the transfer. -/
theorem fab2_DP_finite_of_equiv {D D' : CInfFramedDisc b}
    (hfin : (fab2DP D).Finite) (e : fab2DP D ≃ fab2DP D') :
    (fab2DP D').Finite := by
  show Finite ↑(fab2DP D')
  rw [← e.finite_iff]
  show Finite ↑(fab2DP D)
  exact hfin

/-- The same statement in the `orderedDPSet4D` form used by `discSelfInterSignSum`. -/
theorem fab2_orderedDP_finite_of_equiv {D D' : CInfFramedDisc b}
    (hfin : (orderedDPSet4D (discCoreMap4D D)).Finite)
    (e : orderedDPSet4D (discCoreMap4D D) ≃ orderedDPSet4D (discCoreMap4D D')) :
    (orderedDPSet4D (discCoreMap4D D')).Finite :=
  e.finite_iff.mp hfin

/-! ## 2. The first engine: `disc_make_transverse_to_discs_and_avoid` -/

/-- **The balance is transported by the first engine of the triple-free preparation.**

`disc_make_transverse_to_discs_and_avoid` is the *first* of the two engines of
`exists_tripleFree_transverse_discFamily`.  It exports a sign-preserving bijection
`e_self` on the ordered double-point sets; this corollary turns that into an equality
of the algebraic self-intersection numbers.  **No size hypothesis is needed** — the
engine's `e_self` is the mechanism, not an ε-margin. -/
theorem fab2_selfInterSignSum_eq_of_make_transverse_engine
    (orient : SmoothOrientation4D M)
    (horient_loc : ∀ e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M,
      ∀ p ∈ e.source, ∀ᶠ q in 𝓝 p, orient.chartSign e q = orient.chartSign e p)
    {mS mE : ℕ} (S : Fin mS → CInfFramedSphere M K)
    {bE : Fin mE → FramedDiskBoundary M K} (E : ∀ j : Fin mE, CInfFramedDisc (bE j))
    {Z_avoid : Set M} (hZ_fin : Z_avoid.Finite)
    (hZ_bdy : Disjoint Z_avoid (Set.range b.map))
    (hS_bdy : ∀ l : Fin mS, Disjoint (Set.range (S l).framing) (Set.range b.map))
    (hE_bdy : ∀ j : Fin mE, Disjoint (Set.range (E j).framing) (Set.range b.map))
    (D : CInfFramedDisc b)
    (hD_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    (hD_int_bdy : Disjoint (D.framing '' handleInterior) (Set.range b.map))
    (hD_bdy_E : ∀ j : Fin mE, Disjoint (Set.range D.framing) (Set.range (bE j).map))
    (hD_dp_open : ∀ (x y : ClosedD2), x ≠ y → D.core x = D.core y →
      ‖(x : Euc 2)‖ < 1 ∧ ‖(y : Euc 2)‖ < 1)
    (htransv_self : ∀ x y : ClosedD2, x ≠ y → D.core x = D.core y →
      manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D D) x.1 y.1 ≠ 0)
    (htransv_S : ∀ (l : Fin mS) (x : ClosedD2) (y : SphereS2), D.core x = (S l).core y →
      manifoldTransverseSign4D orient (discCoreMap4D D) (sphereLocalCoreMap4D (S l) y)
        x.1 (sphereLocalCoord4D y) ≠ 0)
    (hfin : (fab2DP D).Finite) :
    ∃ (D' : CInfFramedDisc b),
      discSelfInterSignSum orient D = discSelfInterSignSum orient D' := by
  classical
  obtain ⟨D', _hsub, _hint, _hbij, _hopen, _hZ, ⟨e, he⟩, _hS, _hE⟩ :=
    disc_make_transverse_to_discs_and_avoid orient horient_loc S E hZ_fin hZ_bdy hS_bdy hE_bdy
      D hD_bij hD_int_bdy hD_bdy_E hD_dp_open htransv_self htransv_S
  -- The new double-point set is finite, because it is the image of the old one.
  have hfin' : (fab2DP D').Finite := fab2_DP_finite_of_equiv hfin e
  refine ⟨D', ?_⟩
  exact fab2_selfInterSignSum_eq_of_engine_equiv orient hfin hfin' e (fun p => he p)

/-! ## 3. The second engine: `disc_eliminate_bad_self_dp` -/

/-- **The balance is transported by the second engine of the triple-free preparation.**

`disc_eliminate_bad_self_dp` is the *second* engine of
`exists_tripleFree_transverse_discFamily`.  It removes the "bad" self double points
and exports a sign-preserving bijection `e_self`; this corollary turns that into an
equality of the algebraic self-intersection numbers.  **No size hypothesis is
needed.** -/
theorem fab2_selfInterSignSum_eq_of_eliminate_bad_self_engine
    (orient : SmoothOrientation4D M)
    (horient_loc : ∀ e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M,
      ∀ p ∈ e.source, ∀ᶠ q in 𝓝 p, orient.chartSign e q = orient.chartSign e p)
    {mS mE : ℕ} (S : Fin mS → CInfFramedSphere M K)
    {bE : Fin mE → FramedDiskBoundary M K} (E : ∀ j : Fin mE, CInfFramedDisc (bE j))
    {Z_avoid : Set M} (hZ_fin : Z_avoid.Finite)
    (hS_bdy : ∀ l : Fin mS, Disjoint (Set.range (S l).framing) (Set.range b.map))
    (hE_bdy : ∀ j : Fin mE, Disjoint (Set.range (E j).framing) (Set.range b.map))
    (D : CInfFramedDisc b)
    (hD_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (D.extMap (handleToEuc4 p)) ∘ D.extMap) (handleToEuc4 p)))
    (hD_int_bdy : Disjoint (D.framing '' handleInterior) (Set.range b.map))
    (hD_bdy_E : ∀ j : Fin mE, Disjoint (Set.range D.framing) (Set.range (bE j).map))
    (hD_dp_open : ∀ (x y : ClosedD2), x ≠ y → D.core x = D.core y →
      ‖(x : Euc 2)‖ < 1 ∧ ‖(y : Euc 2)‖ < 1)
    (hdisj_Z : Disjoint (Set.range D.core) Z_avoid)
    (htransv_self : ∀ x y : ClosedD2, x ≠ y → D.core x = D.core y →
      manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D D) x.1 y.1 ≠ 0)
    (htransv_S : ∀ (l : Fin mS) (x : ClosedD2) (y : SphereS2), D.core x = (S l).core y →
      manifoldTransverseSign4D orient (discCoreMap4D D) (sphereLocalCoreMap4D (S l) y)
        x.1 (sphereLocalCoord4D y) ≠ 0)
    (htransv_E : ∀ (j : Fin mE) (x y : ClosedD2), D.core x = (E j).core y →
      manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D (E j)) x.1 y.1 ≠ 0)
    (hfin : (fab2DP D).Finite) :
    ∃ (D' : CInfFramedDisc b),
      discSelfInterSignSum orient D = discSelfInterSignSum orient D' := by
  classical
  obtain ⟨D', _hsub, _hint, _hbij, _hopen, _hZ, ⟨e, he⟩, _hS, _hE, _h3, _h4, _h5⟩ :=
    disc_eliminate_bad_self_dp orient horient_loc S E hZ_fin hS_bdy hE_bdy
      D hD_bij hD_int_bdy hD_bdy_E hD_dp_open hdisj_Z htransv_self htransv_S htransv_E
  have hfin' : (fab2DP D').Finite := fab2_DP_finite_of_equiv hfin e
  refine ⟨D', ?_⟩
  exact fab2_selfInterSignSum_eq_of_engine_equiv orient hfin hfin' e (fun p => he p)

/-! ## 4. The two engines composed: the balance of the triple-free cap -/

/-- **The composition of the two engines' equivalences is again a sign-preserving
equivalence.**

This is the algebraic form of "the triple-free preparation did not change the
algebraic self-intersection number". -/
theorem fab2_selfInterSignSum_eq_of_two_equivs
    (orient : SmoothOrientation4D M) {D D₁ D₂ : CInfFramedDisc b}
    (hfin0 : (fab2DP D).Finite) (_hfin1 : (fab2DP D₁).Finite) (hfin2 : (fab2DP D₂).Finite)
    (e₁ : fab2DP D ≃ fab2DP D₁) (e₂ : fab2DP D₁ ≃ fab2DP D₂)
    (hs₁ : ∀ p, manifoldTransverseSign4D orient (discCoreMap4D D₁) (discCoreMap4D D₁)
        (e₁ p).val.1.1 (e₁ p).val.2.1 =
      manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D D) p.val.1.1 p.val.2.1)
    (hs₂ : ∀ p, manifoldTransverseSign4D orient (discCoreMap4D D₂) (discCoreMap4D D₂)
        (e₂ p).val.1.1 (e₂ p).val.2.1 =
      manifoldTransverseSign4D orient (discCoreMap4D D₁) (discCoreMap4D D₁)
        p.val.1.1 p.val.2.1) :
    discSelfInterSignSum orient D = discSelfInterSignSum orient D₂ := by
  classical
  -- The sign clause for the composed equivalence.
  have hs : ∀ p, manifoldTransverseSign4D orient (discCoreMap4D D₂) (discCoreMap4D D₂)
      ((e₁.trans e₂) p).val.1.1 ((e₁.trans e₂) p).val.2.1 =
    manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D D) p.val.1.1 p.val.2.1 := by
    intro p
    have h2 := hs₂ (e₁ p)
    have h1 := hs₁ p
    rw [Equiv.trans_apply]
    exact h2.trans h1
  exact fab2_selfInterSignSum_eq_of_engine_equiv orient hfin0 hfin2 (e₁.trans e₂) hs

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.fab2_DP_finite_of_equiv
#print axioms Poincare4DModern.Core.fab2_orderedDP_finite_of_equiv
#print axioms Poincare4DModern.Core.fab2_selfInterSignSum_eq_of_make_transverse_engine
#print axioms Poincare4DModern.Core.fab2_selfInterSignSum_eq_of_eliminate_bad_self_engine
#print axioms Poincare4DModern.Core.fab2_selfInterSignSum_eq_of_two_equivs
