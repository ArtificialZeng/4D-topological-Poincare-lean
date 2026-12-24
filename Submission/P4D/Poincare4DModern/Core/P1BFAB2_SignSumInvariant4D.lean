import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_A8_SelfPlumbedGlue4D
import Submission.P4D.Poincare4DModern.Core.P1BFAB2_Balance4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# FAB2 — the algebraic self-intersection sum is invariant under a sign-preserving
# bijection of the ordered double-point set (G4)

## The question

`V3BalancedCoreCaps.cap_balance` asks

```lean
∀ k i, discSelfInterSignSum P.orient (cap k i).disc = 0
```

The *prepared* caps of `V3PreparedTripleFreeCaps` are produced from the original
height-2 caps by a chain of perturbations, and each of those perturbations is
compiled to export a **sign-preserving bijection** between the old and the new
**ordered** double-point sets:

* `disc_make_transverse_to_discs_and_avoid`
  (`Core/BKKPR15_16GlobalProp16Unconditional4D.lean:7695`) produces
  `e_self : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D.core p.1 = D.core p.2} ≃
                {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D'.core p.1 = D'.core p.2}`
  together with
  `manifoldTransverseSign4D … (e_self p) … = manifoldTransverseSign4D … p …`;
* `disc_eliminate_bad_self_dp`
  (`Core/BKKPR15_16GlobalProp16Unconditional4D.lean:7215`) produces exactly the same
  `e_self` with the same sign clause.

So the **algebraic** self-intersection number is *invariant* along the preparation
chain, and the balance of the prepared caps is the balance of the original caps.

This file compiles that invariance statement, in the exact form needed by G4.

## The lemmas

* `fab2DP` — the ordered double-point set of a disc in the `ClosedD2 × ClosedD2`
  form used by the compiled engines;
* `fab2DPToOrdered` — the explicit bridge equivalence between that form and
  `orderedDPSet4D (discCoreMap4D D)`, the form `selfInterSignSum4D` uses;
* `fab2_orderedDPSet_finite_iff_dp_finite` — finiteness in one form iff in the other;
* `fab2_selfInterSignSum_eq_of_signPreserving_equiv` — **the algebraic
  self-intersection number is the same before and after a perturbation that
  transports the transverse signs**;
* `fab2_selfInterSignSum_eq_of_engine_equiv` — the same, phrased directly in terms
  of the `e_self` that the compiled engines export.

## Why this settles G4's balance (modulo the chain)

Combined with `Core/P1BFAB2_Balance4D.lean`:

* `fab2_selfInterSignSum_zero_of_no_doublePoints` — the balance of a disc with an
  empty double-point set is `0`.  The *original* height-2 caps of A3's Euclidean
  model have `C.disc.doublePoints = ∅` (compiled at
  `Core/BKKPR15_16_A3_Height2Model4D.lean:1128-1131`).
* the invariance above — the balance is preserved along every step of the
  preparation.

Hence `cap_balance` for the prepared caps reduces to the compiled emptiness of the
original caps' double-point sets.

## What is NOT proved here

This file proves the *algebraic* invariance.  It does **not** prove that the whole
preparation chain consists of steps exporting such an `e_self`; that must be
established by walking the chain

`height2CapDisc` → `exists_family_transverse_caps_v3` → `exists_tripleFree_transverse_discFamily`
→ `exists_coreFixed_strictNormalThinning`

and extracting the `e_self` of each step.  The *core-fixed* thinning step is
already known to change nothing (it satisfies `discCoreMap4D D' = discCoreMap4D D`),
so the steps that matter are the two transverse-family engines.

-/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core

open Set Function Metric Topology Filter
open scoped Manifold ContDiff
open Poincare4DModern.DiffTop

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
variable {K : Set M} {b : FramedDiskBoundary M K}

/-- The ordered double-point set of a disc, in the `ClosedD2 × ClosedD2` form used by
the compiled perturbation engines. -/
def fab2DP (D : CInfFramedDisc b) : Set (ClosedD2 × ClosedD2) :=
  {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D.core p.1 = D.core p.2}

/-- **The `ClosedD2`-form double-point set is in bijection with
`orderedDPSet4D (discCoreMap4D D)`.**  This is the bridge between the engines'
`e_self` and the definition `selfInterSignSum4D` actually uses. -/
def fab2DPToOrdered (D : CInfFramedDisc b) : fab2DP D ≃ orderedDPSet4D (discCoreMap4D D) where
  toFun p :=
    ⟨(p.val.1.1, p.val.2.1), by
      have hp : p.val.1 ≠ p.val.2 ∧ D.core p.val.1 = D.core p.val.2 := p.property
      refine ⟨p.val.1.2, p.val.2.2, ?_, ?_⟩
      · intro hcon
        exact hp.1 (Subtype.ext hcon)
      · calc
          discCoreMap4D D p.val.1.1 = D.extMap (euc2ProdToEuc4 ((p.val.1 : Euc2), 0)) := rfl
          _ = D.core p.val.1 := (fab2_core_eq_zeroSlice D p.val.1).symm
          _ = D.core p.val.2 := hp.2
          _ = D.extMap (euc2ProdToEuc4 ((p.val.2 : Euc2), 0)) := fab2_core_eq_zeroSlice D p.val.2
          _ = discCoreMap4D D p.val.2.1 := rfl⟩
  invFun q :=
    ⟨(⟨q.val.1, q.property.1⟩, ⟨q.val.2, q.property.2.1⟩), by
      have hq : (q.val.1 : Euc2) ∈ ClosedD2 ∧ (q.val.2 : Euc2) ∈ ClosedD2 ∧
          (q.val.1 : Euc2) ≠ (q.val.2 : Euc2) ∧
          discCoreMap4D D q.val.1 = discCoreMap4D D q.val.2 := q.property
      refine ⟨?_, ?_⟩
      · intro hcon
        exact hq.2.2.1 (congrArg (fun w : ClosedD2 => (w : Euc2)) hcon)
      · calc
          D.core ⟨q.val.1, hq.1⟩ = D.extMap (euc2ProdToEuc4 ((q.val.1 : Euc2), 0)) :=
            fab2_core_eq_zeroSlice D ⟨q.val.1, hq.1⟩
          _ = discCoreMap4D D q.val.1 := rfl
          _ = discCoreMap4D D q.val.2 := hq.2.2.2
          _ = D.extMap (euc2ProdToEuc4 ((q.val.2 : Euc2), 0)) := rfl
          _ = D.core ⟨q.val.2, hq.2.1⟩ := (fab2_core_eq_zeroSlice D ⟨q.val.2, hq.2.1⟩).symm⟩
  left_inv := by
    intro p
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      rfl
    · apply Subtype.ext
      rfl
  right_inv := by
    intro q
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · rfl

/-- **Finiteness of the `ClosedD2`-form double-point set (the engines' form) is
equivalent to finiteness of `orderedDPSet4D` (the form `selfInterSignSum4D` uses).** -/
theorem fab2_orderedDPSet_finite_iff_dp_finite (D : CInfFramedDisc b) :
    (fab2DP D).Finite ↔ (orderedDPSet4D (discCoreMap4D D)).Finite :=
  (fab2DPToOrdered D).finite_iff

/-- **The algebraic self-intersection number is invariant under a sign-preserving
bijection of the ordered double-point sets.**

This is the algebraic form of "the perturbation did not change the algebraic
self-intersection number".  It is what makes the *balance* `cap_balance` an
invariant of the preparation chain, and it is the reason the balance of the
prepared caps is the balance of the original caps. -/
theorem fab2_selfInterSignSum_eq_of_signPreserving_equiv
    (orient : SmoothOrientation4D M) {D D' : CInfFramedDisc b}
    (hSfin : (orderedDPSet4D (discCoreMap4D D)).Finite)
    (hS'fin : (orderedDPSet4D (discCoreMap4D D')).Finite)
    (e : orderedDPSet4D (discCoreMap4D D) ≃ orderedDPSet4D (discCoreMap4D D'))
    (hsign : ∀ p, manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D D')
        (e p).val.1 (e p).val.2 =
      manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D D) p.val.1 p.val.2) :
    discSelfInterSignSum orient D = discSelfInterSignSum orient D' := by
  classical
  have hbranch : discSelfInterSignSum orient D =
      (∑ p ∈ hSfin.toFinset, manifoldTransverseSign4D orient
        (discCoreMap4D D) (discCoreMap4D D) p.1 p.2) / 2 := by
    unfold discSelfInterSignSum selfInterSignSum4D
    rw [show (fun x : Euc2 => D.extMap (euc2ProdToEuc4 (x, 0))) = discCoreMap4D D from rfl,
      dite_eq_left_of_eq_true (eq_true hSfin)]
  have hbranch' : discSelfInterSignSum orient D' =
      (∑ p ∈ hS'fin.toFinset, manifoldTransverseSign4D orient
        (discCoreMap4D D') (discCoreMap4D D') p.1 p.2) / 2 := by
    unfold discSelfInterSignSum selfInterSignSum4D
    rw [show (fun x : Euc2 => D'.extMap (euc2ProdToEuc4 (x, 0))) = discCoreMap4D D' from rfl,
      dite_eq_left_of_eq_true (eq_true hS'fin)]
  -- Reindex the old sum along the bijection `e`.
  have hreindex : (∑ p ∈ hSfin.toFinset, manifoldTransverseSign4D orient
        (discCoreMap4D D) (discCoreMap4D D) p.1 p.2) =
      (∑ p ∈ hS'fin.toFinset, manifoldTransverseSign4D orient
        (discCoreMap4D D') (discCoreMap4D D') p.1 p.2) := by
    have hi_mem : ∀ (a : Euc2 × Euc2) (ha : a ∈ hSfin.toFinset),
        (e ⟨a, (hSfin.mem_toFinset (a := a)).mp ha⟩).val ∈ hS'fin.toFinset := by
      intro a ha
      rw [hS'fin.mem_toFinset]
      exact (e ⟨a, (hSfin.mem_toFinset (a := a)).mp ha⟩).2
    have hi_inj : ∀ (a₁ : Euc2 × Euc2) (ha₁ : a₁ ∈ hSfin.toFinset)
        (a₂ : Euc2 × Euc2) (ha₂ : a₂ ∈ hSfin.toFinset),
        (e ⟨a₁, (hSfin.mem_toFinset (a := a₁)).mp ha₁⟩).val =
        (e ⟨a₂, (hSfin.mem_toFinset (a := a₂)).mp ha₂⟩).val → a₁ = a₂ := by
      intro a₁ ha₁ a₂ ha₂ heq
      have hsub : e ⟨a₁, (hSfin.mem_toFinset (a := a₁)).mp ha₁⟩ =
          e ⟨a₂, (hSfin.mem_toFinset (a := a₂)).mp ha₂⟩ :=
        Subtype.ext heq
      have hmem : (⟨a₁, (hSfin.mem_toFinset (a := a₁)).mp ha₁⟩ :
          orderedDPSet4D (discCoreMap4D D)) =
          ⟨a₂, (hSfin.mem_toFinset (a := a₂)).mp ha₂⟩ := e.injective hsub
      exact congrArg Subtype.val hmem
    have hi_surj : ∀ (b : Euc2 × Euc2) (hb : b ∈ hS'fin.toFinset),
        ∃ (a : Euc2 × Euc2) (ha : a ∈ hSfin.toFinset),
          (e ⟨a, (hSfin.mem_toFinset (a := a)).mp ha⟩).val = b := by
      intro b hb
      have hb' : b ∈ orderedDPSet4D (discCoreMap4D D') := (hS'fin.mem_toFinset (a := b)).mp hb
      have hxe : e (e.symm ⟨b, hb'⟩) = ⟨b, hb'⟩ := e.apply_symm_apply ⟨b, hb'⟩
      set x : orderedDPSet4D (discCoreMap4D D) := e.symm ⟨b, hb'⟩ with hx
      have hxmem : x.val ∈ orderedDPSet4D (discCoreMap4D D) := x.2
      have hxmem' : x.val ∈ hSfin.toFinset := by
        rw [hSfin.mem_toFinset]
        exact hxmem
      refine ⟨x.val, hxmem', ?_⟩
      have hsub : (⟨x.val, hxmem⟩ : orderedDPSet4D (discCoreMap4D D)) = x := by
        apply Subtype.ext
        rfl
      have hval : (e (⟨x.val, hxmem⟩ : orderedDPSet4D (discCoreMap4D D))).val = b := by
        rw [hsub, hxe]
      exact hval
    have h := Finset.sum_bij
      (f := fun a : Euc2 × Euc2 => manifoldTransverseSign4D orient
        (discCoreMap4D D) (discCoreMap4D D) a.1 a.2)
      (g := fun b : Euc2 × Euc2 => manifoldTransverseSign4D orient
        (discCoreMap4D D') (discCoreMap4D D') b.1 b.2)
      (fun (a : Euc2 × Euc2) (ha : a ∈ hSfin.toFinset) =>
        (e ⟨a, (hSfin.mem_toFinset (a := a)).mp ha⟩).val)
      hi_mem hi_inj hi_surj
      (fun a ha => by
        have hm : a ∈ orderedDPSet4D (discCoreMap4D D) :=
          (hSfin.mem_toFinset (a := a)).mp ha
        have hs := hsign ⟨a, hm⟩
        show manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D D) a.1 a.2 =
          manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D D')
            (e ⟨a, hm⟩).val.1 (e ⟨a, hm⟩).val.2
        exact hs.symm)
    exact h
  rw [hbranch, hbranch', hreindex]

/-- **The algebraic self-intersection number is invariant under the `e_self`
bijection that the compiled perturbation engines export.**

This is the form G4 needs: the engines
(`disc_make_transverse_to_discs_and_avoid`, `disc_eliminate_bad_self_dp`) hand
back exactly such an `e_self`, with exactly such a sign clause, so the balance is
preserved along the preparation chain. -/
theorem fab2_selfInterSignSum_eq_of_engine_equiv
    (orient : SmoothOrientation4D M) {D D' : CInfFramedDisc b}
    (hSfin : (fab2DP D).Finite)
    (hS'fin : (fab2DP D').Finite)
    (e : fab2DP D ≃ fab2DP D')
    (hsign : ∀ p, manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D D')
        (e p).val.1.1 (e p).val.2.1 =
      manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D D) p.val.1.1 p.val.2.1) :
    discSelfInterSignSum orient D = discSelfInterSignSum orient D' := by
  classical
  have hSfin' : (orderedDPSet4D (discCoreMap4D D)).Finite :=
    (fab2_orderedDPSet_finite_iff_dp_finite D).mp hSfin
  have hS'fin' : (orderedDPSet4D (discCoreMap4D D')).Finite :=
    (fab2_orderedDPSet_finite_iff_dp_finite D').mp hS'fin
  -- The transported equivalence on the `orderedDPSet4D` form.
  set e' : orderedDPSet4D (discCoreMap4D D) ≃ orderedDPSet4D (discCoreMap4D D') :=
    ((fab2DPToOrdered D).symm.trans e).trans (fab2DPToOrdered D') with he'
  -- The sign clause for `e'`.
  have hsign' : ∀ p, manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D D')
      (e' p).val.1 (e' p).val.2 =
    manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D D) p.val.1 p.val.2 := by
    intro p
    -- The `fab2DP` preimage of `p`.
    set q : fab2DP D := (fab2DPToOrdered D).symm p with hq
    have hqval : q.val.1.1 = p.val.1 ∧ q.val.2.1 = p.val.2 := by
      refine ⟨?_, ?_⟩
      · exact congrArg Prod.fst rfl
      · exact congrArg Prod.snd rfl
    -- The `orderedDPSet4D` image of `e q`.
    have he'val : (e' p).val.1 = (e q).val.1.1 ∧ (e' p).val.2 = (e q).val.2.1 := by
      refine ⟨?_, ?_⟩
      · exact congrArg Prod.fst rfl
      · exact congrArg Prod.snd rfl
    have hsignq := hsign q
    -- `hsignq` reads `(e q).val.1.1` where the goal reads `(e q).val.1` (a `ClosedD2`).
    have hsplit : (e q).val.1.1 = (e q).val.1.1 := rfl
    rw [he'val.1, he'val.2]
    -- Now the goal is about `(e q).val.1.1`, `(e q).val.2.1` on the left and
    -- `p.val.1`, `p.val.2` on the right.
    have hgoal : manifoldTransverseSign4D orient (discCoreMap4D D') (discCoreMap4D D')
        (e q).val.1.1 (e q).val.2.1 =
      manifoldTransverseSign4D orient (discCoreMap4D D) (discCoreMap4D D) p.val.1 p.val.2 := by
      rw [← hqval.1, ← hqval.2]
      exact hsignq
    exact hgoal
  exact fab2_selfInterSignSum_eq_of_signPreserving_equiv orient hSfin' hS'fin' e' hsign'

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.fab2_orderedDPSet_finite_iff_dp_finite
#print axioms Poincare4DModern.Core.fab2_selfInterSignSum_eq_of_signPreserving_equiv
#print axioms Poincare4DModern.Core.fab2_selfInterSignSum_eq_of_engine_equiv
