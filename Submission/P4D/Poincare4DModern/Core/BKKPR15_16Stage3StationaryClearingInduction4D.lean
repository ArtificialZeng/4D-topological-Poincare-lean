import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3SupportedSignedEdits4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3PendingPairBookkeeping4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Finite clearing of the stationary F sheets on ONE prepared active
Whitney map, with exact support and signed-source accounting. An actual
push removes a labelled strict F intersection and adds none. Compact
supports are unioned, and the untouched framing indices, all mixed
labels, all their signs and the distinguished diagonal are tracked
through the entire finite sequence. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

theorem CoreEditSupported.trans_union_p1a
    {X M : Type*} {f g h : X → M} {U V : Set M}
    (h₁ : CoreEditSupported f g U) (h₂ : CoreEditSupported g h V) :
    CoreEditSupported f h (U ∪ V) := by
  intro x
  rcases h₁ x with e₁|hU <;> rcases h₂ x with e₂|hV
  · exact Or.inl (e₂.trans e₁)
  · exact Or.inr ⟨Or.inr (e₁ ▸ hV.1),Or.inr hV.2⟩
  · exact Or.inr ⟨Or.inl hU.1,Or.inl (e₂.symm ▸ hU.2)⟩
  · exact Or.inr ⟨Or.inl hU.1,Or.inr hV.2⟩

section
variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}

/-- Labelled strict stationary intersections on the actual selected
Whitney core. Keeping the actual F source and not just the ambient
value is needed for a legitimate finite deletion. -/
def stage3StrictDiscHits (V : Stage2BalancedDETData P δ) (α : Euc 2 → M) :
    Set (Euc 2 × (ι × ClosedD2)) :=
  {p | p.1 ∈ parabLensInt2D ∧ α p.1 = (V.F₁ p.2.1).core p.2.2}

/-- Actual exact finite strict sheet hits imply finiteness of the
stationary subset, using the injective tagged source inclusion. -/
theorem stage3StrictDiscHits_finite_of_sheetHits
    (V : Stage2BalancedDETData P δ) (α : Euc 2 → M)
    (hFin : {pa : Euc 2 × SheetDom ι | pa.1 ∈ parabLensInt2D ∧
      α pa.1 = sheetCore V.F₁ V.G₁ pa.2}.Finite) :
    (stage3StrictDiscHits V α).Finite := by
  let f : Euc 2 × (ι × ClosedD2) → Euc 2 × SheetDom ι := fun p => (p.1,Sum.inl p.2)
  have hfi : Function.Injective f := fun p q h =>
    Prod.ext (congrArg (fun z : Euc 2 × SheetDom ι => z.1) h)
      (Sum.inl.inj (congrArg (fun z : Euc 2 × SheetDom ι => z.2) h))
  exact (hFin.preimage hfi.injOn).subset (fun _ h => h)

/-- Once a local one-hit actual F push is supplied, clear every strict
F branch of the selected W by finite cardinal descent. No global
finiteness is used; only this local intersection set is finite.
The ready predicate is retained by each actual edit. -/
theorem stage3_finite_stationary_clearing
    (α : Euc 2 → M) (C₀ B : Set M) (fixed : Set ι)
    (ready : Stage2BalancedDETData P δ → Prop)
    (hStep : ∀ V : Stage2BalancedDETData P δ, ready V →
      ∀ p ∈ stage3StrictDiscHits V α,
      ∃ (V' : Stage2BalancedDETData P δ) (U : Set M),
        ready V' ∧ IsCompact U ∧ U ⊆ C₀ ∧ Disjoint U B ∧
        (stage3StrictDiscHits V' α ⊆ stage3StrictDiscHits V α \ {p}) ∧
        (∀ i, CoreEditSupported (V.F₁ i).core (V'.F₁ i).core U) ∧
        (∀ i, V'.G₁ i = V.G₁ i) ∧
        (∀ i ∈ fixed, V'.F₁ i = V.F₁ i) ∧
        (∀ i, (V'.diag_dual_pt i).1 = (V.diag_dual_pt i).1) ∧
        (∀ i j, V'.excessMixed i j = V.excessMixed i j) ∧
        (∀ i j, ∀ x ∈ V.excessMixed i j,
          fgLocalSign V'.F₁ V'.G₁ i j x = fgLocalSign V.F₁ V.G₁ i j x))
    (V : Stage2BalancedDETData P δ) (hReady : ready V)
    (hFinite : (stage3StrictDiscHits V α).Finite) :
    ∃ (V' : Stage2BalancedDETData P δ) (U : Set M),
      ready V' ∧ IsCompact U ∧ U ⊆ C₀ ∧ Disjoint U B ∧
      (∀ p ∈ parabLensInt2D, ∀ i (x : ClosedD2), α p ≠ (V'.F₁ i).core x) ∧
      (∀ i, CoreEditSupported (V.F₁ i).core (V'.F₁ i).core U) ∧
      (∀ i, V'.G₁ i = V.G₁ i) ∧
      (∀ i ∈ fixed, V'.F₁ i = V.F₁ i) ∧
      (∀ i, (V'.diag_dual_pt i).1 = (V.diag_dual_pt i).1) ∧
      (∀ i j, V'.excessMixed i j = V.excessMixed i j) ∧
      ∀ i j, ∀ x ∈ V.excessMixed i j,
        fgLocalSign V'.F₁ V'.G₁ i j x = fgLocalSign V.F₁ V.G₁ i j x := by
  classical
  let Result (V : Stage2BalancedDETData P δ) : Prop :=
    ∃ (V' : Stage2BalancedDETData P δ) (U : Set M),
      ready V' ∧ IsCompact U ∧ U ⊆ C₀ ∧ Disjoint U B ∧
      stage3StrictDiscHits V' α = ∅ ∧
      (∀ i, CoreEditSupported (V.F₁ i).core (V'.F₁ i).core U) ∧
      (∀ i, V'.G₁ i = V.G₁ i) ∧
      (∀ i ∈ fixed, V'.F₁ i = V.F₁ i) ∧
      (∀ i, (V'.diag_dual_pt i).1 = (V.diag_dual_pt i).1) ∧
      (∀ i j, V'.excessMixed i j = V.excessMixed i j) ∧
      ∀ i j, ∀ x ∈ V.excessMixed i j,
        fgLocalSign V'.F₁ V'.G₁ i j x = fgLocalSign V.F₁ V.G₁ i j x
  have hInd : ∀ n : ℕ, ∀ V : Stage2BalancedDETData P δ, ready V →
      (stage3StrictDiscHits V α).Finite → (stage3StrictDiscHits V α).ncard ≤ n →
      Result V := by
    intro n
    induction n with
    | zero =>
      intro W hW hFin hn
      have hEmpty := (Set.ncard_eq_zero hFin).mp (Nat.eq_zero_of_le_zero hn)
      exact ⟨W,∅,hW,isCompact_empty,Set.empty_subset _,(by simp),
        hEmpty,fun i x => Or.inl rfl,fun _ => rfl,fun _ _ => rfl,
        fun _ => rfl,fun _ _ => rfl,fun _ _ _ _ => rfl⟩
    | succ n ih =>
      intro W hW hFin hn
      by_cases hEmpty : stage3StrictDiscHits W α = ∅
      · exact ⟨W,∅,hW,isCompact_empty,Set.empty_subset _,(by simp),
          hEmpty,fun i x => Or.inl rfl,fun _ => rfl,fun _ _ => rfl,
          fun _ => rfl,fun _ _ => rfl,fun _ _ _ _ => rfl⟩
      · obtain ⟨p,hp⟩ := Set.nonempty_iff_ne_empty.mpr hEmpty
        obtain ⟨X,U,hX,hUc,hUs,hUd,hRemove,hEdit,hG,hFix,hDiag,hMixed,hSign⟩ :=
          hStep W hW p hp
        have hFinX := (hFin.diff).subset hRemove
        have hlt := (Set.ncard_le_ncard hRemove hFin.diff).trans_lt
          (Set.ncard_sdiff_singleton_lt_of_mem hp hFin)
        obtain ⟨Y,U',hY,hU'c,hU's,hU'd,hDone,hEdit',hG',hFix',hDiag',hMixed',hSign'⟩ :=
          ih X hX hFinX (by omega)
        refine ⟨Y,U∪U',hY,hUc.union hU'c,Set.union_subset hUs hU's,
          Disjoint.union_left hUd hU'd,hDone,?_,?_,?_,?_,?_,?_⟩
        · intro i
          exact (hEdit i).trans_union_p1a (hEdit' i)
        · intro i
          exact (hG' i).trans (hG i)
        · intro i hi
          exact (hFix' i hi).trans (hFix i hi)
        · intro i
          exact (hDiag' i).trans (hDiag i)
        · intro i j
          exact (hMixed' i j).trans (hMixed i j)
        · intro i j x hx
          exact (hSign' i j x ((hMixed i j).symm ▸ hx)).trans (hSign i j x hx)
  obtain ⟨W,U,hW,hUc,hUs,hUd,hEmpty,hEdit,hG,hFix,hDiag,hMixed,hSign⟩ :=
    hInd _ V hReady hFinite le_rfl
  refine ⟨W,U,hW,hUc,hUs,hUd,?_,hEdit,hG,hFix,hDiag,hMixed,hSign⟩
  intro p hp i x h
  have hh : (p,(i,x)) ∈ stage3StrictDiscHits W α := ⟨hp,h⟩
  rw [hEmpty] at hh
  exact hh

end
#print axioms CoreEditSupported.trans_union_p1a
#print axioms stage3StrictDiscHits_finite_of_sheetHits
#print axioms stage3_finite_stationary_clearing
end Poincare4DModern.Core
