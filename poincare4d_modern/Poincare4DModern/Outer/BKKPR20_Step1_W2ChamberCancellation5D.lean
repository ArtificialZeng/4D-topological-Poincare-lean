import Poincare4DModern.Outer.BKKPR20_Step1_W2FiniteCancellation5D
import Poincare4DModern.Outer.BKKPR20_Step1_W2SurgeryPlan5D
import Mathlib.Data.Set.Card

/-! Finite elimination in a fixed compact chamber, with support, collar
and surviving critical germ control under finite composition. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Function Filter
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators Classical

private abbrev Euc5 := Euc 5

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ,Euc4)) ∞ P]
  {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
  {δ : ControlRadius}

/-- A compactly supported cancellation (possibly a composite of many):
each surviving critical point is an old one and retains its index and
the germs of both height and field. -/
structure W2CompactCancellation5D
    (S T : BoundedSpreadMorseStructure5D hU D eU δ)
    (K : Set (CappedInterior U)) : Prop where
  compact : IsCompact K
  Wctrl_eq : T.Wctrl = S.Wctrl
  radius_eq : T.r_sm = S.r_sm
  F_out : ∀ w ∉ K, T.F_self w.1 = S.F_self w.1
  X_out : ∀ w ∉ K, T.X_self.toFun w = S.X_self.toFun w
  survives : ∀ w : CappedInterior U,
    IsCriticalPt 5 (T.F_self ∘ Subtype.val) w →
    IsCriticalPt 5 (S.F_self ∘ Subtype.val) w ∧ T.critIdx w = S.critIdx w ∧
    ∃ V : Set (CappedInterior U), IsOpen V ∧ w ∈ V ∧
      ∀ x ∈ V, T.F_self x.1 = S.F_self x.1 ∧ T.X_self.toFun x = S.X_self.toFun x

/-- The empty composition is supported on the empty set. -/
theorem W2CompactCancellation5D.refl
    (S : BoundedSpreadMorseStructure5D hU D eU δ) :
    W2CompactCancellation5D S S (∅ : Set (CappedInterior U)) := by
  refine ⟨isCompact_empty,rfl,rfl,fun _ _ => rfl,fun _ _ => rfl,?_⟩
  intro w hw
  exact ⟨hw,rfl,Set.univ,isOpen_univ,mem_univ w,fun _ _ => ⟨rfl,rfl⟩⟩

/-- Finite composition costs only the union of the two compact supports.
In particular it preserves the original Morse germs of surviving points. -/
theorem W2CompactCancellation5D.trans
    {S T V : BoundedSpreadMorseStructure5D hU D eU δ}
    {K L : Set (CappedInterior U)}
    (h : W2CompactCancellation5D S T K) (h' : W2CompactCancellation5D T V L) :
    W2CompactCancellation5D S V (K ∪ L) := by
  refine ⟨h.compact.union h'.compact,h'.Wctrl_eq.trans h.Wctrl_eq,
    h'.radius_eq.trans h.radius_eq,?_,?_,?_⟩
  · intro w hw
    exact (h'.F_out w (fun hL => hw (Or.inr hL))).trans (h.F_out w (fun hK => hw (Or.inl hK)))
  · intro w hw
    exact (h'.X_out w (fun hL => hw (Or.inr hL))).trans (h.X_out w (fun hK => hw (Or.inl hK)))
  · intro w hw
    obtain ⟨ht,hi',A,hA,hwA,hG'⟩ := h'.survives w hw
    obtain ⟨hs,hi,B,hB,hwB,hG⟩ := h.survives w ht
    exact ⟨hs,hi'.trans hi,A∩B,hA.inter hB,⟨hwA,hwB⟩,
      fun x hx => ⟨(hG' x hx.1).1.trans (hG x hx.2).1,(hG' x hx.1).2.trans (hG x hx.2).2⟩⟩

/-- The original boundary collar shrinks off the compact support. This
is explicit preservation of the old field on the remaining collar. -/
theorem W2CompactCancellation5D.exists_collar
    {S T : BoundedSpreadMorseStructure5D hU D eU δ}
    {K : Set (CappedInterior U)} (h : W2CompactCancellation5D S T K)
    (C : BoundedSpreadBoundaryCollar5D S) :
    ∃ C' : BoundedSpreadBoundaryCollar5D T,
      C'.V₀ ⊆ C.V₀ ∧ C'.V₁ ⊆ C.V₁ ∧
      (∀ w : CappedInterior U, w.1 ∈ C'.V₀ ∪ C'.V₁ → T.X_self.toFun w = S.X_self.toFun w) := by
  let Ks : Unit → Set (CappedInterior U) := fun _ => K
  have hFout : ∀ z : CappedCylinder U,
      (∀ i, z ∉ (Subtype.val : CappedInterior U → CappedCylinder U) '' Ks i) →
      T.F_self z = S.F_self z := by
    intro z hz
    by_cases hzi : z ∈ CappedInterior U
    · exact h.F_out ⟨z,hzi⟩ (fun hh => hz () ⟨⟨z,hzi⟩,hh,rfl⟩)
    · rw [cappedInterior_eq_compl_ends] at hzi
      have hm : z ∈ Set.range (cappedBottom U) ∪ Set.range (cappedTop U) := by
        change ¬ ¬ (z ∈ Set.range (cappedBottom U) ∪ Set.range (cappedTop U)) at hzi
        exact not_not.mp hzi
      rcases hm with ⟨x,rfl⟩ | ⟨u,rfl⟩
      · rw [T.F_self_bot,S.F_self_bot]
      · rw [T.F_self_top,S.F_self_top]
  let C' := boundedSpreadBoundaryCollar5D_of_locallyFinite_compact_interior_edit C T Ks
    (fun _ => h.compact) (locallyFinite_of_finite _) h.radius_eq hFout
  refine ⟨C',inter_subset_left,inter_subset_left,?_⟩
  intro w hw
  apply h.X_out w
  intro hK
  have hz : w.1 ∈ ⋃ i, (Subtype.val : CappedInterior U → CappedCylinder U) '' Ks i :=
    Set.mem_iUnion.mpr ⟨(),⟨w,hK,rfl⟩⟩
  rcases hw with h0 | h1
  · exact h0.2 hz
  · exact h1.2 hz

/-- Forbidden-index critical points in a chamber. The choice of J can be
the singleton index zero (then five by reversal), or both extrema. -/
def W2ChamberBadCriticals5D
    (T : BoundedSpreadMorseStructure5D hU D eU δ)
    (W : Set (CappedInterior U)) (J : Set (Fin 6)) : Set (CappedInterior U) :=
  {w | w ∈ W ∧ IsCriticalPt 5 (T.F_self ∘ Subtype.val) w ∧ T.critIdx w ∈ J}

/-- A compact cancellation never introduces a forbidden critical point. -/
theorem W2CompactCancellation5D.bad_subset
    {S T : BoundedSpreadMorseStructure5D hU D eU δ}
    {K : Set (CappedInterior U)} (h : W2CompactCancellation5D S T K)
    (W : Set (CappedInterior U)) (J : Set (Fin 6)) :
    W2ChamberBadCriticals5D T W J ⊆ W2ChamberBadCriticals5D S W J := by
  rintro w ⟨hw,hcrit,hidx⟩
  obtain ⟨hold,heq,_⟩ := h.survives w hcrit
  exact ⟨hw,hold,heq ▸ hidx⟩

/-- A radial bound gives finiteness for the chamber descent measure. -/
theorem w2_chamberBad_finite
    (S : BoundedSpreadMorseStructure5D hU D eU δ)
    (W : Set (CappedInterior U)) (J : Set (Fin 6)) {B : ℝ}
    (hB : ∀ w ∈ W, S.r_sm w.1 ≤ B) :
    (W2ChamberBadCriticals5D S W J).Finite := by
  exact (S.crit_in_sublevel_finite B).subset (fun w hw => ⟨hw.2.1,hB w hw.1⟩)

/-- Actual finite iteration, not a uniform bound on the number of moves.
If one forbidden point can be cancelled in each reached state inside a fixed
chamber, strict descent of its finite forbidden critical set eliminates all
of them. The final field and height agree with the original outside one
compact subset of that chamber and at every surviving critical germ. -/
theorem w2_cancel_all_in_finite_chamber
    (S : BoundedSpreadMorseStructure5D hU D eU δ)
    (W : Set (CappedInterior U)) (J : Set (Fin 6))
    (hfinite : (W2ChamberBadCriticals5D S W J).Finite)
    (hstep : ∀ (T : BoundedSpreadMorseStructure5D hU D eU δ) (K : Set (CappedInterior U)),
      W2CompactCancellation5D S T K → K ⊆ W →
      ∀ p ∈ W2ChamberBadCriticals5D T W J,
      ∃ (T' : BoundedSpreadMorseStructure5D hU D eU δ) (K' : Set (CappedInterior U)),
        W2CompactCancellation5D T T' K' ∧ K' ⊆ W ∧ ¬ IsCriticalPt 5 (T'.F_self ∘ Subtype.val) p) :
    ∃ (T : BoundedSpreadMorseStructure5D hU D eU δ) (K : Set (CappedInterior U)),
      W2CompactCancellation5D S T K ∧ K ⊆ W ∧ W2ChamberBadCriticals5D T W J = ∅ := by
  classical
  have H : ∀ n : ℕ, ∀ (T : BoundedSpreadMorseStructure5D hU D eU δ) (K : Set (CappedInterior U)),
      W2CompactCancellation5D S T K → K ⊆ W → (W2ChamberBadCriticals5D T W J).ncard = n →
      ∃ (T' : BoundedSpreadMorseStructure5D hU D eU δ) (K' : Set (CappedInterior U)),
        W2CompactCancellation5D S T' K' ∧ K' ⊆ W ∧ W2ChamberBadCriticals5D T' W J = ∅ := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro T K ht hK hcard
      by_cases he : W2ChamberBadCriticals5D T W J = ∅
      · exact ⟨T,K,ht,hK,he⟩
      · obtain ⟨p,hp⟩ := Set.nonempty_iff_ne_empty.mpr he
        obtain ⟨T',K',ht',hK',hnot⟩ := hstep T K ht hK p hp
        have hsub := ht'.bad_subset W J
        have hstrict : W2ChamberBadCriticals5D T' W J ⊂ W2ChamberBadCriticals5D T W J := by
          refine ⟨hsub,?_⟩
          intro hback
          exact hnot (hback hp).2.1
        have hfin := hfinite.subset (ht.bad_subset W J)
        have hlt : (W2ChamberBadCriticals5D T' W J).ncard < n := by
          rw [← hcard]
          exact Set.ncard_lt_ncard hstrict hfin
        exact ih _ hlt T' (K∪K') (ht.trans ht') (Set.union_subset hK hK') rfl
  exact H _ S ∅ (W2CompactCancellation5D.refl S) (Set.empty_subset _) rfl

#print axioms W2CompactCancellation5D.trans
#print axioms W2CompactCancellation5D.exists_collar
#print axioms w2_cancel_all_in_finite_chamber
end Poincare4DModern.Outer
