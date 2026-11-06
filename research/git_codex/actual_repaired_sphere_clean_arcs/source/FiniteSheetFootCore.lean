import FiniteSheetFootLiteral

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualRepairedSphereCleanArcs

open Set Function

private theorem retainedFoot_not_bad {A X ι : Type} (d : A → X) (foot : ι → A)
    (hInjective : Injective foot)
    (hSingle : ∀ k p, d p = d (foot k) → p = foot k)
    {others : Set ι} {k : ι} (hk : k ∉ others) :
    foot k ∉ Prod.fst '' {z : A × A | z.1 ≠ z.2 ∧ d z.1 = d z.2} ∪ foot '' others := by
  rintro (⟨⟨p,q⟩, ⟨hpq,heq⟩, hp⟩ | ⟨l,hl,he⟩)
  · change p = foot k at hp
    subst p
    exact hpq (hSingle k q heq.symm).symm
  · exact hk (hInjective he ▸ hl)

private theorem physical_injOn {P A X : Type} (d : A → X) (α : P → A) (I : Set P)
    (hα : InjOn α I)
    (hAvoid : ∀ t ∈ I, α t ∉ Prod.fst '' {z : A × A | z.1 ≠ z.2 ∧ d z.1 = d z.2}) :
    InjOn (d ∘ α) I := by
  intro s hs t ht h
  apply hα hs ht
  by_contra hst
  exact hAvoid s hs ⟨(α s,α t),⟨hst,h⟩,rfl⟩

theorem actual_finite_sheet_foot : finiteSheetFootTarget := by
  intro A B X ι _ f g E hPhysical hSelfA hSelfB i j hij
  let footA : ι → A := fun k => (E k).val.1
  let footB : ι → B := fun k => (E k).val.2
  let others : Set ι := {k | k ≠ i ∧ k ≠ j}
  have hHit (k : ι) : f (footA k) = g (footB k) := (E k).property
  have hFootA : Injective footA := fun _ _ h => hPhysical (congrArg f h)
  have hFootB : Injective footB := by
    intro k l h
    exact hPhysical ((hHit k).trans ((congrArg g h).trans (hHit l).symm))
  have hSingleA (k : ι) (p : A) (h : f p = f (footA k)) : p = footA k := by
    obtain ⟨l,hl⟩ := E.surjective ⟨(p,footB k),h.trans (hHit k)⟩
    have hv : (E l).val = (p,footB k) := congrArg Subtype.val hl
    have ha : footA l = p := congrArg Prod.fst hv
    have hlk : l = k := hPhysical ((congrArg f ha).trans h)
    exact ha.symm.trans (congrArg footA hlk)
  have hSingleB (k : ι) (p : B) (h : g p = g (footB k)) : p = footB k := by
    obtain ⟨l,hl⟩ := E.surjective ⟨(footA k,p),(hHit k).trans h.symm⟩
    have hv : (E l).val = (footA k,p) := congrArg Subtype.val hl
    have ha := congrArg (Prod.fst : A × B → A) hv
    have hb : footB l = p := congrArg Prod.snd hv
    exact hb.symm.trans (congrArg footB (hFootA ha))
  have hOthers : others.Finite := others.toFinite
  have hi : i ∉ others := fun h => h.1 rfl
  have hj : j ∉ others := fun h => h.2 rfl
  refine ⟨(hSelfA.image Prod.fst).union (hOthers.image footA),
    (hSelfB.image Prod.fst).union (hOthers.image footB),
    retainedFoot_not_bad f footA hFootA hSingleA hi,
    retainedFoot_not_bad f footA hFootA hSingleA hj,
    retainedFoot_not_bad g footB hFootB hSingleB hi,
    retainedFoot_not_bad g footB hFootB hSingleB hj,
    fun h => hij (hFootA h), fun h => hij (hFootB h), ?_⟩
  intro P Q α β I J s0 s1 t0 t1 hs0 hs1 ht0 ht1 hα0 hα1 hβ0 hβ1
    hα hβ hAvoidA hAvoidB
  refine ⟨physical_injOn f α I hα (fun s hs h => hAvoidA s hs (Or.inl h)),
    physical_injOn g β J hβ (fun t ht h => hAvoidB t ht (Or.inl h)), ?_⟩
  intro s hs t ht
  constructor
  · intro h
    obtain ⟨k,hk⟩ := E.surjective ⟨(α s,β t),h⟩
    have hPair : (E k).val = (α s,β t) := congrArg Subtype.val hk
    have ha : (E k).val.1 = α s := congrArg Prod.fst hPair
    have hb : (E k).val.2 = β t := congrArg Prod.snd hPair
    have hChosen : k = i ∨ k = j := by
      by_contra hOther
      exact hAvoidA s hs (Or.inr ⟨k,not_or.mp hOther,ha⟩)
    rcases hChosen with rfl | rfl
    · exact Or.inl ⟨hα hs hs0 (ha.symm.trans hα0.symm), hβ ht ht0 (hb.symm.trans hβ0.symm)⟩
    · exact Or.inr ⟨hα hs hs1 (ha.symm.trans hα1.symm), hβ ht ht1 (hb.symm.trans hβ1.symm)⟩
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact (congrArg f hα0).trans ((E i).property.trans (congrArg g hβ0).symm)
    · exact (congrArg f hα1).trans ((E j).property.trans (congrArg g hβ1).symm)

theorem actual_finite_sheet_foot_literal : finiteSheetFootLiteralTarget :=
  finiteSheetFoot_exact.mp actual_finite_sheet_foot

end Poincare4D.ActualRepairedSphereCleanArcs

#print axioms Poincare4D.ActualRepairedSphereCleanArcs.actual_finite_sheet_foot
#print axioms Poincare4D.ActualRepairedSphereCleanArcs.actual_finite_sheet_foot_literal
