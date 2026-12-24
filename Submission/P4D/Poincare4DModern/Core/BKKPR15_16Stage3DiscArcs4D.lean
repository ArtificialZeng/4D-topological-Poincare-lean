import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3Pairing4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3CrossPairing4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3ModelMoves4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Actual disjoint Whitney endpoints for both sides of every same-family pair. -/

set_option autoImplicit false

noncomputable section
namespace Poincare4DModern.Core

open Set Metric Topology
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}

/-- The tagged endpoint of either of the two arcs of a disc pair. -/
def Stage3WhitneyDoublePointPair.endpoint
    {F : ∀ i, CInfFramedDisc (P.boundary i)}
    (p : Stage3WhitneyDoublePointPair P F) (side s : Bool) : ι × ClosedD2 :=
  if side then (p.firstDisc,p.firstPoint s) else (p.secondDisc,p.secondPoint s)

lemma Stage3CassonGeometricData.disc_partner_unique
    (A : Stage3CassonGeometricData P δ) {p q q' : ι × ClosedD2}
    (hpq : p ≠ q) (hpq' : p ≠ q')
    (h : (A.F p.1).core p.2 = (A.F q.1).core q.2)
    (h' : (A.F p.1).core p.2 = (A.F q'.1).core q'.2) : q = q' := by
  by_contra hne
  exact A.no_triple (Sum.inl p) (Sum.inl q) (Sum.inl q')
    (fun h => hpq (Sum.inl.inj h)) (fun h => hpq' (Sum.inl.inj h))
    (fun h => hne (Sum.inl.inj h)) h h'

/-- Opposite-sign points of intersection or self intersection on the
post-Casson discs are paired, and both sides of the complete family of
Whitney arc endpoints form an injective tagged family. -/
theorem exists_stage3_whitney_pairs_with_injective_endpoints
    (A : Stage3CassonGeometricData P δ) :
    ∃ (κ : Type) (pair : κ → Stage3WhitneyDoublePointPair P A.F),
      (∀ i j (x y : ClosedD2), (i, x) ≠ (j, y) →
        (A.F i).core x = (A.F j).core y →
        ∃ k s,
          (((pair k).firstDisc, (pair k).firstPoint s) = (i, x) ∧
            ((pair k).secondDisc, (pair k).secondPoint s) = (j, y)) ∨
          (((pair k).firstDisc, (pair k).firstPoint s) = (j, y) ∧
            ((pair k).secondDisc, (pair k).secondPoint s) = (i, x))) ∧
      Function.Injective (fun z : κ × Bool × Bool => (pair z.1).endpoint z.2.1 z.2.2) := by
  classical
  obtain ⟨enum, henum⟩ := @exists_injective_nat ι P.countable_index
  let sig (i j : ι) (p : ClosedD2 × ClosedD2) :=
    manifoldTransverseSign4D P.orient (discCoreMap4D (A.F i))
      (discCoreMap4D (A.F j)) p.1.1 p.2.1
  let D (i : ι) : Set (ClosedD2 × ClosedD2) :=
    {p | p.1 ≠ p.2 ∧ (A.F i).core p.1 = (A.F i).core p.2}
  have hhalf (i : ι) :
      ∃ H : Set (ClosedD2 × ClosedD2), H ⊆ D i ∧
        Disjoint H (Prod.swap '' H) ∧ D i = H ∪ Prod.swap '' H ∧
        IsAlgebraicallyBalanced H (sig i i) := by
    refine IsAlgebraicallyBalanced.unordered_of_symmetric (A.FF_self_balanced i)
      (fun p hp => hp.1) (fun p hp => ⟨hp.1.symm, hp.2.symm⟩) ?_
    intro p hp
    change sig i i (p.2, p.1) = sig i i p
    dsimp [sig]
    apply manifoldTransverseSign4D_swap P.orient
    rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]
    exact hp.2
  choose H hHsub hHdisj hHunion hHbal using hhalf
  let C (i j : ι) : Set (ClosedD2 × ClosedD2) :=
    if i = j then H i else if enum i < enum j then
      {p | (A.F i).core p.1 = (A.F j).core p.2}
    else ∅
  have hCbal (i j : ι) : IsAlgebraicallyBalanced (C i j) (sig i j) := by
    by_cases hij : i = j
    · subst j
      simpa [C] using hHbal i
    · by_cases hlt : enum i < enum j
      · simpa [C, hij, hlt, sig] using A.FF_ne_balanced i j hij
      · simpa [C, hij, hlt] using IsAlgebraicallyBalanced.empty (sig i j)
  have hCsub (i j : ι) (p : ClosedD2 × ClosedD2) (hp : p ∈ C i j) :
      (i, p.1) ≠ (j, p.2) ∧ (A.F i).core p.1 = (A.F j).core p.2 := by
    by_cases hij : i = j
    · subst j
      have hp' : p ∈ H i := by simpa [C] using hp
      have h : p ∈ D i := hHsub i hp'
      exact ⟨fun heq => h.1 (congrArg Prod.snd heq), h.2⟩
    · by_cases hlt : enum i < enum j
      · refine ⟨fun heq => hij (congrArg Prod.fst heq), ?_⟩
        simpa [C, hij, hlt] using hp
      · have : p ∈ (∅ : Set (ClosedD2 × ClosedD2)) := by simpa [C, hij, hlt] using hp
        exact this.elim
  let Pos (i j : ι) := {p : ClosedD2 × ClosedD2 // p ∈ C i j ∧ sig i j p = 1}
  let Neg (i j : ι) := {p : ClosedD2 × ClosedD2 // p ∈ C i j ∧ sig i j p = -1}
  let e (i j : ι) : Pos i j ≃ Neg i j := (hCbal i j).2.2.some
  let κ := Σ i : ι, Σ j : ι, Pos i j
  let pt (k : κ) (s : Bool) : ClosedD2 × ClosedD2 :=
    if s then k.2.2.1 else (e k.1 k.2.1 k.2.2).1
  have hpt (k : κ) (s : Bool) : pt k s ∈ C k.1 k.2.1 := by
    cases s
    · simpa [pt] using (e k.1 k.2.1 k.2.2).2.1
    · simpa [pt] using k.2.2.2.1
  have hsign (k : κ) (s : Bool) : sig k.1 k.2.1 (pt k s) = signToInt s := by
    cases s
    · simpa [pt, signToInt] using (e k.1 k.2.1 k.2.2).2.2
    · simpa [pt, signToInt] using k.2.2.2.2
  let pair (k : κ) : Stage3WhitneyDoublePointPair P A.F :=
    { firstDisc := k.1
      secondDisc := k.2.1
      firstPoint := fun s => (pt k s).1
      secondPoint := fun s => (pt k s).2
      distinct := fun s => (hCsub _ _ _ (hpt k s)).1
      same_image := fun s => (hCsub _ _ _ (hpt k s)).2
      signed := hsign k }
  have hhit (i j : ι) (p : ClosedD2 × ClosedD2) (hp : p ∈ C i j) :
      ∃ k : κ, ∃ s : Bool,
        ((pair k).firstDisc, (pair k).firstPoint s) = (i, p.1) ∧
        ((pair k).secondDisc, (pair k).secondPoint s) = (j, p.2) := by
    rcases (hCbal i j).2.1 p hp with hpos | hneg
    · let k : κ := ⟨i, j, ⟨p, hp, hpos⟩⟩
      exact ⟨k, true, rfl, rfl⟩
    · let q : Neg i j := ⟨p, hp, hneg⟩
      let k : κ := ⟨i, j, (e i j).symm q⟩
      refine ⟨k, false, ?_, ?_⟩
      · change (i, ((e i j) ((e i j).symm q)).1.1) = (i, p.1)
        rw [Equiv.apply_symm_apply]
      · change (j, ((e i j) ((e i j).symm q)).1.2) = (j, p.2)
        rw [Equiv.apply_symm_apply]
  have hlabel (k l : κ) (s t : Bool)
      (hi : k.1 = l.1) (hj : k.2.1 = l.2.1) (hp : pt k s = pt l t) :
      (k,s) = (l,t) := by
    rcases k with ⟨i,j,p⟩
    rcases l with ⟨i',j',q⟩
    change i = i' at hi
    change j = j' at hj
    subst i'
    subst j'
    have he : signToInt s = signToInt t := by
      calc
        signToInt s = sig i j (pt ⟨i,j,p⟩ s) := (hsign (⟨i,j,p⟩ : κ) s).symm
        _ = sig i j (pt ⟨i,j,q⟩ t) := congrArg (sig i j) hp
        _ = signToInt t := hsign (⟨i,j,q⟩ : κ) t
    have hst : s = t := by
      cases s <;> cases t <;> simp [signToInt] at he ⊢
    subst t
    cases s
    · change (e i j p).1 = (e i j q).1 at hp
      have hpq : p = q := (e i j).injective (Subtype.ext hp)
      subst q
      rfl
    · change p.1 = q.1 at hp
      have hpq : p = q := Subtype.ext hp
      subst q
      rfl
  have hnrev (i j : ι) (p : ClosedD2 × ClosedD2) (hp : p ∈ C i j) :
      Prod.swap p ∉ C j i := by
    by_cases hij : i = j
    · subst j
      have hp' : p ∈ H i := by simpa [C] using hp
      intro h
      have h' : Prod.swap p ∈ H i := by simpa [C] using h
      exact Set.disjoint_left.mp (hHdisj i) h' ⟨p,hp',rfl⟩
    · have hlt : enum i < enum j := by
        by_contra hlt
        simpa [C,hij,hlt] using hp
      simp [C,show j ≠ i from fun h => hij h.symm,not_lt_of_gt hlt]
  have hsides (k l : κ) (s t : Bool)
      (h : ((k.1,(pt k s).1) : ι × ClosedD2) = (l.1,(pt l t).1)) :
      (k,s) = (l,t) := by
    have hk := hCsub _ _ _ (hpt k s)
    have hl := hCsub _ _ _ (hpt l t)
    have ho : ((k.2.1,(pt k s).2) : ι × ClosedD2) = (l.2.1,(pt l t).2) :=
      A.disc_partner_unique hk.1 (h.symm ▸ hl.1) hk.2 (h.symm ▸ hl.2)
    exact hlabel k l s t (congrArg Prod.fst h) (congrArg Prod.fst ho)
      (Prod.ext (congrArg (fun a : ι × ClosedD2 => a.2) h) (congrArg (fun a : ι × ClosedD2 => a.2) ho))
  have hsides' (k l : κ) (s t : Bool)
      (h : ((k.2.1,(pt k s).2) : ι × ClosedD2) = (l.2.1,(pt l t).2)) :
      (k,s) = (l,t) := by
    have hk := hCsub _ _ _ (hpt k s)
    have hl := hCsub _ _ _ (hpt l t)
    have ho : ((k.1,(pt k s).1) : ι × ClosedD2) = (l.1,(pt l t).1) :=
      A.disc_partner_unique hk.1.symm (h.symm ▸ hl.1.symm) hk.2.symm (h.symm ▸ hl.2.symm)
    exact hlabel k l s t (congrArg Prod.fst ho) (congrArg Prod.fst h)
      (Prod.ext (congrArg (fun a : ι × ClosedD2 => a.2) ho) (congrArg (fun a : ι × ClosedD2 => a.2) h))
  have hcross (k l : κ) (s t : Bool)
      (h : ((k.1,(pt k s).1) : ι × ClosedD2) = (l.2.1,(pt l t).2)) : False := by
    have hk := hCsub _ _ _ (hpt k s)
    have hl := hCsub _ _ _ (hpt l t)
    have ho : ((k.2.1,(pt k s).2) : ι × ClosedD2) = (l.1,(pt l t).1) :=
      A.disc_partner_unique hk.1 (h.symm ▸ hl.1.symm) hk.2 (h.symm ▸ hl.2.symm)
    have hi : k.1 = l.2.1 := congrArg Prod.fst h
    have hj : k.2.1 = l.1 := congrArg Prod.fst ho
    have hp : Prod.swap (pt k s) = pt l t :=
      Prod.ext (congrArg (fun a : ι × ClosedD2 => a.2) ho) (congrArg (fun a : ι × ClosedD2 => a.2) h)
    have hm : ∀ (i j : ι) (p : ClosedD2 × ClosedD2), i = l.1 → j = l.2.1 →
        p = pt l t → p ∈ C i j := by
      intro i j p hi hj hp
      rw [hi,hj,hp]
      exact hpt l t
    exact hnrev _ _ _ (hpt k s) (hm _ _ _ hj hi hp)
  refine ⟨κ, pair, ?_, ?_⟩
  · intro i j x y hne heq
    by_cases hij : i = j
    · subst j
      have hxy : x ≠ y := fun h => hne (by rw [h])
      have hmem : (x, y) ∈ D i := ⟨hxy, heq⟩
      rw [hHunion i] at hmem
      rcases hmem with hH | ⟨p, hp, hp_eq⟩
      · have hp : (x, y) ∈ C i i := by simpa [C] using hH
        obtain ⟨k, s, h1, h2⟩ := hhit i i (x, y) hp
        exact ⟨k, s, Or.inl ⟨h1, h2⟩⟩
      · have hp' : p ∈ C i i := by simpa [C] using hp
        obtain ⟨k, s, h1, h2⟩ := hhit i i p hp'
        have hx : p.2 = x := congrArg Prod.fst hp_eq
        have hy : p.1 = y := congrArg Prod.snd hp_eq
        exact ⟨k, s, Or.inr ⟨by simpa [hy] using h1, by simpa [hx] using h2⟩⟩
    · have henum_ne : enum i ≠ enum j := fun h => hij (henum h)
      rcases lt_or_gt_of_ne henum_ne with hlt | hgt
      · have hp : (x, y) ∈ C i j := by simpa [C, hij, hlt] using heq
        obtain ⟨k, s, h1, h2⟩ := hhit i j (x, y) hp
        exact ⟨k, s, Or.inl ⟨h1, h2⟩⟩
      · have hp : (y, x) ∈ C j i := by simpa [C, (show j ≠ i from fun h => hij h.symm), hgt] using heq.symm
        obtain ⟨k, s, h1, h2⟩ := hhit j i (y, x) hp
        exact ⟨k, s, Or.inr ⟨h1, h2⟩⟩
  · rintro ⟨k,b,s⟩ ⟨l,c,t⟩ h
    cases b <;> cases c
    · have hh := hsides' k l s t h
      exact Prod.ext (congrArg (fun a : κ × Bool => a.1) hh) (Prod.ext rfl (congrArg (fun a : κ × Bool => a.2) hh))
    · exact False.elim (hcross l k t s h.symm)
    · exact False.elim (hcross k l s t h)
    · have hh := hsides k l s t h
      exact Prod.ext (congrArg (fun a : κ × Bool => a.1) hh) (Prod.ext rfl (congrArg (fun a : κ × Bool => a.2) hh))

#print axioms exists_stage3_whitney_pairs_with_injective_endpoints
end Poincare4DModern.Core
