import A9XFiniteMatching

noncomputable section
set_option autoImplicit false
open scoped BigOperators
namespace Poincare4D.A9X
open Thm51Rows34 Thm51Rows34.R2 Row4Design
open FiniteBranchingPlumbingTower (LevelTree PortIndex)

private theorem reservePoint {I L : Type*} [Fintype I] [DecidableEq I] [One L]
    [DecidableEq L] (s : I → ℤ) (label : I → L) (d : Prop) [Decidable d]
    (hs : ∀ i, s i = 1 ∨ s i = -1)
    (h : ∀ g, ∑ i ∈ Finset.univ.filter (fun i => label i = g), s i =
      if d ∧ g = 1 then 1 else 0) :
    ∃ point : Option I, (point.isSome ↔ d) ∧ (∀ i, point = some i → label i = 1 ∧ s i = 1) ∧
      ∀ g, ∑ i ∈ (Finset.univ.filter (fun i => point ≠ some i)).filter
        (fun i => label i = g), s i = 0 := by
  by_cases hd : d
  · have hsum : ∑ i ∈ Finset.univ.filter (fun i => label i = 1), s i = 1 := by simpa [hd] using h 1
    have hex : ∃ i, label i = 1 ∧ s i = 1 := by
      by_contra! hn
      have hnon : ∑ i ∈ Finset.univ.filter (fun i => label i = 1), s i ≤ 0 := by
        apply Finset.sum_nonpos
        intro i hi
        have hl := (Finset.mem_filter.mp hi).2
        rw [(hs i).resolve_left (hn i hl)]
        norm_num
      linarith
    obtain ⟨p,hpL,hpS⟩ := hex
    refine ⟨some p, by simp [hd], ?_, ?_⟩
    · rintro i hi
      have he := Option.some.inj hi
      subst i
      exact ⟨hpL,hpS⟩
    · intro g
      let W := Finset.univ.filter (fun i => label i = g)
      have he : (Finset.univ.filter (fun i => some p ≠ some i)).filter
          (fun i => label i = g) = W.erase p := by
        ext i
        simp only [W,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_erase]
        constructor
        · exact fun ⟨h,hl⟩ => ⟨fun he => h (congrArg some he.symm),hl⟩
        · exact fun ⟨h,hl⟩ => ⟨fun he => h (Option.some.inj he).symm,hl⟩
      rw [he]
      by_cases hg : g = 1
      · subst g
        have hm : p ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hpL⟩
        have hdel := Finset.sum_erase_add _ s hm
        change ∑ i ∈ W.erase p, s i = 0
        rw [hpS,hsum] at hdel
        linarith
      · have hn : p ∉ W := fun hm => hg (((Finset.mem_filter.mp hm).2).symm.trans hpL)
        rw [Finset.erase_eq_of_notMem hn]
        simpa [W,hd,hg] using h g
  · refine ⟨none,by simp [hd],by simp,?_⟩
    intro g
    simpa [hd] using h g

/-- The algebraic coefficient condition produces Whitney partners for the same
finite incidence enumeration and the same path-derived labels. -/
theorem whitney_of_pairing {X A B : Type*} [TopologicalSpace X] [TopologicalSpace A] [TopologicalSpace B]
    {M : IntersectionAmbient X} {f : C(A,X)} {g : C(B,X)}
    {F : ImmersedSurface M f} {G : ImmersedSurface M g} (P : FiniteIntersections F G)
    {base : X} (W : BasedSurface f base) (V : BasedSurface g base) (d : Prop) [Decidable d]
    (h : groupRingPairing P W V = if d then 1 else 0) :
    ∃ point : Option (Fin P.count), (point.isSome ↔ d) ∧ Nonempty (WhitneyPaired P W V point) := by
  classical
  let s (i : Fin P.count) := intersectionSign F G (P.first i) (P.second i)
  let label (i : Fin P.count) := intersectionLabel W V (P.first i) (P.second i) (P.transverse i).incidence
  have hs (i : Fin P.count) : s i = 1 ∨ s i = -1 := by
    unfold s intersectionSign
    split_ifs <;> simp
  have hc (γ : FundamentalGroup X base) :
      ∑ i ∈ Finset.univ.filter (fun i => label i = γ), s i = if d ∧ γ = 1 then 1 else 0 := by
    have hx := congrArg (fun a : MonoidAlgebra ℤ (FundamentalGroup X base) => MonoidAlgebra.coeff a γ) h
    rw [Finset.sum_filter]
    by_cases hd : d <;>
      simpa [groupRingPairing, s, label, hd, MonoidAlgebra.one_def, Finsupp.single_apply, eq_comm] using hx
  obtain ⟨point,hpoint,hm,hrest⟩ := reservePoint s label d hs hc
  let K := Finset.univ.filter (fun i => point ≠ some i)
  obtain ⟨partner,hinv,hfixed,hlabel,hsign⟩ := balancedMatching s label K hs hrest
  refine ⟨point,hpoint,⟨{
    partner := partner
    involutive := hinv
    fixed := ?_
    point_label := fun i hi => (hm i hi).1
    point_sign := fun i hi => (hm i hi).2
    label_eq := hlabel
    sign_neg := fun i hi => hsign i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)
  }⟩⟩
  intro i
  simpa [K] using hfixed i

/-- Revision 2's algebraic-dual output yields the frozen Row 4 Whitney record. -/
def whitneyDualOfOutput {Q : LevelTree}
    {R : Row3Output (SpinesR3Assembly.finiteSpines Q 2)} {E : Row3Geometry Q}
    (F : Row3AlgebraicDualOutput R E) : Row3WhitneyDual R E := by
  classical
  have h (a b : PortIndex Q 1) :=
    whitney_of_pairing (F.intersections a b) (F.based a) (E.core_based b) (a = b) (F.pairing a b)
  exact {
    sphere := F.sphere
    from_compression := F.from_compression
    immersion := F.immersion
    regular := F.regular
    based := F.based
    intersections := F.intersections
    point := fun a b => Classical.choose (h a b)
    point_isSome := fun a b => (Classical.choose_spec (h a b)).1
    paired := fun a b => Classical.choice (Classical.choose_spec (h a b)).2 }

end Poincare4D.A9X
