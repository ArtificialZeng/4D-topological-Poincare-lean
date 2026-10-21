import PlanarFinitePointMove

noncomputable section
set_option autoImplicit false
open Set Function Topology Metric
open scoped unitInterval
namespace Poincare4D.SimultaneousSphereArcs
open CleanSphereArcs

/-- A finite parallel segment network, carried by an actually constructed
ambient homeomorphism to arbitrary independently prescribed endpoints. -/
theorem planar_disjoint_network {Idx : Type*} [Fintype Idx]
    (e : Idx ⊕ Idx → Plane) (he : Injective e) :
    ∃ γ : Idx → C(unitInterval,Plane),
      (∀ i, Injective (γ i)) ∧
      (∀ i, γ i 0=e (Sum.inl i)) ∧ (∀ i, γ i 1=e (Sum.inr i)) ∧
      Pairwise (fun i j => Disjoint (range (γ i)) (range (γ j))) := by
  classical
  obtain ⟨B,hB⟩ := (finite_range (fun x => (e x).1)).bddAbove
  let C : ℝ := B+1
  let row : Idx → ℝ := fun i => ((Fintype.equivFin Idx i).val : ℝ)
  have hrow : Injective row := by
    intro i j hij
    apply (Fintype.equivFin Idx).injective
    apply Fin.ext
    dsimp [row] at hij
    exact_mod_cast hij
  let a : Idx ⊕ Idx → Plane := Sum.elim (fun i => (C,row i)) (fun i => (C+1,row i))
  have ha : Injective a := by
    intro x y hxy
    cases x with
    | inl i =>
      cases y with
      | inl j => exact congrArg Sum.inl (hrow (congrArg Prod.snd hxy))
      | inr j =>
        have hh : C=C+1 := congrArg Prod.fst hxy
        linarith
    | inr i =>
      cases y with
      | inl j =>
        have hh : C+1=C := congrArg Prod.fst hxy
        linarith
      | inr j => exact congrArg Sum.inr (hrow (congrArg Prod.snd hxy))
  have hfresh : ∀ x y, a x≠e y := by
    intro x y hxy
    have hy : (e y).1 ≤ B := hB (mem_range_self y)
    have hh := congrArg Prod.fst hxy
    cases x <;> dsimp [a,C] at hh <;> linarith
  obtain ⟨h,hmap⟩ := planar_finite_move_fresh a e ha he hfresh
  let δ : Idx → C(unitInterval,Plane) := fun i =>
    ⟨fun t => (C+(t:ℝ),row i),by fun_prop⟩
  let γ : Idx → C(unitInterval,Plane) := fun i =>
    ⟨fun t => h (δ i t),h.continuous.comp (δ i).continuous⟩
  refine ⟨γ,?_,?_,?_,?_⟩
  · intro i s t hst
    have hh : C+(s:ℝ)=C+(t:ℝ) := congrArg Prod.fst (h.injective hst)
    apply Subtype.ext
    linarith
  · intro i
    simpa [γ,δ,a] using hmap (Sum.inl i)
  · intro i
    simpa [γ,δ,a] using hmap (Sum.inr i)
  · intro i j hij
    apply disjoint_left.mpr
    rintro z ⟨s,hs⟩ ⟨t,ht⟩
    have hh := congrArg Prod.snd (h.injective (hs.trans ht.symm))
    exact hij (hrow hh)

end Poincare4D.SimultaneousSphereArcs

#print axioms Poincare4D.SimultaneousSphereArcs.planar_disjoint_network
