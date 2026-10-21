import SmoothFiniteTransitivity
import SmoothSphereChart

noncomputable section
set_option autoImplicit false
open Set Function Topology Metric
open scoped Manifold ContDiff
namespace Poincare4D.SmoothDisjointSphereArcs
open CleanSphereArcs

/-- Actual smooth real-line extensions, regular everywhere, obtained from
fresh parallel straight lines by a constructed smooth finite-point move. -/
theorem smooth_planar_network {Idx : Type*} [Fintype Idx]
    (e : Idx ⊕ Idx → Plane) (he : Injective e) :
    ∃ γ : Idx → ℝ → Plane,
      (∀ i, ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,Plane) ∞ (γ i)) ∧
      (∀ i t, Injective (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,Plane) (γ i) t)) ∧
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
  obtain ⟨h,hmap⟩ := smooth_finite_move_fresh a e ha he hfresh
  let δ : Idx → ℝ → Plane := fun i t => (C+t,row i)
  have hδsm : ∀ i, ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,Plane) ∞ (δ i) := by
    intro i
    have hh : ContDiff ℝ ∞ (fun t : ℝ => (C+t,row i)) :=
      (contDiff_const.add contDiff_id).prodMk contDiff_const
    convert! hh.contMDiff using 1
  have hδreg : ∀ i t, Injective (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,Plane) (δ i) t) := by
    intro i t
    have hd : HasDerivAt (δ i) ((1,0) : Plane) t := by
      simpa [δ] using ((hasDerivAt_id t).const_add C).prodMk (hasDerivAt_const t (row i))
    rw [hd.hasFDerivAt.hasMFDerivAt.mfderiv]
    intro s u hsu
    change ℝ at s u
    have hh := congrArg Prod.fst hsu
    change s*1=u*1 at hh
    change (s:ℝ)=u
    simpa using hh
  let γ : Idx → ℝ → Plane := fun i => h ∘ δ i
  refine ⟨γ,?_,?_,?_,?_,?_,?_⟩
  · exact fun i => h.contMDiff.comp (hδsm i)
  · intro i t
    change Injective (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,Plane) (h ∘ δ i) t)
    rw [mfderiv_comp t (h.contMDiff.contMDiffAt.mdifferentiableAt (by norm_num))
      ((hδsm i).contMDiffAt.mdifferentiableAt (by norm_num))]
    exact (planeDiffeomorph_regular h (δ i t)).comp (hδreg i t)
  · intro i s t hst
    have hh : C+s=C+t := congrArg Prod.fst (h.injective hst)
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

end Poincare4D.SmoothDisjointSphereArcs

#print axioms Poincare4D.SmoothDisjointSphereArcs.smooth_planar_network
