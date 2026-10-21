import PlanarDisjointNetwork

noncomputable section
set_option autoImplicit false
open Set Function Topology Metric
open scoped unitInterval
namespace Poincare4D.SimultaneousSphereArcs
open CleanSphereArcs

/-- Simultaneous whole-range disjointness on the actual unit two-sphere.
The pole is chosen outside the finite endpoint set; there is no homeomorphism
or disjoint-network certificate in the hypotheses. -/
theorem sphere_disjoint_network {Idx : Type*} [Fintype Idx]
    (e : Idx ⊕ Idx → SphereTwo) (he : Injective e) :
    ∃ γ : Idx → C(unitInterval,SphereTwo),
      (∀ i, Injective (γ i)) ∧
      (∀ i, γ i 0=e (Sum.inl i)) ∧ (∀ i, γ i 1=e (Sum.inr i)) ∧
      Pairwise (fun i j => Disjoint (range (γ i)) (range (γ j))) := by
  classical
  let _ : Infinite SphereTwo := sphereTwo_infinite
  obtain ⟨p,hp⟩ := (finite_range e).exists_notMem
  let e' : Idx ⊕ Idx → ({p}ᶜ : Set SphereTwo) := fun x =>
    ⟨e x,by intro hh; apply hp; exact ⟨x,hh⟩⟩
  let h := puncturedSphereHomeomorph p
  obtain ⟨δ,hinj,hzero,hone,hdisj⟩ := planar_disjoint_network (fun x => h (e' x))
    (h.injective.comp (fun _ _ hh => he (congrArg Subtype.val hh)))
  let γ : Idx → C(unitInterval,SphereTwo) := fun i =>
    ⟨fun t => (h.symm (δ i t)).val,
      continuous_subtype_val.comp (h.symm.continuous.comp (δ i).continuous)⟩
  refine ⟨γ,?_,?_,?_,?_⟩
  · intro i
    exact (Subtype.val_injective.comp h.symm.injective).comp (hinj i)
  · intro i
    have hh := congrArg (fun z => (h.symm z).val) (hzero i)
    simpa [γ] using hh
  · intro i
    have hh := congrArg (fun z => (h.symm z).val) (hone i)
    simpa [γ] using hh
  · intro i j hij
    apply disjoint_left.mpr
    rintro z ⟨s,hs⟩ ⟨t,ht⟩
    have hh := h.symm.injective (Subtype.ext (hs.trans ht.symm))
    exact (disjoint_left.mp (hdisj hij)) (mem_range_self s) ⟨t,hh.symm⟩

theorem simultaneousSphereArcsTarget_holds : simultaneousSphereArcsTarget := by
  intro Idx _ e he
  exact sphere_disjoint_network e he

end Poincare4D.SimultaneousSphereArcs

#print axioms Poincare4D.SimultaneousSphereArcs.simultaneousSphereArcsTarget_holds
