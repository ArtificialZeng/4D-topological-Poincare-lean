import SimultaneousSphereNetwork

noncomputable section
set_option autoImplicit false
open Set Function Topology Metric
open scoped unitInterval
namespace Poincare4D.SimultaneousSphereArcs
open CleanSphereArcs ActualWhitneyCircle

/-- In a disjoint network an endpoint can be hit only on its own arc,
at the corresponding endpoint parameter. -/
theorem network_hit_endpoint {Idx X : Type*} [TopologicalSpace X]
    (e : Idx ⊕ Idx → X) (γ : Idx → C(unitInterval,X))
    (hinj : ∀ i, Injective (γ i))
    (hzero : ∀ i, γ i 0=e (Sum.inl i)) (hone : ∀ i, γ i 1=e (Sum.inr i))
    (hdisj : Pairwise (fun i j => Disjoint (range (γ i)) (range (γ j))))
    (i : Idx) (t : unitInterval) (z : Idx ⊕ Idx) (hh : γ i t=e z) :
    (z=Sum.inl i ∧ t=0) ∨ (z=Sum.inr i ∧ t=1) := by
  classical
  cases z with
  | inl j =>
    by_cases hij : i=j
    · subst j
      exact Or.inl ⟨rfl,hinj i (hh.trans (hzero i).symm)⟩
    · exact False.elim ((disjoint_left.mp (hdisj hij)) (mem_range_self t)
        ⟨0,(hzero j).trans hh.symm⟩)
  | inr j =>
    by_cases hij : i=j
    · subst j
      exact Or.inr ⟨rfl,hinj i (hh.trans (hone i).symm)⟩
    · exact False.elim ((disjoint_left.mp (hdisj hij)) (mem_range_self t)
        ⟨1,(hone j).trans hh.symm⟩)

/-- A simultaneous network on the ORIGINAL embedded sphere image. -/
theorem original_sheet_network {Idx V : Type*} [Fintype Idx] [TopologicalSpace V]
    (f : C(SphereTwo,V)) (hf : Injective f)
    (e : Idx ⊕ Idx → V) (he : Injective e) (hx : ∀ z, e z∈range f) :
    ∃ α : Idx → C(unitInterval,V),
      (∀ i, Injective (α i)) ∧
      (∀ i, α i 0=e (Sum.inl i)) ∧ (∀ i, α i 1=e (Sum.inr i)) ∧
      (∀ i t, α i t∈range f) ∧
      Pairwise (fun i j => Disjoint (range (α i)) (range (α j))) := by
  classical
  let a : Idx ⊕ Idx → SphereTwo := fun z => (hx z).choose
  have ha : ∀ z, f (a z)=e z := fun z => (hx z).choose_spec
  have hai : Injective a := by
    intro z w hzw
    apply he
    exact (ha z).symm.trans ((congrArg f hzw).trans (ha w))
  obtain ⟨δ,hinj,hzero,hone,hdisj⟩ := sphere_disjoint_network a hai
  let α : Idx → C(unitInterval,V) := fun i => f.comp (δ i)
  refine ⟨α,(fun i => hf.comp (hinj i)),?_,?_,?_,?_⟩
  · intro i
    change f (δ i 0)=e (Sum.inl i)
    rw [hzero,ha]
  · intro i
    change f (δ i 1)=e (Sum.inr i)
    rw [hone,ha]
  · exact fun i t => ⟨δ i t,rfl⟩
  · intro i j hij
    apply disjoint_left.mpr
    rintro x ⟨s,hs⟩ ⟨t,ht⟩
    have hh := hf (hs.trans ht.symm)
    exact (disjoint_left.mp (hdisj hij)) (mem_range_self s) ⟨t,hh.symm⟩

end Poincare4D.SimultaneousSphereArcs
