import Mathlib.Topology.LocallyFinite

noncomputable section
set_option autoImplicit false
open Set Filter Function
open scoped Topology

namespace Poincare4D.ActualLocallyFiniteMorsePerturbation

variable {ι X Y : Type*} [TopologicalSpace X]

/-- The actual global function chooses the unique active patch, and otherwise the original. -/
def patchFunction (f : X→Y) (piece : ι→X→Y) (K : ι→Set X) (x : X) : Y := by
  classical
  exact if h : ∃i,x∈K i then piece (Classical.choose h) x else f x

omit [TopologicalSpace X] in
theorem patchFunction_of_mem (f : X→Y) (piece : ι→X→Y) (K : ι→Set X)
    (hdis : Pairwise (fun i j=>Disjoint (K i) (K j))) {i : ι} {x : X} (hx : x∈K i) :
    patchFunction f piece K x=piece i x := by
  classical
  unfold patchFunction
  split_ifs with h
  · have hi : Classical.choose h=i := by
      by_contra hne
      exact disjoint_left.mp (hdis hne) (Classical.choose_spec h) hx
    rw [hi]
  · exact (h ⟨i,hx⟩).elim

omit [TopologicalSpace X] in
theorem patchFunction_of_not_mem (f : X→Y) (piece : ι→X→Y) (K : ι→Set X)
    {x : X} (hx : ∀i,x∉K i) : patchFunction f piece K x=f x := by
  classical
  unfold patchFunction
  exact dite_eq_right (fun h=>hx (Classical.choose h) (Classical.choose_spec h))

theorem patchFunction_eventuallyEq_piece (f : X→Y) (piece : ι→X→Y) (K : ι→Set X)
    (hLF : LocallyFinite K) (hclosed : ∀i,IsClosed (K i))
    (hdis : Pairwise (fun i j=>Disjoint (K i) (K j)))
    (heq : ∀i,EqOn (piece i) f (K i)ᶜ)
    {i : ι} {x : X} (hx : x∈K i) :
    patchFunction f piece K =ᶠ[𝓝 x] piece i := by
  filter_upwards [hLF.eventually_subset hclosed x] with y hy
  by_cases hiy : y∈K i
  · exact patchFunction_of_mem f piece K hdis hiy
  · have hout : ∀j,y∉K j := by
      intro j hyj
      have hxj : x∈K j := hy hyj
      have hji : j=i := by
        by_contra hne
        exact disjoint_left.mp (hdis hne) hxj hx
      exact hiy (hji ▸ hyj)
    exact (patchFunction_of_not_mem f piece K hout).trans (heq i hiy).symm

theorem patchFunction_eventuallyEq_original (f : X→Y) (piece : ι→X→Y) (K : ι→Set X)
    (hLF : LocallyFinite K) (hclosed : ∀i,IsClosed (K i))
    {x : X} (hx : ∀i,x∉K i) : patchFunction f piece K =ᶠ[𝓝 x] f := by
  filter_upwards [hLF.eventually_subset hclosed x] with y hy
  exact patchFunction_of_not_mem f piece K (fun i hiy=>hx i (hy hiy))

theorem patchFunction_local_germ (f : X→Y) (piece : ι→X→Y) (K : ι→Set X)
    (hLF : LocallyFinite K) (hclosed : ∀i,IsClosed (K i))
    (hdis : Pairwise (fun i j=>Disjoint (K i) (K j)))
    (heq : ∀i,EqOn (piece i) f (K i)ᶜ) (x : X) :
    (∃i,patchFunction f piece K =ᶠ[𝓝 x] piece i) ∨
      patchFunction f piece K =ᶠ[𝓝 x] f := by
  classical
  by_cases hx : ∃i,x∈K i
  · obtain ⟨i,hi⟩ := hx
    exact Or.inl ⟨i,patchFunction_eventuallyEq_piece f piece K hLF hclosed hdis heq hi⟩
  · exact Or.inr (patchFunction_eventuallyEq_original f piece K hLF hclosed
      (fun i hi=>hx ⟨i,hi⟩))

theorem supportUnion_closed (K : ι→Set X) (hLF : LocallyFinite K)
    (hclosed : ∀i,IsClosed (K i)) : IsClosed (⋃i,K i) := hLF.isClosed_iUnion hclosed

end Poincare4D.ActualLocallyFiniteMorsePerturbation
