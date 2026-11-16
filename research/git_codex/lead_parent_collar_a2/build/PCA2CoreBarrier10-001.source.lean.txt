import PCA2CoreReduce10

noncomputable section
set_option autoImplicit false
open Set Topology
namespace Poincare4D.ParentCollarLead.PCA2

/-- A core point approached by noncore images cannot hit an open annular image,
provided injectivity has already been proved off the core. This does not assume
injectivity at the core or a global embedding. -/
theorem core_ne_open_annular_image {X Y : Type*} [TopologicalSpace Y]
    (f : X → Y) (A S C : Set X) (hS : S ⊆ A) (hC : C ⊆ A)
    (hd : Disjoint S C) (hi : InjOn f A) (ho : IsOpen (f '' S))
    (x y : X) (hx : f x ∈ closure (f '' C)) (hy : y ∈ S) : f x ≠ f y := by
  have him : Disjoint (f '' S) (f '' C) := by
    rw [disjoint_left]
    rintro _ ⟨s,hs,rfl⟩ ⟨c,hc,he⟩
    exact (disjoint_left.mp hd) hs ((hi (hC hc) (hS hs) he) ▸ hc)
  intro he
  exact (disjoint_left.mp (him.closure_right ho)) ⟨y,hy,he.symm⟩ hx

end Poincare4D.ParentCollarLead.PCA2
