import EmbeddedNormalNeighborhoodConsumers

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
namespace Poincare4D.ActualEmbeddedNormalNeighborhood

/-- The raw contract's contractible core is genuinely nonempty. In
particular no false contractibility instance is installed for the empty set. -/
theorem contractible_core_nonempty (S : Set ℂ) [ContractibleSpace S] : S.Nonempty := by
  obtain ⟨e⟩ := ContractibleSpace.hequiv_unit S
  exact ⟨(e.invFun ()).val,(e.invFun ()).property⟩

/-- The actual empty-product restriction is an open embedding, without any
nonemptiness assumption. CP1 also covers the empty compact core directly. -/
theorem empty_product_open_embedding {X : Type*} [TopologicalSpace X]
    (H : ℂ × ℂ → X) (ρ : ℝ) :
    IsOpenEmbedding (fun p : (∅ : Set ℂ) ×ˢ ball (0 : ℂ) ρ => H p.val) := by
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap
  · apply continuous_iff_continuousAt.mpr
    intro p
    exact False.elim p.property.1
  · intro p q _
    exact False.elim p.property.1
  · intro U _
    have hi : (fun p : (∅ : Set ℂ) ×ˢ ball (0 : ℂ) ρ => H p.val) '' U = ∅ := by
      ext y
      constructor
      · rintro ⟨p,_hp,rfl⟩
        exact False.elim p.property.1
      · intro hy
        exact False.elim hy
    rw [hi]
    exact isOpen_empty

end Poincare4D.ActualEmbeddedNormalNeighborhood
