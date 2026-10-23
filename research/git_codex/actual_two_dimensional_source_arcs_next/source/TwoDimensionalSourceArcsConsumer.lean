import TwoDimensionalSourceArcsMain

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology Function
namespace Poincare4D.ActualTwoDimensionalSourceArcs
open CleanSphereArcs ActualFiniteProtectedSourceNeighborhoods

/-- The fixed source equivalence transports the proved sphere geometry to
original source charts, including CellBoundary 3 via cellBoundary3Sphere.
The resulting actual open P_i are the inputs to the fixed-cleared source
control producer; the whole transported protected set is avoided. -/
theorem protected_source_neighborhoods_of_same_clock
    {ι Y : Type} [Finite ι] [TopologicalSpace Y] [T2Space Y]
    (H : SphereTwo ≃ₜ Y) (γ : ι → ℝ → SphereTwo)
    (hcompact : ∀ i, IsCompact (γ i '' Icc (0:ℝ) 1))
    (hdisj : Pairwise (fun i j => Disjoint (range (γ i)) (range (γ j))))
    (A : Set SphereTwo) (hA : IsCompact A)
    (havoid : ∀ i, Disjoint (γ i '' Icc (0:ℝ) 1) A)
    (b : ι → OpenPartialHomeomorph Y ℂ)
    (hclock : ∀ i t, t ∈ Icc (-1:ℝ) 1 →
      (t:ℂ) ∈ (b i).target ∧ (b i).symm (t:ℂ) = H (γ i ((t+1)/2))) :
    IsClosed (H '' A) ∧
    (∀ i, sourceArc (b i) = H '' (γ i '' Icc (0:ℝ) 1)) ∧
    Pairwise (fun i j => Disjoint (sourceArc (b i)) (sourceArc (b j))) ∧
    (∀ i, Disjoint (sourceArc (b i)) (H '' A)) ∧
    ∃ P : ι → Set Y,
      (∀ i, IsOpen (P i) ∧ sourceArc (b i) ⊆ P i ∧ P i ⊆ (H '' A)ᶜ) ∧
      Pairwise (fun i j => Disjoint (P i) (P j)) := by
  have heq (i : ι) : sourceArc (b i) = H '' (γ i '' Icc (0:ℝ) 1) := by
    rw [sourceArc_eq_arc_of_clock (b i) (H ∘ γ i) (fun t ht => (hclock i t ht).2)]
    exact (image_image H (γ i) _).symm
  have hK (i : ι) : IsCompact (sourceArc (b i)) := by
    rw [heq]
    exact (hcompact i).image H.continuous
  have hKA (i : ι) : sourceArc (b i) ⊆ (H '' A)ᶜ := by
    intro x hx hxa
    rw [heq] at hx
    obtain ⟨u,hu,rfl⟩ := hx
    obtain ⟨v,hv,he⟩ := hxa
    exact disjoint_left.mp (havoid i) hu (H.injective he ▸ hv)
  have hKK : Pairwise (fun i j => Disjoint (sourceArc (b i)) (sourceArc (b j))) := by
    intro i j hij
    apply disjoint_left.mpr
    intro x hxi hxj
    rw [heq] at hxi hxj
    obtain ⟨u,⟨s,_,hs⟩,hu⟩ := hxi
    obtain ⟨v,⟨t,_,ht⟩,hv⟩ := hxj
    have he : u = v := H.injective (hu.trans hv.symm)
    exact disjoint_left.mp (hdisj hij) ⟨s,hs⟩ ⟨t,ht.trans he.symm⟩
  have hclosed : IsClosed (H '' A) := (hA.image H.continuous).isClosed
  obtain ⟨P,hP,hPP⟩ := FiniteCompactNeighborhoods.exists_pairwise_disjoint_open_neighborhoods
    (fun i => sourceArc (b i)) hclosed.isOpen_compl hK hKA hKK
  exact ⟨hclosed,heq,hKK,(fun i => disjoint_left.mpr (fun _ hx ha => hKA i hx ha)),P,hP,hPP⟩

end Poincare4D.ActualTwoDimensionalSourceArcs

#print axioms Poincare4D.ActualTwoDimensionalSourceArcs.protected_source_neighborhoods_of_same_clock
