import R10FPlacementFamily

/-! Disjointly supported motions extend simultaneously without changing
any other component. -/
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped Manifold ContDiff Classical

namespace Poincare4D.R10F.R42

theorem mapsTo_of_fixes_compl {Y : Type} {f : Y → Y} (hi : Function.Injective f)
    {U : Set Y} (hf : EqOn f id Uᶜ) : MapsTo f U U := by
  intro x hx
  by_contra h
  exact h (hi (hf h).symm ▸ hx)

theorem disjoint_motions {Y ι : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanHalfSpace 4) Y] [Finite ι]
    (U : ι → Set Y) (pair : Pairwise fun i j => Disjoint (U i) (U j))
    (A : ∀ i, Y ≃ₘ⟮𝓡∂ 4,𝓡∂ 4⟯ Y) (hA : ∀ i, EqOn (A i) id (U i)ᶜ) :
    ∃ G : Y ≃ₘ⟮𝓡∂ 4,𝓡∂ 4⟯ Y,
      (∀ i, EqOn G (A i) (U i)) ∧ EqOn G id (⋃ i, U i)ᶜ := by
  letI := Fintype.ofFinite ι
  have h (s : Finset ι) : ∃ G : Y ≃ₘ⟮𝓡∂ 4,𝓡∂ 4⟯ Y,
      (∀ i ∈ s, EqOn G (A i) (U i)) ∧
        EqOn G id {x | ∀ i ∈ s, x ∉ U i} := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨Diffeomorph.refl (𝓡∂ 4) Y ∞, by simp, fun _ _ => rfl⟩
    | @insert a s ha ih =>
      obtain ⟨F,hF,hFfix⟩ := ih
      refine ⟨F.trans (A a), ?_, ?_⟩
      · intro i hi x hx
        change A a (F x) = A i x
        rcases Finset.mem_insert.mp hi with hia | his
        · subst i
          have hfix : F x = x := hFfix (fun j hj hmem =>
            (disjoint_left.mp (pair (show a ≠ j from fun h => ha (h ▸ hj)))) hx hmem)
          rw [hfix]
        · have hia : i ≠ a := fun h => ha (h ▸ his)
          rw [hF i his hx]
          have hix : A i x ∈ U i := mapsTo_of_fixes_compl (A i).injective (hA i) hx
          exact hA a (fun hm => (disjoint_left.mp (pair hia)) hix hm)
      · intro x hx
        change A a (F x) = x
        rw [hFfix (fun i hi => hx i (Finset.mem_insert_of_mem hi))]
        exact hA a (hx a (Finset.mem_insert_self a s))
  obtain ⟨G,hG,hfix⟩ := h Finset.univ
  exact ⟨G, fun i => hG i (Finset.mem_univ i),
    fun x hx => hfix (fun i _ hi => hx (mem_iUnion.mpr ⟨i,hi⟩))⟩

end Poincare4D.R10F.R42
