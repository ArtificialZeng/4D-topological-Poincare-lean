import H1I2FiniteComponents
import Mathlib.Topology.Connected.LocallyPathConnected
noncomputable section
open Set Function Topology TopologicalSpace
namespace Poincare4D.H1.Handle.H1I2
universe u
/-- A closed locally path-connected subset of a connected space has finitely
many components if its frontier is contained in a compact set. -/
theorem finite_components_compact_frontier {Z : Type u} [TopologicalSpace Z]
    [ConnectedSpace Z] (S : Set Z) [LocallyPathConnectedSpace S]
    (hS : IsClosed S) (K : Set Z) (hK : IsCompact K) (hFr : frontier S ⊆ K) :
    ∃ t : Finset S, ∀ x : S, ∃ y ∈ t, connectedComponent x = connectedComponent y := by
  classical
  let B : Set S := Subtype.val ⁻¹' K
  have hB : IsCompact B := by
    apply Subtype.isCompact_iff.mpr
    have he : (Subtype.val : S → Z) '' B = K ∩ S := by
      ext z
      constructor
      · rintro ⟨w,hw,rfl⟩; exact ⟨hw,w.property⟩
      · rintro ⟨hzK,hzS⟩; exact ⟨⟨z,hzS⟩,hzK,rfl⟩
    rw [he]
    exact hK.inter_right hS
  obtain ⟨t,ht⟩ := finite_components_meeting_compact hB
  by_cases hne : Nonempty S
  · let a : S := Classical.choice hne
    refine ⟨insert a t,?_⟩
    intro x
    by_cases hreach : ∃ u : S, u ∈ B ∧ connectedComponent x = connectedComponent u
    · obtain ⟨u,hu,hxu⟩ := hreach
      obtain ⟨y,hy,huy⟩ := ht u hu
      exact ⟨y,Finset.mem_insert_of_mem hy,hxu.trans huy⟩
    · have hnoFr : ∀ u ∈ connectedComponent x, u.val ∉ frontier S := by
        intro u hu huf
        exact hreach ⟨u,hFr huf,connectedComponent_eq hu⟩
      let C : Set Z := Subtype.val '' connectedComponent x
      have hCc : IsClosed C := hS.isClosedMap_subtype_val _ isClosed_connectedComponent
      obtain ⟨V,hV,hVe⟩ := isOpen_induced_iff.mp
        (isOpen_connectedComponent : IsOpen (connectedComponent x))
      have he : C = interior S ∩ V := by
        ext z
        constructor
        · rintro ⟨u,hu,rfl⟩
          have huint : u.val ∈ interior S := by
            by_contra hnot
            exact hnoFr u hu ⟨subset_closure u.property,hnot⟩
          refine ⟨huint,?_⟩
          have hpre : u ∈ (Subtype.val : S → Z) ⁻¹' V := by rw [hVe]; exact hu
          exact hpre
        · rintro ⟨hzS,hzV⟩
          refine ⟨⟨z,interior_subset hzS⟩,?_,rfl⟩
          rw [← hVe]
          exact hzV
      have hCo : IsOpen C := by rw [he]; exact isOpen_interior.inter hV
      have hCu : C = univ := IsClopen.eq_univ ⟨hCc,hCo⟩ ⟨x.val,x,mem_connectedComponent,rfl⟩
      have haC : a.val ∈ C := by rw [hCu]; trivial
      obtain ⟨u,hu,hua⟩ := haC
      have hUa : u = a := Subtype.ext hua
      subst u
      exact ⟨a,Finset.mem_insert_self _ _,connectedComponent_eq hu⟩
  · exact ⟨∅,fun x => False.elim (hne ⟨x⟩)⟩
end Poincare4D.H1.Handle.H1I2
