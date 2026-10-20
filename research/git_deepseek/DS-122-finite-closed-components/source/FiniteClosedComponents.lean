import Mathlib.Topology.Connected.LocallyConnected
import ClosedComponentFrontier

noncomputable section

open Set

namespace Poincare4D.FiniteClosedComponents

variable {X : Type*} [TopologicalSpace X] [ConnectedSpace X]

/-- A proper closed subset of a connected space has finitely many intrinsic
connected components provided its ambient frontier has finitely many connected
components and every intrinsic connected component is open.

The proof builds the actual map on connected components induced by the
inclusion `frontier S → S`.  It is well defined by continuity, and it is
surjective because DS121 shows that each intrinsic component of `S` meets the
ambient frontier.  Finiteness of the frontier components then forces
finiteness of the components of `S`. -/
theorem finite_connectedComponents {S : Set X} (hS : IsClosed S)
    (hproper : S ≠ Set.univ) (hopen : ∀ x : S, IsOpen (connectedComponent x))
    [Finite (ConnectedComponents (frontier S))] :
    Finite (ConnectedComponents S) := by
  classical
  have hf_sub : frontier S ⊆ S := by
    simpa [hS.closure_eq] using (frontier_subset_closure (s := S))
  -- The inclusion of the ambient frontier into `S`.
  let i : frontier S → S := fun x => ⟨x.1, hf_sub x.2⟩
  have hi : Continuous i :=
    Continuous.subtype_mk (f := fun x : frontier S => x.1) (p := fun y : X => y ∈ S)
      continuous_subtype_val (fun x => hf_sub x.2)
  -- The induced map on connected components.
  let f : ConnectedComponents (frontier S) → ConnectedComponents S :=
    Quotient.lift (fun x : frontier S => ConnectedComponents.mk (i x)) (by
      intro x y hxy
      change connectedComponent x = connectedComponent y at hxy
      refine ConnectedComponents.coe_eq_coe'.mpr ?_
      have hx : x ∈ connectedComponent y := by
        rw [← hxy]
        exact mem_connectedComponent
      exact hi.image_connectedComponent_subset y ⟨x, hx, rfl⟩)
  have hf_mk : ∀ x : frontier S,
      f (ConnectedComponents.mk x) = ConnectedComponents.mk (i x) := fun x => rfl
  have hsurj : Function.Surjective f := by
    intro q
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe q
    obtain ⟨y, hycomp, hyfront⟩ :=
      Poincare4D.ClosedComponentFrontier.closed_component_meets_frontier hS hproper
        (x := x) (hopen x)
    have hyS : y ∈ S := connectedComponentIn_subset S (x : X) hycomp
    refine ⟨ConnectedComponents.mk ⟨y, hyfront⟩, ?_⟩
    -- The intrinsic component of `x` contains the point underlying the
    -- frontier witness.
    have hmem : (⟨y, hyS⟩ : S) ∈ connectedComponent x := by
      have h := hycomp
      rw [connectedComponentIn_eq_image x.property] at h
      obtain ⟨z, hz, hzy⟩ := h
      have hzy' : (⟨y, hyS⟩ : S) = z := Subtype.ext hzy.symm
      rw [hzy']
      exact hz
    have hi' : i ⟨y, hyfront⟩ = ⟨y, hyS⟩ := Subtype.ext rfl
    rw [hf_mk, hi']
    exact ConnectedComponents.coe_eq_coe'.mpr hmem
  exact Finite.of_surjective f hsurj

end Poincare4D.FiniteClosedComponents

#print axioms Poincare4D.FiniteClosedComponents.finite_connectedComponents
