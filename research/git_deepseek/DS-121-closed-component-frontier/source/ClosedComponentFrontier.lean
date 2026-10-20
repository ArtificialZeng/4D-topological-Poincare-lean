import Mathlib.Topology.Connected.LocallyConnected

noncomputable section

open Set

namespace Poincare4D.ClosedComponentFrontier

variable {X : Type*} [TopologicalSpace X] [ConnectedSpace X]

/-- In a connected ambient space, a proper closed subset `S` cannot have an
intrinsic connected component which is open in `S` and avoids the ambient
frontier `frontier S`.

The proof uses only the intrinsic openness of the particular component of `x`.
If that component `C` missed `frontier S`, then `C ⊆ interior S`; writing the
intrinsic component as the trace `S ∩ V` of an ambient open set `V`, this makes
`C = V ∩ interior S` ambient open.  It is also ambient closed because `S` is
closed.  Hence `C` is an ambient clopen nonempty set, so `C = univ` by
connectedness, contradicting `C ⊆ S` and `S ≠ univ`. -/
theorem closed_component_meets_frontier {S : Set X} (hS : IsClosed S)
    (hproper : S ≠ Set.univ) {x : S} (hlocal : IsOpen (connectedComponent x)) :
    ((connectedComponentIn S (x : X)) ∩ frontier S).Nonempty := by
  classical
  by_contra hmeet
  set C : Set X := connectedComponentIn S (x : X) with hCdef
  have hdisj : C ∩ frontier S = ∅ := by
    rw [hCdef]
    exact Set.not_nonempty_iff_eq_empty.mp hmeet
  have hCsub : C ⊆ S := by
    rw [hCdef]
    exact connectedComponentIn_subset S (x : X)
  have hCint : C ⊆ interior S := by
    rw [← self_sdiff_frontier]
    intro y hy
    refine ⟨hCsub hy, ?_⟩
    intro hyf
    have hmem : y ∈ C ∩ frontier S := ⟨hy, hyf⟩
    rw [hdisj] at hmem
    exact hmem
  -- The intrinsic component is the trace on `S` of an ambient open set.
  have hlocal' : ∃ V : Set X, IsOpen V ∧ Subtype.val ⁻¹' V = connectedComponent x := by
    rwa [isOpen_induced_iff] at hlocal
  obtain ⟨V, hVopen, hVpre⟩ := hlocal'
  have hCeq : C = S ∩ V := by
    rw [hCdef, connectedComponentIn_eq_image x.property, ← hVpre, Subtype.image_preimage_val]
  have hCeq' : C = V ∩ interior S := by
    rw [hCeq]
    ext y
    constructor
    · rintro ⟨hyS, hyV⟩
      refine ⟨hyV, ?_⟩
      apply hCint
      rw [hCeq]
      exact ⟨hyS, hyV⟩
    · rintro ⟨hyV, hyInt⟩
      exact ⟨interior_subset hyInt, hyV⟩
  have hCclosed : IsClosed C := by
    rw [hCdef, connectedComponentIn_eq_image x.property]
    exact hS.isClosedMap_subtype_val _ isClosed_connectedComponent
  have hCopen : IsOpen C := by
    rw [hCeq']
    exact hVopen.inter isOpen_interior
  have hxmem : (x : X) ∈ C := by
    rw [hCdef, connectedComponentIn_eq_image x.property]
    exact ⟨x, mem_connectedComponent, rfl⟩
  have hCuniv : C = Set.univ :=
    IsClopen.eq_univ ⟨hCclosed, hCopen⟩ ⟨x, hxmem⟩
  exact hproper (eq_univ_of_univ_subset (hCuniv ▸ hCsub))

end Poincare4D.ClosedComponentFrontier
