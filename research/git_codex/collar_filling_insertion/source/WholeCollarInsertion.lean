import GenericDiskInsertion
import LensBoundaryFacts

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff unitInterval
namespace Poincare4D.CollarFillingInsertion
open WholeWhitneyCollar WhiskeredWhitney ActualWhitneyCircle
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- Insert the HONEST supplied whole collar into the SAME original disk.
The new filling is continuous and has the exact old two edges, and equals
the given smooth collar on an actual ambient-plane open complete-frontier germ. -/
theorem wholeCollarInsertionTarget_holds : wholeCollarInsertionTarget := by
  intro X _ _ _ _ r s O T Q S a b A C D hD
  obtain ⟨E,hE,he⟩ := comparison_with_square
  have hleft (t : unitInterval) : D (E (lensDiam t))=A.arcs.leftExtension t := by
    obtain ⟨w,hw,ht,hs⟩ := hE.1 t
    rw [hw,hD]
    change (if 0≤w.val.im then A.arcs.pair.left (circleTime w)
      else A.arcs.pair.right (circleTime w))=A.arcs.leftExtension t
    rw [ite_eq_left hs,ht]
    exact A.arcs.left_agrees t
  have hright (t : unitInterval) : D (E (lensUpper t))=A.arcs.rightExtension t := by
    obtain ⟨w,hw,ht,hs⟩ := hE.2 t
    rw [hw,hD,circleMap_lower A.arcs.pair w hs,ht]
    exact A.arcs.right_agrees t
  let U : Set ClosedDisk := {z | (E.symm z).val∈C.neighborhood}
  let K : ClosedDisk → X := fun z => C.map (E.symm z).val
  have hU : IsOpen U := C.open_neighborhood.preimage
    (continuous_subtype_val.comp E.symm.continuous)
  have hK : ContinuousOn K U := C.smooth.continuousOn.comp
    (continuous_subtype_val.comp E.symm.continuous).continuousOn (fun _ hz => hz)
  have hboundary : ∀ z : ClosedDisk, ‖z.val‖=1 → z∈U := by
    intro z hz
    exact C.frontier_in (comparison_boundary_inverse E he z hz)
  have hagree : ∀ z : ClosedDisk, ‖z.val‖=1 → K z=D z := by
    intro z hz
    obtain ⟨t,ht | ht⟩ := frontier_lens_edges (comparison_boundary_inverse E he z hz)
    · have hinv : E.symm z=lensDiam t := Subtype.ext ht
      have hpoint : z=E (lensDiam t) := by rw [←hinv,E.apply_symm_apply]
      change C.map (E.symm z).val=D z
      rw [hinv,hpoint]
      exact (C.left t t.property).trans (hleft t).symm
    · have hinv : E.symm z=lensUpper t := Subtype.ext ht
      have hpoint : z=E (lensUpper t) := by rw [←hinv,E.apply_symm_apply]
      change C.map (E.symm z).val=D z
      rw [hinv,hpoint]
      exact (C.right t t.property).trans (hright t).symm
  obtain ⟨ρ,F₀,hρ,hρ1,houter,hboundaryF⟩ :=
    genericDiskInsertionTarget_holds X D U K hU hK hboundary hagree
  let F : C(Lens,X) := F₀.comp ⟨E,E.continuous⟩
  refine ⟨E,hE,F,?_,?_,?_⟩
  · intro t
    change F₀ (E (lensDiam t))=A.arcs.leftExtension t
    rw [hboundaryF _ (comparison_frontier_norm E hE _
      ((lens_frontier_iff _).mpr (Or.inl rfl)))]
    exact hleft t
  · intro t
    change F₀ (E (lensUpper t))=A.arcs.rightExtension t
    rw [hboundaryF _ (comparison_frontier_norm E hE _
      ((lens_frontier_iff _).mpr (Or.inr rfl)))]
    exact hright t
  · let V : Set Lens := {z | ρ<‖(E z).val‖}
    have hV : IsOpen V := isOpen_lt continuous_const
      ((continuous_subtype_val.comp E.continuous).norm)
    obtain ⟨N,hNo,hN⟩ := isOpen_induced_iff.mp hV
    refine ⟨N∩C.neighborhood,hNo.inter C.open_neighborhood,?_,inter_subset_right,?_⟩
    · intro z hz
      have hmem : z∈lens := isClosed_lens.closure_eq ▸ hz.1
      let w : Lens := ⟨z,hmem⟩
      have hwV : w∈V := by
        change ρ<‖(E w).val‖
        rw [comparison_frontier_norm E hE w hz]
        exact hρ1
      have hwN : w.val∈N := by change w∈Subtype.val ⁻¹' N; rw [hN]; exact hwV
      exact ⟨hwN,C.frontier_in hz⟩
    · intro z hz
      have hzV : z∈V := by rw [←hN]; exact hz.1
      change F₀ (E z)=C.map z.val
      calc
        F₀ (E z)=K (E z) := (houter _ hzV.le).2
        _=C.map z.val := by simp only [K,E.symm_apply_apply]

end Poincare4D.CollarFillingInsertion

#print axioms Poincare4D.CollarFillingInsertion.wholeCollarInsertionTarget_holds
