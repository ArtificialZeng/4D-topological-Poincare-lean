import OuterMarkTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Topology
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualOriginalOuterMark
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualGlobalPlumbingCompatibility ActualPlumbingCutPresentation ActualPlumbingCollisionClassification
open OriginalRawGenericWhitneyFilling ActualLocalSignedQuotient
open WholeWhitneyCollar ActualWhitneyCircle ActualCollarImmersionBridge
open ActualWholeWhitneyBoundarySection CollarFillingInsertion ActualOriginalLensRoundRooms

theorem sourcePoint_frontier (e : Lens ≃ₜ ClosedDisk) (he : BoundaryComparison e) (θ : Circle) :
    (sourcePoint e θ).val ∈ frontier complexLens := by
  have hp := comparison_inverse_frontier e he θ
  have hc : sourceLensHomeo (sourcePoint e θ) = e.symm ⟨θ.val,sphere_subset_closedBall θ.property⟩ := by
    change sourceLensHomeo (sourceLensHomeo.symm _) = _
    exact sourceLensHomeo.apply_symm_apply _
  have h : planeCoordinates (sourcePoint e θ).val ∈ frontier lens := by
    change (sourceLensHomeo (sourcePoint e θ)).val ∈ frontier lens
    rw [hc]
    exact hp
  have hf := planeCoordinates.toHomeomorph.preimage_frontier lens
  change (sourcePoint e θ).val ∈ planeCoordinates.toHomeomorph ⁻¹' frontier lens at h
  rw [hf] at h
  exact h

/-- Original branch laws determine the WHOLE frontier, for any SAME selected comparison. -/
theorem whole_frontier_law (n : ℕ)
    (h : complexLens ≃ₜ closedBall (0:ℂ) (FiniteKinkPorts.outerRadius n))
    (hl : ∀ t : unitInterval, (h (sourceLensHomeo.symm (lensDiam t))).val =
      (FiniteKinkPorts.outerRadius n) • (semicirclePoint t true).val)
    (hu : ∀ t : unitInterval, (h (sourceLensHomeo.symm (lensUpper t))).val =
      (FiniteKinkPorts.outerRadius n) • (semicirclePoint t false).val)
    (e : Lens ≃ₜ ClosedDisk) (he : BoundaryComparison e)
    (z : complexLens) (hz : z.val ∈ frontier complexLens) :
    (h z).val = (FiniteKinkPorts.outerRadius n) • (sameSourceDiskHomeo e z).val := by
  have hp : (sourceLensHomeo z).val ∈ frontier lens := by
    change z.val ∈ planeCoordinates.toHomeomorph ⁻¹' frontier lens
    rw [planeCoordinates.toHomeomorph.preimage_frontier lens]
    exact hz
  obtain ⟨t,ht | ht⟩ := frontier_lens_edges hp
  · have hz' : z = sourceLensHomeo.symm (lensDiam t) := by
      apply sourceLensHomeo.injective
      rw [sourceLensHomeo.apply_symm_apply]
      exact Subtype.ext ht
    rw [hz',hl]
    change _ = (FiniteKinkPorts.outerRadius n) • (e (sourceLensHomeo (sourceLensHomeo.symm _))).val
    rw [sourceLensHomeo.apply_symm_apply,boundary_lower_exact e he]
  · have hz' : z = sourceLensHomeo.symm (lensUpper t) := by
      apply sourceLensHomeo.injective
      rw [sourceLensHomeo.apply_symm_apply]
      exact Subtype.ext ht
    rw [hz',hu]
    change _ = (FiniteKinkPorts.outerRadius n) • (e (sourceLensHomeo (sourceLensHomeo.symm _))).val
    rw [sourceLensHomeo.apply_symm_apply,boundary_upper_exact e he]

theorem originalOuterMarkTarget_holds : originalOuterMarkTarget := by
  intro X _ _ _ _ d P G n a r ha h hl hu e he χ hB O hO θ w
  have hp : (boundaryParameter e θ w).val.1 ∈ frontier complexLens := sourcePoint_frontier e he θ
  refine ⟨hp,?_⟩
  have hz := whole_frontier_law n h hl hu e he (sourcePoint e θ) (sourcePoint_frontier e he θ)
  have hs : sameSourceDiskHomeo e (sourcePoint e θ) =
      (⟨θ.val,sphere_subset_closedBall θ.property⟩ : ClosedDisk) :=
    (sameSourceDiskHomeo e).apply_symm_apply _
  rw [hs] at hz
  have ho := hO (originalBoundaryOutside G ha (boundaryParameter e θ w) hp)
  apply Prod.ext
  · apply Subtype.ext
    change (O (originalBoundaryOutside G ha (boundaryParameter e θ w) hp)).1.val =
      (FiniteKinkPorts.outerRadius n) • θ.val
    exact ho.1.trans hz
  · apply Subtype.ext
    exact ho.2

#print axioms sourcePoint_frontier
#print axioms whole_frontier_law
#print axioms originalOuterMarkTarget_holds
end Poincare4D.ActualOriginalOuterMark
