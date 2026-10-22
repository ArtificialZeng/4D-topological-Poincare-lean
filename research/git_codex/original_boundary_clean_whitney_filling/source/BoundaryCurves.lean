import BoundaryCleanTarget

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff unitInterval
namespace Poincare4D.OriginalBoundaryCleanWhitneyFilling
open WholeWhitneyCollar CollarFillingInsertion ActualCollarImmersionBridge

/-- Both actual source curves are globally smooth polynomial edges followed
by the actual real continuous-linear source identification. -/
theorem boundaryCurves_contDiff (i : Fin 2) : ContDiff ℝ ∞ (boundaryCurves i) := by
  fin_cases i
  · change ContDiff ℝ ∞ (fun t : ℝ=>planeCoordinates.symm (t,0))
    exact planeCoordinates.symm.contDiff.comp (contDiff_id.prodMk contDiff_const)
  · change ContDiff ℝ ∞ (fun t : ℝ=>planeCoordinates.symm (t,t*(1-t)))
    exact planeCoordinates.symm.contDiff.comp
      (contDiff_id.prodMk (contDiff_id.mul (contDiff_const.sub contDiff_id)))

theorem boundaryCurves_mem_frontier (i : Fin 2) (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
    planeCoordinates (boundaryCurves i t)∈frontier lens := by
  fin_cases i
  · change planeCoordinates (planeCoordinates.symm (WholeWhitneyCollar.diam t))∈frontier lens
    rw [planeCoordinates.apply_symm_apply]
    exact (lens_frontier_iff (lensDiam ⟨t,ht⟩)).mpr (Or.inl rfl)
  · change planeCoordinates (planeCoordinates.symm (upper t))∈frontier lens
    rw [planeCoordinates.apply_symm_apply]
    exact (lens_frontier_iff (lensUpper ⟨t,ht⟩)).mpr (Or.inr rfl)

/-- The two actual curves cover the whole frontier, including both vertices. -/
theorem boundaryCurves_cover : ∀ z∈planeCoordinates⁻¹'frontier lens,
    ∃ i : Fin 2, ∃ t∈Icc (0:ℝ) 1, z=boundaryCurves i t := by
  intro z hz
  obtain ⟨t,ht|ht⟩ := frontier_lens_edges hz
  · refine ⟨0,t.val,t.property,?_⟩
    apply planeCoordinates.injective
    simpa [boundaryCurves,lensDiam] using ht
  · refine ⟨1,t.val,t.property,?_⟩
    apply planeCoordinates.injective
    simpa [boundaryCurves,lensUpper] using ht

end Poincare4D.OriginalBoundaryCleanWhitneyFilling
