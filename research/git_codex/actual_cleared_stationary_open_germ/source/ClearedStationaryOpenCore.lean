import ClearedStationaryOpenTarget

noncomputable section
set_option autoImplicit false
open Set Filter Topology Function
open scoped ContDiff Manifold
namespace Poincare4D.ActualClearedStationaryOpenGerm
open WhitneyBoundaryRealization ManifoldRelativeImmersion

/-- Shrink the true inverse-chart domain into the open agreement set of the
given maps, simultaneously along the full compact parameter interval. -/
theorem clearedStationaryOpenGermTarget_holds : clearedStationaryOpenGermTarget := by
  intro X H Z _ _ _ _ I f g a δ J hJ hIJ htarg heq hgerm
  let U : Set Z := interior {x | g x = f x}
  let Ω : Set ℂ := a.target ∩ a.symm ⁻¹' U
  have hΩ : IsOpen Ω :=
    a.symm.contMDiffOn.continuousOn.isOpen_inter_preimage a.open_target isOpen_interior
  let J' : Set ℝ := J ∩ (Complex.ofReal ⁻¹' Ω)
  have hopen : IsOpen J' := hJ.inter (hΩ.preimage Complex.continuous_ofReal)
  have hI : Icc (-1 : ℝ) 1 ⊆ J' := by
    intro t ht
    refine ⟨hIJ ht, htarg t (hIJ ht), ?_⟩
    exact mem_interior_iff_mem_nhds.mpr (hgerm t ht)
  refine ⟨J', hopen, hI, inter_subset_left, ?_, ?_⟩
  · intro t ht
    exact ht.2.1
  · intro t ht
    have hgf : a.symm (t : ℂ) ∈ {x | g x = f x} :=
      interior_subset ht.2.2
    exact hgf.trans (heq t ht.1)

end Poincare4D.ActualClearedStationaryOpenGerm
