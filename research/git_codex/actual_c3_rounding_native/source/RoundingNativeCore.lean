import RoundingNativeTarget
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualC3RoundingNative
open Set Metric Topology
open GlobalSelfPlumbing (normalRadius portRadius)
open FiniteKinkPorts (center Label)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas

/-- BOTH original local coordinates nonzero exclude the entire original low spine. -/
theorem leftPortOffSpineTarget_holds : leftPortOffSpineTarget := by
  intro T v k p hne1 hne2 hn1 hn2
  let a : Label (T.kinkCount 1 v) := (k,false)
  let z : ℂ × ℂ := p + (center a,0)
  have hdist : dist z.1 (center a) = ‖p.1‖ := by
    simp [z, dist_eq_norm]
  have hz : z ∈ blockSrc (some a) := by
    refine ⟨?_, ?_⟩
    · rw [hdist]
      exact hn1.trans (by norm_num [normalRadius])
    · simpa [z] using hn2
  refine ⟨⟨z,hz⟩, ?_, rfl⟩
  change gMap T v (some a) ⟨z,hz⟩ ∉ ThreeStageMeridian.lowSpine T
  apply ThreeStageMeridian.child_point_not_mem_lowSpine
  change diskChart (T.sign 1 v) a ⟨z,hz⟩ ∉ FiniteKinkRetraction.coreSet _
  have hport : dist z.1 (center a) < portRadius := by
    rw [hdist]
    exact hn1.trans (by norm_num [normalRadius, portRadius])
  rw [diskChart_in (T.sign 1 v) a ⟨z,hz⟩ hport]
  apply ThreeStageMeridian.local_not_core
  · rw [realization_symm]
    simpa [patchCoord, portMap, a, z] using hne1
  · rw [realization_symm]
    simpa [patchCoord, portMap, a, z] using hne2

/-- The literal frozen original-complement consumer. -/
theorem leftPortOffSpine_exact_consumer : leftPortOffSpineTarget := leftPortOffSpineTarget_holds

end Poincare4D.ActualC3RoundingNative
#print axioms Poincare4D.ActualC3RoundingNative.leftPortOffSpineTarget_holds
