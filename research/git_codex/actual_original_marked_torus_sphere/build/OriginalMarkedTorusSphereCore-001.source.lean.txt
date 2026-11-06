import OriginalMarkedTorusSphereTarget
import OrigTorusInc
import CompactDiskSphereCoverCore
import CircleBoundaryParameter
import SourceCoordinates

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option linter.style.haveILetI false
open Set Function Metric
open scoped ContDiff Manifold Topology

namespace Poincare4D.ActualOriginalMarkedTorusSphere
open DifferentialGeometry.Topology (CellBoundary)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ManifoldRelativeImmersion (JFour)
open ActualFixedSheetTransverseStep (SphereModel)
open ActualOriginalTorusCompactIncidence (unitTorus unitTorus_subset_source)
open ActualCompactDiskSphereCover (compactDiskSphereCoverTarget_holds)
open ActualCollarImmersionBridge (planeCoordinates compact_coordinate_preimage)
open ActualControlledBoundarySelfCleaning
  (boundaryCircle boundaryCircle_smooth boundaryCircle_mem_sphere boundaryCircle_covers)

/-- Cover the literal angle square once, then send all sphere points through
the same two globally defined unit-circle phases. -/
theorem originalMarkedTorusSphereTarget_holds : originalMarkedTorusSphereTarget := by
  intro T hT w
  let v := (T.children 1 w).1
  let j := (T.children 1 w).2
  letI := lChartedSpace (ieFamily T v)
  letI := lIsManifold (ieFamily T v)
  let c := ieMarkedChart T v hT j
  change ∃ qT : CellBoundary 3 → ieSet T v,
    ContMDiff SphereModel JFour ∞ qT ∧ range qT = c.toPartialEquiv '' unitTorus
  let K := planeCoordinates ⁻¹' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
  have hK : IsCompact K := compact_coordinate_preimage (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨_, q, _, _, hqSmooth, hqCover⟩ := compactDiskSphereCoverTarget_holds K hK
  let P : CellBoundary 3 → ℂ × ℂ := fun p =>
    (boundaryCircle (planeCoordinates (q p)).1, boundaryCircle (planeCoordinates (q p)).2)
  have hphase : ContDiff ℝ ∞ (fun z : ℂ =>
      (boundaryCircle (planeCoordinates z).1, boundaryCircle (planeCoordinates z).2)) :=
    (boundaryCircle_smooth.comp (contDiff_fst.comp planeCoordinates.contDiff)).prodMk
      (boundaryCircle_smooth.comp (contDiff_snd.comp planeCoordinates.contDiff))
  have hP : ContMDiff SphereModel 𝓘(ℝ, ℂ × ℂ) ∞ P := hphase.comp_contMDiff hqSmooth
  have hPmem (p : CellBoundary 3) : P p ∈ unitTorus :=
    ⟨mem_sphere_zero_iff_norm.mp (boundaryCircle_mem_sphere _),
      mem_sphere_zero_iff_norm.mp (boundaryCircle_mem_sphere _)⟩
  have hPrange : range P = unitTorus := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨p, rfl⟩
      exact hPmem p
    · intro z hz
      obtain ⟨a, ha, hza⟩ := boundaryCircle_covers z.1 (mem_sphere_zero_iff_norm.mpr hz.1)
      obtain ⟨b, hb, hzb⟩ := boundaryCircle_covers z.2 (mem_sphere_zero_iff_norm.mpr hz.2)
      have hpoint : planeCoordinates.symm (a, b) ∈ K := by
        change planeCoordinates (planeCoordinates.symm (a, b)) ∈
          Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
        rw [planeCoordinates.apply_symm_apply]
        exact ⟨ha, hb⟩
      obtain ⟨p, hp⟩ := hqCover hpoint
      have hcoord : planeCoordinates (q p) = (a, b) := by
        rw [hp, planeCoordinates.apply_symm_apply]
      refine ⟨p, ?_⟩
      change (boundaryCircle (planeCoordinates (q p)).1, boundaryCircle (planeCoordinates (q p)).2) = z
      rw [hcoord]
      exact Prod.ext hza hzb
  have hsrc : unitTorus ⊆ c.toPartialEquiv.source := unitTorus_subset_source T hT v j
  refine ⟨c.toPartialEquiv ∘ P, ?_, ?_⟩
  · exact contMDiffOn_univ.mp (c.contMDiffOn_toFun.comp hP.contMDiffOn (fun p _ => hsrc (hPmem p)))
  · rw [range_comp, hPrange]

end Poincare4D.ActualOriginalMarkedTorusSphere

#print axioms Poincare4D.ActualOriginalMarkedTorusSphere.originalMarkedTorusSphereTarget_holds
