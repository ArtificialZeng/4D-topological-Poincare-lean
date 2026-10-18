import Poincare4D.Freedman.Casson.FiniteCancellation.GeneratorOutsideKeptHomeomorph
import DifferentialGeometry.Topology.Homeomorph.ClosedExtension
import DifferentialGeometry.Topology.PlanarJordan.CompactRegion

/-! Ambient extension for the actual planar disk embeddings used below.
Interior/frontier transport is proved by the actual IOD theorem. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.CoreFramedTubeBridge.GeneratorPlanarDiskExtension
open Set Metric Topology
open DifferentialGeometry.Topology
abbrev E2 := Schoenflies.Plane
abbrev Disk := closedBall (0:E2) 1
abbrev Boundary := sphere (0:E2) 1

def boundaryInclusion (z : Boundary) : Disk := ⟨z,sphere_subset_closedBall z.property⟩

theorem interior_range_iff {j : Disk→E2} (hj : IsEmbedding j) (x : Disk) :
    j x∈interior (range j)↔‖(x:E2)‖<1 := by
  have hcan : (x:E2)∈interior (range (Subtype.val : Disk→E2))↔‖(x:E2)‖<1 := by
    rw [Subtype.range_coe,interior_closedBall (0:E2) (by norm_num : (1:ℝ)≠0),mem_ball_zero_iff]
  constructor
  · intro hx
    apply hcan.mp
    exact mem_interior_range_of_eq_of_mem_interior_range_of_isInteriorPoint
      (modelWithCornersSelf ℝ E2) hj IsEmbedding.subtypeVal hx BoundarylessManifold.isInteriorPoint
  · intro hx
    exact mem_interior_range_of_eq_of_mem_interior_range_of_isInteriorPoint
      (modelWithCornersSelf ℝ E2) IsEmbedding.subtypeVal hj (hcan.mpr hx) BoundarylessManifold.isInteriorPoint

theorem isEmbedding_boundaryInclusion : IsEmbedding boundaryInclusion := by
  exact ((show Continuous boundaryInclusion from continuous_subtype_val.subtype_mk _).isClosedEmbedding
    (fun x y he=>Subtype.ext (congrArg (fun p : Disk=>p.val) he))).isEmbedding

theorem frontier_range {j : Disk→E2} (hj : IsEmbedding j) :
    frontier (range j)=range (j∘boundaryInclusion) := by
  have hc := (isCompact_range hj.continuous).isClosed
  ext y
  constructor
  · intro hy
    obtain ⟨x,rfl⟩ := hc.closure_eq ▸ hy.1
    have hn : ‖(x:E2)‖=1 := le_antisymm (mem_closedBall_zero_iff.mp x.property)
      (le_of_not_gt (fun hlt=>hy.2 ((interior_range_iff hj x).mpr hlt)))
    exact ⟨⟨x.val,mem_sphere_zero_iff_norm.mpr hn⟩,rfl⟩
  · rintro ⟨x,rfl⟩
    refine ⟨subset_closure (mem_range_self _),?_⟩
    intro hi
    have hlt := (interior_range_iff hj (boundaryInclusion x)).mp hi
    rw [show ‖(boundaryInclusion x:E2)‖=1 from mem_sphere_zero_iff_norm.mp x.property] at hlt
    exact (lt_irrefl 1) hlt

theorem isJordanCurve_frontier {j : Disk→E2} (hj : IsEmbedding j) :
    Schoenflies.IsJordanCurve (frontier (range j)) := by
  rw [frontier_range hj]
  exact PlanarJordan.isJordanCurve_range_of_isEmbedding_circle (hj.comp isEmbedding_boundaryInclusion)

/-- Every supplied full planar closed-disk embedding extends with ALL its
interior parameters. No ambient extension is part of the input. -/
theorem exists_ambient_extension (j : Disk→E2) (hj : IsEmbedding j) :
    ∃E : E2≃ₜE2,∀x : Disk,E x=j x := by
  let b := j∘boundaryInclusion
  have hb : IsEmbedding b := hj.comp isEmbedding_boundaryInclusion
  obtain ⟨F,hF,_,hclosed⟩ := PlanarJordan.exists_homeomorph_extending_circle_embedding_image_ball hb
  have hi : (interior (range j)).Nonempty :=
    ⟨j ⟨0,by norm_num⟩,(interior_range_iff hj _).mpr (by norm_num)⟩
  have hreg := PlanarJordan.closure_inside_frontier_eq_of_isCompact
    (isCompact_range hj.continuous) (isJordanCurve_frontier hj) hi
  have hFD : F '' closedBall (0:E2) 1=range j := by
    rw [←frontier_range hj] at hclosed
    exact hclosed.trans hreg
  let G : Disk≃ₜrange j := (F.image _).trans (Homeomorph.setCongr hFD)
  let J : Disk≃ₜrange j := hj.toHomeomorph
  let q : Disk≃ₜDisk := J.trans G.symm
  have hfix : ∀x : Disk,(x:E2)∈frontier (closedBall (0:E2) 1)→q x=x := by
    intro x hx
    apply G.injective
    change G (G.symm (J x))=G x
    rw [G.apply_symm_apply]
    apply Subtype.ext
    rw [frontier_closedBall (0:E2) (by norm_num : (1:ℝ)≠0)] at hx
    exact (hF ⟨x.val,hx⟩).symm
  refine ⟨(q.extendById isClosed_closedBall hfix).trans F,?_⟩
  intro x
  change F (q.extendById isClosed_closedBall hfix x.val)=j x
  rw [q.extendById_apply_of_mem isClosed_closedBall hfix x.property]
  exact congrArg Subtype.val (G.apply_symm_apply (J x))
end Poincare4D.CoreFramedTubeBridge.GeneratorPlanarDiskExtension
