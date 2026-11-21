import R3CCollarPushWitness
import R3CAssemblyR31

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
open Set Topology Filter
open scoped ContinuousMap Manifold

namespace Poincare4D.Row34R31
open Thm51Rows34 PlacementContractR3
open DifferentialGeometry.Topology (invariance_of_domain_isOpen_image_of_finrank_eq)
open FiniteBranchingPlumbingTower (LevelTree)

variable {Q T : LevelTree} (I : InternalTower Q 3 T 3)

/-- The literal internal embedding maps each old interior point into the
interior of its image. This uses invariance of domain and the certified
physical boundary equation, so does not need smoothness at either boundary. -/
theorem interior_point_of_into (S : SmoothStage Q 3) (S' : SmoothStage T 3)
    (x : Stage T 3) (hx : x ∉ physicalBoundary T 3) :
    I.into x ∈ interior (range I.into) := by
  let _ := S.charts
  let _ := S'.charts
  let J := 𝓡∂ 4
  let c := extChartAt J x
  let d := extChartAt J (I.into x)
  let A := c.source ∩ I.into ⁻¹' d.source
  have hc : x ∈ c.source := mem_extChartAt_source x
  have hd : I.into x ∈ d.source := mem_extChartAt_source (I.into x)
  have hA : A ∈ 𝓝 x := (isOpen_extChartAt_source x).inter
    ((isOpen_extChartAt_source (I.into x)).preimage I.into.continuous) |>.mem_nhds ⟨hc,hd⟩
  have hi : c x ∈ interior (range J) := by
    apply ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint x).2
    exact fun hb => hx (S'.boundary_eq ▸ hb)
  let U := interior (c '' A)
  have hu : c x ∈ U := mem_interior_iff_mem_nhds.mpr
    (extChartAt_image_nhds_mem_nhds_of_mem_interior_range hc hi hA)
  have hU : U ⊆ c '' A := interior_subset
  have himage (u : EuclideanSpace ℝ (Fin 4)) (hu' : u ∈ U) :
      u ∈ c.target ∧ c.symm u ∈ A := by
    obtain ⟨z,hz,rfl⟩ := hU hu'
    refine ⟨c.map_source hz.1,?_⟩
    rw [c.left_inv hz.1]
    exact hz
  let F := d ∘ I.into ∘ c.symm
  have hF : ContinuousOn F U := (continuousOn_extChartAt (I.into x)).comp
    (I.into.continuous.comp_continuousOn ((continuousOn_extChartAt_symm x).mono
      (fun u hu' => (himage u hu').1))) (fun u hu' => (himage u hu').2.2)
  have hFi : InjOn F U := by
    intro u hu' v hv h
    exact c.symm.injOn (himage u hu').1 (himage v hv).1
      (I.embedding.injective (d.injOn (himage u hu').2.2 (himage v hv).2.2 h))
  have ho : IsOpen (F '' U) :=
    invariance_of_domain_isOpen_image_of_finrank_eq rfl isOpen_interior hF hFi
  have hm : d (I.into x) ∈ F '' U := by
    refine ⟨c x,hu,?_⟩
    change d (I.into (c.symm (c x))) = _
    rw [c.left_inv hc]
  have hnear : d ⁻¹' (F '' U) ∈ 𝓝 (I.into x) :=
    ((continuousOn_extChartAt (I.into x) _ hd).continuousAt
      (extChartAt_source_mem_nhds _)) (ho.mem_nhds hm)
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [hnear,extChartAt_source_mem_nhds (I := J) (I.into x)] with y hy hys
  obtain ⟨u,hu',he⟩ := hy
  have H := himage u hu'
  exact ⟨c.symm u,d.injOn H.2.2 hys he⟩

theorem internal_frontier_subset (S : SmoothStage Q 3) (S' : SmoothStage T 3) :
    frontier (range I.into) ⊆ I.into '' physicalBoundary T 3 := by
  have hclosed := (isCompact_range I.into.continuous).isClosed
  rintro y ⟨hy,hy'⟩
  obtain ⟨x,rfl⟩ := hclosed.closure_eq ▸ hy
  refine ⟨x,?_ ,rfl⟩
  by_contra hx
  exact hy' (interior_point_of_into I S S' x hx)

end Poincare4D.Row34R31
