import Poincare4D.CocoreLateralSphere
import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-! The actual co-core attachment chart in the same Euclidean plane used
for stereographic coordinates, with a concrete omitted boundary pole and
the entire original closed disk marking preserved by one linear isometry. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.CocorePuncturedChart
open Set Metric Topology
open GlobalSelfPlumbing ActualParentKirbyBridge CocoreLateralChart

abbrev E2 := EuclideanSpace ℝ (Fin 2)
abbrev S2 := sphere (0:CocoreBall.E3) 1

/-- The ordered `(1,I)` coordinates preserve the genuine Euclidean norm. -/
def coordinates : Plane ≃ₗᵢ[ℝ] E2 := Complex.orthonormalBasisOneI.repr

@[simp] theorem coordinates_apply (z : Plane) : coordinates z = ![z.re,z.im] := rfl

@[simp] theorem coordinates_symm_apply (x : E2) :
    coordinates.symm x = (x 0:Plane)+(x 1:Plane)*Complex.I := rfl

/-- A specific point on the height-three face, outside the whole lateral chart. -/
def poleBoundary : CocoreBall.boundarySet :=
  ⟨(⟨3,by constructor <;> norm_num⟩,⟨0,by simp [normalRadius]⟩),Or.inr (Or.inl rfl)⟩

def pole : S2 := boundarySphereHomeomorph poleBoundary

theorem sphereMap_ne_pole (z : Source) : sphereMap z ≠ pole := by
  intro h
  have hb := boundarySphereHomeomorph.injective h
  have hh := congrArg (fun p : CocoreBall.boundarySet => (p.val.1:ℝ)) hb
  change CocoreAttachmentChart.height (z:Plane).re = 3 at hh
  exact (ne_of_lt z.property.1.2) hh

theorem pole_not_mem_range_sphereMap : pole ∉ range sphereMap := by
  rintro ⟨z,hz⟩
  exact sphereMap_ne_pole z hz

instance instNonemptySource : Nonempty Source :=
  ⟨sourceCoordinates.symm (⟨0,by constructor <;> norm_num⟩,BoundaryPhaseCoordinates.zeroAngle)⟩

/-- The existing actual complex-source open embedding, as a genuine open
partial homeomorphism with exactly that source in the full plane. -/
def complexChart : OpenPartialHomeomorph Plane S2 :=
  (isOpen_source.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
    (Subtype.val : Source → Plane)).symm.trans
      (isOpenEmbedding_sphereMap.toOpenPartialHomeomorph sphereMap)

theorem complexChart_source : complexChart.source = source := by
  simp [complexChart]

theorem complexChart_apply (z : Source) : complexChart (z:Plane) = sphereMap z := by
  change (isOpenEmbedding_sphereMap.toOpenPartialHomeomorph sphereMap)
    ((isOpen_source.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
      (Subtype.val : Source → Plane)).symm (z:Plane)) = sphereMap z
  rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
  exact congr_fun (Topology.IsOpenEmbedding.toOpenPartialHomeomorph_apply sphereMap
    isOpenEmbedding_sphereMap) z

/-- The same chart with its parameter plane transported by the one fixed
linear isometry, rather than a separately chosen planar identification. -/
def chart : OpenPartialHomeomorph E2 S2 :=
  coordinates.symm.toHomeomorph.transOpenPartialHomeomorph complexChart

theorem chart_source : chart.source = coordinates.symm ⁻¹' source := by
  change coordinates.symm ⁻¹' complexChart.source = _
  rw [complexChart_source]

theorem chart_apply (z : Source) : chart (coordinates (z:Plane)) = sphereMap z := by
  change complexChart (coordinates.symm (coordinates (z:Plane))) = _
  rw [LinearIsometryEquiv.symm_apply_apply,complexChart_apply]

theorem closedBall_subset_source (negative : Bool) :
    closedBall (0:E2) (ExplicitPeriodicTube.radius negative) ⊆ chart.source := by
  intro x hx
  rw [chart_source]
  apply closedDisk_mem_source negative
    (⟨coordinates.symm x,?_⟩ : closedBall (0:Plane) (ExplicitPeriodicTube.radius negative))
  rw [mem_closedBall_zero_iff,coordinates.symm.norm_map]
  exact mem_closedBall_zero_iff.mp hx

/-- Exact same whole attachment-disk parameterization in Euclidean
coordinates, including the closed disk edge. -/
theorem chart_disk (negative : Bool)
    (w : closedBall (0:Plane) (ExplicitPeriodicTube.radius negative)) :
    (chart (coordinates (w:Plane)) : CocoreBall.E3) =
      (CocoreBall.homeomorph (tubeCutDisk negative w) : CocoreBall.E3) := by
  rw [show chart (coordinates (w:Plane)) = sphereMap (diskSource negative w) from
    chart_apply (diskSource negative w)]
  exact sphereMap_disk negative w

theorem pole_not_mem_target : pole ∉ chart.target := by
  rw [←chart.image_source_eq_target]
  rintro ⟨x,hx,hp⟩
  have hs : coordinates.symm x ∈ source := by
    simpa only [chart_source,mem_preimage] using hx
  have he : chart x = sphereMap ⟨coordinates.symm x,hs⟩ := by
    have h := chart_apply (⟨coordinates.symm x,hs⟩ : Source)
    simpa only [LinearIsometryEquiv.apply_symm_apply] using h
  exact sphereMap_ne_pole ⟨coordinates.symm x,hs⟩ (he.symm.trans hp)

/-- The chosen actual pole avoids the entire marked closed disk, with no
omitted-point or standard-disk hypothesis. -/
theorem pole_not_mem_image_closedBall (negative : Bool) :
    pole ∉ chart '' closedBall (0:E2) (ExplicitPeriodicTube.radius negative) := by
  rintro ⟨x,hx,hp⟩
  have ht := chart.map_source (closedBall_subset_source negative hx)
  rw [hp] at ht
  exact pole_not_mem_target ht

end Poincare4D.CocorePuncturedChart
