import Poincare4D.FlatFaceCoordinates
import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-! A genuine full-plane chart in the same actual two-sphere boundary.
Its entire closed parameter disk is the literal upper co-core face. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.CocoreFlatFaceChart
open Set Metric Topology
open GlobalSelfPlumbing ActualParentKirbyBridge

abbrev E2 := EuclideanSpace ℝ (Fin 2)
abbrev S2 := sphere (0 : CocoreBall.E3) 1

/-- The one fixed ordered real coordinate isometry, not a chosen plane map. -/
def planeCoordinates : Plane ≃ₗᵢ[ℝ] E2 := Complex.orthonormalBasisOneI.repr

/-- Full complex-plane chart in the already proved same boundary sphere. -/
def complexSphereMap {δ : ℝ} (hδ : 0 < δ) (z : Plane) : S2 :=
  CocoreLateralChart.boundarySphereHomeomorph (boundaryPoint hδ z)

theorem isOpenEmbedding_complexSphereMap {δ : ℝ} (hδ : 0 < δ) :
    IsOpenEmbedding (complexSphereMap hδ) :=
  CocoreLateralChart.boundarySphereHomeomorph.isOpenEmbedding.comp
    (isOpenEmbedding_boundaryPoint hδ)

def sphereFace {δ : ℝ} (hδ : 0 < δ) (w : closedBall (0 : Plane) δ) : S2 :=
  CocoreLateralChart.boundarySphereHomeomorph (upperFace hδ w)

/-- The exact original full parameter disk, not just an image equality. -/
theorem complexSphereMap_closedDisk {δ : ℝ} (hδ : 0 < δ)
    (w : closedBall (0 : Plane) δ) : complexSphereMap hδ w = sphereFace hδ w := by
  exact congrArg CocoreLateralChart.boundarySphereHomeomorph (boundaryPoint_closedDisk hδ w)

theorem complexSphereMap_mem_range_sphereFace_iff {δ : ℝ} (hδ : 0 < δ) (z : Plane) :
    complexSphereMap hδ z ∈ range (sphereFace hδ) ↔ z ∈ closedBall (0 : Plane) δ := by
  constructor
  · rintro ⟨w, hw⟩
    apply (boundaryPoint_mem_range_upperFace_iff hδ z).mp
    exact ⟨w, CocoreLateralChart.boundarySphereHomeomorph.injective hw⟩
  · intro hz
    exact ⟨⟨z, hz⟩, (complexSphereMap_closedDisk hδ ⟨z, hz⟩).symm⟩

/-- The lower endpoint is an explicitly available omitted point. -/
def lowerPoleBoundary : CocoreBall.boundarySet :=
  ⟨(⟨-3, by norm_num⟩, ⟨0, by norm_num [normalRadius]⟩), Or.inl rfl⟩

def lowerPole : S2 := CocoreLateralChart.boundarySphereHomeomorph lowerPoleBoundary

theorem complexSphereMap_ne_lowerPole {δ : ℝ} (hδ : 0 < δ) (z : Plane) :
    complexSphereMap hδ z ≠ lowerPole := by
  intro h
  have he := CocoreLateralChart.boundarySphereHomeomorph.injective h
  have hy := congrArg (fun p : CocoreBall.boundarySet => (p.val.1 : ℝ)) he
  change height δ z = -3 at hy
  linarith [height_pos δ z]

theorem lowerPole_not_mem_range_complexSphereMap {δ : ℝ} (hδ : 0 < δ) :
    lowerPole ∉ range (complexSphereMap hδ) := by
  rintro ⟨z, hz⟩
  exact complexSphereMap_ne_lowerPole hδ z hz

/-- The same global chart in Euclidean two-dimensional coordinates. -/
def sphereChart {δ : ℝ} (hδ : 0 < δ) (x : E2) : S2 :=
  complexSphereMap hδ (planeCoordinates.symm x)

theorem isOpenEmbedding_sphereChart {δ : ℝ} (hδ : 0 < δ) :
    IsOpenEmbedding (sphereChart hδ) :=
  (isOpenEmbedding_complexSphereMap hδ).comp planeCoordinates.symm.toHomeomorph.isOpenEmbedding

@[simp] theorem sphereChart_planeCoordinates {δ : ℝ} (hδ : 0 < δ) (z : Plane) :
    sphereChart hδ (planeCoordinates z) = complexSphereMap hδ z := by
  exact congrArg (complexSphereMap hδ) (planeCoordinates.symm_apply_apply z)

theorem sphereChart_closedDisk {δ : ℝ} (hδ : 0 < δ)
    (w : closedBall (0 : Plane) δ) :
    sphereChart hδ (planeCoordinates (w : Plane)) = sphereFace hδ w := by
  rw [sphereChart_planeCoordinates, complexSphereMap_closedDisk]

/-- Euclidean closed-ball restriction, with the same pointwise face formula. -/
theorem sphereChart_closedBall {δ : ℝ} (hδ : 0 < δ)
    (x : closedBall (0 : E2) δ) :
    sphereChart hδ (x : E2) = sphereFace hδ
      ⟨planeCoordinates.symm (x : E2), by
        rw [mem_closedBall_zero_iff, planeCoordinates.symm.norm_map]
        exact mem_closedBall_zero_iff.mp x.property⟩ := by
  have hx : planeCoordinates.symm (x : E2) ∈ closedBall (0 : Plane) δ := by
    rw [mem_closedBall_zero_iff, planeCoordinates.symm.norm_map]
    exact mem_closedBall_zero_iff.mp x.property
  exact @complexSphereMap_closedDisk δ hδ ⟨planeCoordinates.symm (x : E2), hx⟩

theorem sphereChart_mem_range_sphereFace_iff {δ : ℝ} (hδ : 0 < δ) (x : E2) :
    sphereChart hδ x ∈ range (sphereFace hδ) ↔ x ∈ closedBall (0 : E2) δ := by
  rw [sphereChart, complexSphereMap_mem_range_sphereFace_iff,
    mem_closedBall_zero_iff, mem_closedBall_zero_iff, planeCoordinates.symm.norm_map]

theorem sphereChart_image_closedBall {δ : ℝ} (hδ : 0 < δ) :
    sphereChart hδ '' closedBall (0 : E2) δ = range (sphereFace hδ) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact (sphereChart_mem_range_sphereFace_iff hδ x).mpr hx
  · rintro _ ⟨w, rfl⟩
    refine ⟨planeCoordinates (w : Plane), ?_, sphereChart_closedDisk hδ w⟩
    rw [mem_closedBall_zero_iff, planeCoordinates.norm_map]
    exact mem_closedBall_zero_iff.mp w.property

theorem sphereChart_ne_lowerPole {δ : ℝ} (hδ : 0 < δ) (x : E2) :
    sphereChart hδ x ≠ lowerPole := complexSphereMap_ne_lowerPole hδ _

/-- A standard partial-chart object with full Euclidean source. -/
def chart {δ : ℝ} (hδ : 0 < δ) : OpenPartialHomeomorph E2 S2 :=
  (isOpenEmbedding_sphereChart hδ).toOpenPartialHomeomorph (sphereChart hδ)

@[simp] theorem chart_source {δ : ℝ} (hδ : 0 < δ) : (chart hδ).source = univ := rfl

@[simp] theorem chart_apply {δ : ℝ} (hδ : 0 < δ) (x : E2) :
    chart hδ x = sphereChart hδ x := by
  exact congr_fun (Topology.IsOpenEmbedding.toOpenPartialHomeomorph_apply
    (sphereChart hδ) (isOpenEmbedding_sphereChart hδ)) x

/-- Every point of the whole closed parameter ball lies in the actual chart. -/
theorem closedBall_subset_chart_source {δ : ℝ} (hδ : 0 < δ) :
    closedBall (0 : E2) δ ⊆ (chart hδ).source := by
  rw [chart_source]
  exact subset_univ _

theorem chart_closedDisk {δ : ℝ} (hδ : 0 < δ)
    (w : closedBall (0 : Plane) δ) :
    chart hδ (planeCoordinates (w : Plane)) = sphereFace hδ w := by
  rw [chart_apply, sphereChart_closedDisk]

theorem lowerPole_not_mem_chart_target {δ : ℝ} (hδ : 0 < δ) :
    lowerPole ∉ (chart hδ).target := by
  rw [← (chart hδ).image_source_eq_target, chart_source]
  rintro ⟨x, _, hx⟩
  exact sphereChart_ne_lowerPole hδ x ((chart_apply hδ x).symm.trans hx)

end Poincare4D.CocoreFlatFaceChart
