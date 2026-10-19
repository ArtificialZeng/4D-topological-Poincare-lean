import Poincare4D.CubicalGrid

/-! Concrete grids of arbitrary positive mesh, retaining the actual flat charts. -/

noncomputable section

namespace Poincare4D.ScaledCubicalGrid

open Set Metric Topology
open EuclideanCubeCharts CubicalGrid

def scaledGridChart (m : ℝ) (hm : 0 < m) (k : GridIndex) : E4 ≃ₜ CubeSpace4 :=
  (gridChart k).trans (Homeomorph.smulOfNeZero m hm.ne')

def scaledGridOpen (m : ℝ) (hm : 0 < m) (k : GridIndex) : Set CubeSpace4 :=
  scaledGridChart m hm k '' ball 0 1

def scaledGridSkeleton (m : ℝ) (hm : 0 < m) : Set CubeSpace4 :=
  (Homeomorph.smulOfNeZero m hm.ne') '' gridSkeleton

/-- The scaled actual flat-cell interior is the coordinate cube of side m. -/
theorem scaledGridOpen_eq_ball (m : ℝ) (hm : 0 < m) (k : GridIndex) :
    scaledGridOpen m hm k = ball (m • gridCenter k) (m / 2) := by
  ext y
  obtain ⟨x, rfl⟩ := (Homeomorph.smulOfNeZero m hm.ne').surjective y
  change (m • x) ∈ ((fun y : CubeSpace4 => m • y) ∘ gridChart k) '' ball 0 1 ↔ _
  rw [image_comp]
  change (Homeomorph.smulOfNeZero m hm.ne') x ∈ (Homeomorph.smulOfNeZero m hm.ne') '' (gridChart k '' ball 0 1) ↔ _
  rw [(Homeomorph.smulOfNeZero m hm.ne').injective.mem_set_image, gridChart_image_ball]
  change dist x (gridCenter k) < 1 / 2 ↔ dist (m • x) (m • gridCenter k) < m / 2
  simp only [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hm.le]
  constructor <;> intro h <;> nlinarith

/-- Point pairs in one scaled open cube are strictly less than one mesh apart. -/
theorem dist_lt_mesh_of_mem_scaledGridOpen (m : ℝ) (hm : 0 < m) (k : GridIndex)
    {x y : CubeSpace4} (hx : x ∈ scaledGridOpen m hm k) (hy : y ∈ scaledGridOpen m hm k) :
    dist x y < m := by
  rw [scaledGridOpen_eq_ball] at hx hy
  calc
    dist x y ≤ dist x (m • gridCenter k) + dist (m • gridCenter k) y := dist_triangle _ _ _
    _ < m / 2 + m / 2 := add_lt_add (mem_ball.mp hx)
      (by simpa only [dist_comm] using mem_ball.mp hy)
    _ = m := by ring

/-- Scaled concrete grid cells retain pairwise disjoint interiors. -/
theorem pairwise_disjoint_scaledGridOpen (m : ℝ) (hm : 0 < m) :
    Pairwise (fun k l => Disjoint (scaledGridOpen m hm k) (scaledGridOpen m hm l)) := by
  intro k l hkl
  change Disjoint (((fun y : CubeSpace4 => m • y) ∘ gridChart k) '' ball 0 1)
    (((fun y : CubeSpace4 => m • y) ∘ gridChart l) '' ball 0 1)
  rw [image_comp, image_comp]
  rw [gridChart_image_ball, gridChart_image_ball]
  exact disjoint_image_of_injective (Homeomorph.smulOfNeZero m hm.ne').injective
    (pairwise_disjoint_gridOpen hkl)

/-- The complement of the explicit scaled skeleton is covered by the actual
scaled cells. -/
theorem compl_scaledGridSkeleton_subset_iUnion (m : ℝ) (hm : 0 < m) :
    (scaledGridSkeleton m hm)ᶜ ⊆ ⋃ k, scaledGridOpen m hm k := by
  intro x hx
  obtain ⟨y, rfl⟩ := (Homeomorph.smulOfNeZero m hm.ne').surjective x
  have hy : y ∉ gridSkeleton := by
    intro hy
    exact hx ⟨y, hy, rfl⟩
  obtain ⟨k, hk⟩ := mem_iUnion.mp (compl_gridSkeleton_subset_iUnion_gridOpen hy)
  obtain ⟨v, hv, heq⟩ := gridChart_image_ball k ▸ hk
  exact mem_iUnion.mpr ⟨k, v, hv, congrArg (fun y => m • y) heq⟩

/-- Scaling is an actual ambient homeomorphism, so its skeleton stays nowhere dense. -/
theorem isNowhereDense_scaledGridSkeleton (m : ℝ) (hm : 0 < m) :
    IsNowhereDense (scaledGridSkeleton m hm) :=
  (Homeomorph.smulOfNeZero m hm.ne').isInducing.isNowhereDense_image
    isNowhereDense_gridSkeleton

end Poincare4D.ScaledCubicalGrid
