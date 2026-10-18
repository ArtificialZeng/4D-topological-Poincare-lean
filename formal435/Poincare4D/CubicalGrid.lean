import Poincare4D.EuclideanCubeCharts
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.Instances.Irrational
import Mathlib.Topology.GDelta.Basic

/-!
# A concrete cubical open-cell partition off a closed nowhere-dense skeleton

The cells are the unit coordinate cubes in the sup-norm four-space. Their
whole-Euclidean-space charts are constructed in `EuclideanCubeCharts`, rather
than assumed as decomposition data. The skeleton is the union of integer
coordinate hyperplanes.
-/

noncomputable section

namespace Poincare4D.CubicalGrid

open Set Metric Topology
open EuclideanCubeCharts

abbrev GridIndex := Fin 4 → ℤ

def gridCenter (k : GridIndex) : CubeSpace4 := fun i => (k i : ℝ) + 1 / 2

def gridOpen (k : GridIndex) : Set CubeSpace4 := ball (gridCenter k) (1 / 2)

def gridSkeleton : Set CubeSpace4 := {x | ∃ i, x i ∈ range ((↑) : ℤ → ℝ)}

/-- Every concrete cube has its actual full Euclidean chart. -/
def gridChart (k : GridIndex) : E4 ≃ₜ CubeSpace4 :=
  cubeChart (gridCenter k) (1 / 2) (by norm_num)

@[simp] theorem gridChart_image_ball (k : GridIndex) :
    gridChart k '' ball 0 1 = gridOpen k :=
  cubeChart_image_ball _ _ _

theorem mem_gridOpen_iff (k : GridIndex) (x : CubeSpace4) :
    x ∈ gridOpen k ↔ ∀ i, (k i : ℝ) < x i ∧ x i < (k i : ℝ) + 1 := by
  simp only [gridOpen, mem_ball, dist_pi_lt_iff (by norm_num : (0 : ℝ) < 1 / 2),
    Real.dist_eq, gridCenter, abs_lt]
  constructor
  · intro h i
    have hi := h i
    constructor <;> linarith
  · intro h i
    have hi := h i
    constructor <;> linarith

/-- Distinct coordinate cubes have disjoint open interiors. -/
theorem pairwise_disjoint_gridOpen : Pairwise (fun k l => Disjoint (gridOpen k) (gridOpen l)) := by
  intro k l hkl
  apply disjoint_left.mpr
  intro x hxk hxl
  apply hkl
  funext i
  have hk := (mem_gridOpen_iff k x).mp hxk i
  have hl := (mem_gridOpen_iff l x).mp hxl i
  have hfk : ⌊x i⌋ = k i := Int.floor_eq_iff.mpr ⟨hk.1.le, hk.2⟩
  have hfl : ⌊x i⌋ = l i := Int.floor_eq_iff.mpr ⟨hl.1.le, hl.2⟩
  exact hfk.symm.trans hfl

/-- Every point off the explicit hyperplane skeleton lies in a concrete cube. -/
theorem compl_gridSkeleton_subset_iUnion_gridOpen : gridSkeletonᶜ ⊆ ⋃ k, gridOpen k := by
  intro x hx
  let k : GridIndex := fun i => ⌊x i⌋
  refine mem_iUnion.mpr ⟨k, (mem_gridOpen_iff k x).mpr ?_⟩
  intro i
  refine ⟨?_, Int.lt_floor_add_one (x i)⟩
  have hle : (k i : ℝ) ≤ x i := Int.floor_le _
  refine lt_of_le_of_ne hle ?_
  intro heq
  exact hx ⟨i, k i, heq⟩

/-- No open grid cell meets the skeleton. -/
theorem disjoint_gridOpen_skeleton (k : GridIndex) : Disjoint (gridOpen k) gridSkeleton := by
  apply disjoint_left.mpr
  rintro x hx ⟨i, n, hn⟩
  have hi := (mem_gridOpen_iff k x).mp hx i
  have hni : k i < n := by exact_mod_cast (show (k i : ℝ) < n by linarith)
  have hnk : n < k i + 1 := by exact_mod_cast (show (n : ℝ) < (k i : ℝ) + 1 by linarith)
  omega

/-- The complement is exactly the union of the disjoint actual open cells. -/
theorem compl_gridSkeleton_eq_iUnion_gridOpen : gridSkeletonᶜ = ⋃ k, gridOpen k := by
  apply Subset.antisymm compl_gridSkeleton_subset_iUnion_gridOpen
  intro x hx
  obtain ⟨k, hk⟩ := mem_iUnion.mp hx
  exact disjoint_left.mp (disjoint_gridOpen_skeleton k) hk

/-- Integer-coordinate hyperplanes form a closed skeleton. -/
theorem isClosed_gridSkeleton : IsClosed gridSkeleton := by
  have h := isClosed_iUnion_of_finite fun i : Fin 4 =>
    Int.isClosedEmbedding_coe_real.isClosed_range.preimage (continuous_apply i :
      Continuous (fun x : CubeSpace4 => x i))
  convert h using 1
  ext x
  simp only [gridSkeleton, mem_ofPred_eq, mem_iUnion, mem_preimage]

/-- The concrete grid skeleton is nowhere dense: tuples of irrational
coordinates form a dense subset of its complement. -/
theorem isNowhereDense_gridSkeleton : IsNowhereDense gridSkeleton := by
  apply isClosed_gridSkeleton.isNowhereDense_iff.mpr
  apply interior_eq_empty_iff_dense_compl.mpr
  apply (dense_pi univ (fun (_ : Fin 4) _ => dense_irrational)).mono
  intro x hx
  rintro ⟨i, n, hn⟩
  exact (hx i (mem_univ i)).ne_int n hn.symm

end Poincare4D.CubicalGrid
