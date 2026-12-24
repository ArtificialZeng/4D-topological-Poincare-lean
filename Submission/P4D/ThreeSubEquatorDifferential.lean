import Submission.P4D.Port436
import Submission.P4D.ThreeEquatorTargets
import Submission.P4D.NormedCompactConvexDifferential
import Submission.P4D.DisjointDifferentialComparison

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
open Set Metric CategoryTheory

namespace LashofOriginalHigherEquatorComparison
open LashofThreeHandleGeometry
open LashofHigherHandleTargets

/-- The literal compact slice of the original product-norm source. -/
def threeSlice (a : ℝ) : Set Space :=
  {EuclideanSpace.single (2 : Fin 3) a} ×ˢ closedBall (0 : Free) 1

theorem threeSlice_compact (a : ℝ) : IsCompact (threeSlice a) :=
  isCompact_singleton.prod (isCompact_closedBall _ _)

theorem threeSlice_convex (a : ℝ) : Convex ℝ (threeSlice a) :=
  (convex_singleton _).prod (convex_closedBall _ _)

theorem threeSlice_center_mem (a : ℝ) :
    (EuclideanSpace.single (2 : Fin 3) a, (0 : Free)) ∈ threeSlice a := by
  simp [threeSlice]

theorem threeSlices_disjoint : Disjoint (threeSlice (-1)) (threeSlice 1) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  have h : EuclideanSpace.single (2 : Fin 3) (-1 : ℝ) =
      EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := hx.1.symm.trans hy.1
  have := congrArg (fun z : Side => z 2) h
  norm_num [EuclideanSpace.single, PiLp.single_apply] at this

/-- Exact identification with the already-defined second equator, not a substitute
sphere or transported formal model. -/
theorem threeSlices_union : threeSlice (-1) ∪ threeSlice 1 = threeSubEquator := by
  ext x
  constructor
  · intro hx
    rcases hx with hx | hx
    all_goals
      rcases hx with ⟨hx, hy⟩
      have hx' : x.1 = EuclideanSpace.single (2 : Fin 3) _ := hx
      change ((‖x.1‖ = 1 ∧ ‖x.2‖ ≤ 1) ∧ x.1 0 = 0) ∧ x.1 1 = 0
      rw [hx']
      simpa [EuclideanSpace.single, PiLp.norm_single, PiLp.single_apply,
        Metric.mem_closedBall, dist_zero_right] using hy
  · intro hx
    change ((‖x.1‖ = 1 ∧ ‖x.2‖ ≤ 1) ∧ x.1 0 = 0) ∧ x.1 1 = 0 at hx
    have hs := EuclideanSpace.real_norm_sq_eq x.1
    simp only [Fin.sum_univ_three] at hs
    have he : x.1 2 = -1 ∨ x.1 2 = 1 := by
      rw [hx.1.1.1] at hs
      change (1 : ℝ)^2 = (x.1 0)^2 + (x.1 1)^2 + (x.1 2)^2 at hs
      rw [hx.1.2, hx.2] at hs
      rcases le_total (x.1 2) 0 with h | h
      · left; nlinarith
      · right; nlinarith
    rcases he with he | he
    · left
      refine ⟨?_, ?_⟩
      · change x.1 = EuclideanSpace.single (2 : Fin 3) (-1 : ℝ)
        ext i
        fin_cases i <;> simp [EuclideanSpace.single, hx.1.2, hx.2, he]
      · simpa [Metric.mem_closedBall,dist_zero_right] using hx.1.1.2
    · right
      refine ⟨?_, ?_⟩
      · change x.1 = EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
        ext i
        fin_cases i <;> simp [EuclideanSpace.single, hx.1.2, hx.2, he]
      · simpa [Metric.mem_closedBall,dist_zero_right] using hx.1.1.2

theorem threeSlice_negative_subset : threeSlice (-1) ⊆ threeSubEquator :=
  threeSlices_union ▸ subset_union_left

theorem threeSlice_positive_subset : threeSlice 1 ⊆ threeSubEquator :=
  threeSlices_union ▸ subset_union_right

theorem threeSlice_differential_homotopy_equivalence (a : ℝ) :
    ∃ r : LashofFormalGermSSet.formal (E := Space) Space Space (threeSlice a) ⟶
        LashofRegularGermSSet.regular Space Space (threeSlice a),
      Nonempty (SSet.Homotopy
        (LashofFormalGermSSet.differential (E := Space) Space Space (threeSlice a) ≫ r) (𝟙 _)) ∧
      Nonempty (SSet.Homotopy
        (r ≫ LashofFormalGermSSet.differential (E := Space) Space Space (threeSlice a)) (𝟙 _)) :=
  LashofNormedCompactConvexDifferential.actual_compact_convex_differential_homotopy_equivalence
    finrank_space (threeSlice_compact a) (threeSlice_convex a)
    (EuclideanSpace.single (2 : Fin 3) a, (0 : Free)) (threeSlice_center_mem a)

/-- Actual comparison on the literal two-component secondary equator. -/
theorem threeSubEquator_differential_homotopy_equivalence :
    ThreeOriginalComparisonOn threeSubEquator :=
  LashofDisjointDifferentialComparison.differential_of_disjoint_closed_cover
    (threeSlice_compact (-1)).isClosed (threeSlice_compact 1).isClosed
    threeSlices_disjoint threeSlice_negative_subset threeSlice_positive_subset threeSlices_union
    (threeSlice_differential_homotopy_equivalence (-1))
    (threeSlice_differential_homotopy_equivalence 1)

end LashofOriginalHigherEquatorComparison
#print axioms LashofOriginalHigherEquatorComparison.threeSlices_union
#print axioms LashofOriginalHigherEquatorComparison.threeSlices_disjoint
#print axioms LashofOriginalHigherEquatorComparison.threeSlice_differential_homotopy_equivalence

#print axioms LashofOriginalHigherEquatorComparison.threeSubEquator_differential_homotopy_equivalence
