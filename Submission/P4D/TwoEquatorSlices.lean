import Submission.P4D.Port436
import Submission.P4D.Targets
import Submission.P4D.NormedCompactConvexDifferential

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
open Set Metric CategoryTheory

namespace LashofOriginalHigherEquatorComparison
open LashofTwoHandleGeometry
open LashofHigherHandleTargets

/-- The literal compact slice of the original product-norm source. -/
def twoSlice (a : ℝ) : Set Space :=
  {EuclideanSpace.single (1 : Fin 2) a} ×ˢ closedBall (0 : Plane) 1

theorem twoSlice_compact (a : ℝ) : IsCompact (twoSlice a) :=
  isCompact_singleton.prod (isCompact_closedBall _ _)

theorem twoSlice_convex (a : ℝ) : Convex ℝ (twoSlice a) :=
  (convex_singleton _).prod (convex_closedBall _ _)

theorem twoSlice_center_mem (a : ℝ) :
    (EuclideanSpace.single (1 : Fin 2) a, (0 : Plane)) ∈ twoSlice a := by
  simp [twoSlice]

theorem twoSlices_disjoint : Disjoint (twoSlice (-1)) (twoSlice 1) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  have h : EuclideanSpace.single (1 : Fin 2) (-1 : ℝ) =
      EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := hx.1.symm.trans hy.1
  have := congrArg (fun z : Plane => z 1) h
  norm_num [EuclideanSpace.single, PiLp.single_apply] at this

/-- Exact identification with the already-defined equator, not a substitute
sphere or transported formal model. -/
theorem twoSlices_union : twoSlice (-1) ∪ twoSlice 1 = twoEquator := by
  ext x
  constructor
  · intro hx
    rcases hx with hx | hx
    all_goals
      rcases hx with ⟨hx, hy⟩
      have hx' : x.1 = EuclideanSpace.single (1 : Fin 2) _ := hx
      change (‖x.1‖ = 1 ∧ ‖x.2‖ ≤ 1) ∧ x.1 0 = 0
      rw [hx']
      simpa [EuclideanSpace.single, PiLp.norm_single, PiLp.single_apply,
        Metric.mem_closedBall, dist_zero_right] using hy
  · intro hx
    change (‖x.1‖ = 1 ∧ ‖x.2‖ ≤ 1) ∧ x.1 0 = 0 at hx
    have hs := EuclideanSpace.real_norm_sq_eq x.1
    simp only [Fin.sum_univ_two] at hs
    have he : x.1 1 = -1 ∨ x.1 1 = 1 := by
      rw [hx.1.1] at hs
      change (1 : ℝ)^2 = (x.1 0)^2 + (x.1 1)^2 at hs
      rw [hx.2] at hs
      rcases le_total (x.1 1) 0 with h | h
      · left; nlinarith
      · right; nlinarith
    rcases he with he | he
    · left
      refine ⟨?_, ?_⟩
      · change x.1 = EuclideanSpace.single (1 : Fin 2) (-1 : ℝ)
        ext i
        fin_cases i <;> simp [EuclideanSpace.single, hx.2, he]
      · simpa [Metric.mem_closedBall,dist_zero_right] using hx.1.2
    · right
      refine ⟨?_, ?_⟩
      · change x.1 = EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
        ext i
        fin_cases i <;> simp [EuclideanSpace.single, hx.2, he]
      · simpa [Metric.mem_closedBall,dist_zero_right] using hx.1.2

theorem twoSlice_negative_subset : twoSlice (-1) ⊆ twoEquator :=
  twoSlices_union ▸ subset_union_left

theorem twoSlice_positive_subset : twoSlice 1 ⊆ twoEquator :=
  twoSlices_union ▸ subset_union_right

theorem twoSlice_differential_homotopy_equivalence (a : ℝ) :
    ∃ r : LashofFormalGermSSet.formal (E := Space) Space Space (twoSlice a) ⟶
        LashofRegularGermSSet.regular Space Space (twoSlice a),
      Nonempty (SSet.Homotopy
        (LashofFormalGermSSet.differential (E := Space) Space Space (twoSlice a) ≫ r) (𝟙 _)) ∧
      Nonempty (SSet.Homotopy
        (r ≫ LashofFormalGermSSet.differential (E := Space) Space Space (twoSlice a)) (𝟙 _)) :=
  LashofNormedCompactConvexDifferential.actual_compact_convex_differential_homotopy_equivalence
    finrank_space (twoSlice_compact a) (twoSlice_convex a)
    (EuclideanSpace.single (1 : Fin 2) a, (0 : Plane)) (twoSlice_center_mem a)

end LashofOriginalHigherEquatorComparison
#print axioms LashofOriginalHigherEquatorComparison.twoSlices_union
#print axioms LashofOriginalHigherEquatorComparison.twoSlices_disjoint
#print axioms LashofOriginalHigherEquatorComparison.twoSlice_differential_homotopy_equivalence
