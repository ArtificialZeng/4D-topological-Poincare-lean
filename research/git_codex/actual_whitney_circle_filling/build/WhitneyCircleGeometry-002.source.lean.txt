import WhitneyCircleTarget
import Mathlib.Topology.Order.ProjIcc

noncomputable section
set_option autoImplicit false
open Set Function Topology Metric
open scoped unitInterval

namespace Poincare4D.ActualWhitneyCircle
universe u

theorem circle_coordinates (z : Circle) :
    (z : ℂ).re^2 + (z : ℂ).im^2 = 1 := by
  simpa only [Complex.normSq_apply,pow_two] using Circle.normSq_coe z

theorem circleTime_val (z : Circle) :
    (circleTime z : ℝ) = ((z : ℂ).re+1)/2 := by
  have hr : |(z : ℂ).re| ≤ 1 := by
    simpa using Complex.abs_re_le_norm (z : ℂ)
  have ht : ((z : ℂ).re+1)/2 ∈ Icc (0 : ℝ) 1 := by
    rcases abs_le.mp hr with ⟨hl,hu⟩
    constructor <;> linarith
  exact congrArg Subtype.val (Set.projIcc_of_mem (by norm_num) ht)

theorem continuous_circleTime : Continuous circleTime :=
  continuous_projIcc.comp
    (((Complex.continuous_re.comp continuous_subtype_val).add continuous_const).div_const 2)

theorem circleTime_endpoint_im_zero (z : Circle)
    (ht : circleTime z = 0 ∨ circleTime z = 1) : (z : ℂ).im = 0 := by
  have hcoord := circle_coordinates z
  have htime := circleTime_val z
  have hs : (z : ℂ).im^2 = 0 := by
    rcases ht with ht|ht <;> rw [ht] at htime <;> norm_num at htime <;> nlinarith
  exact sq_eq_zero_iff.mp hs

theorem circleTime_eq_of_im_zero (z : Circle) (hz : (z : ℂ).im = 0) :
    circleTime z = 0 ∨ circleTime z = 1 := by
  have hc := circle_coordinates z
  rw [hz] at hc
  have hr : (z : ℂ).re = -1 ∨ (z : ℂ).re = 1 := by
    have hh : ((z : ℂ).re+1)*((z : ℂ).re-1)=0 := by nlinarith
    rcases mul_eq_zero.mp hh with h|h
    · left; linarith
    · right; linarith
  rcases hr with hr|hr
  · left; apply Subtype.ext; rw [circleTime_val,hr]; norm_num
  · right; apply Subtype.ext; rw [circleTime_val,hr]; norm_num

theorem circle_eq_of_time_and_side (z w : Circle)
    (ht : circleTime z = circleTime w)
    (hside : 0 ≤ (z : ℂ).im ↔ 0 ≤ (w : ℂ).im) : z = w := by
  have hr : (z : ℂ).re = (w : ℂ).re := by
    have h := congrArg (fun t : unitInterval => (t : ℝ)) ht
    rw [circleTime_val,circleTime_val] at h
    linarith
  have hs : (z : ℂ).im^2 = (w : ℂ).im^2 := by
    have hz := circle_coordinates z
    have hw := circle_coordinates w
    rw [hr] at hz
    linarith
  have hi : (z : ℂ).im = (w : ℂ).im := by
    rcases (sq_eq_sq_iff_eq_or_eq_neg.mp hs) with h|h
    · exact h
    · by_cases hz : 0 ≤ (z : ℂ).im
      · have hw := hside.mp hz
        linarith
      · have hw : ¬0 ≤ (w : ℂ).im := fun hw => hz (hside.mpr hw)
        linarith
  exact Circle.ext (Complex.ext hr hi)

variable {V : Type u} [TopologicalSpace V] (A : CleanArcPair V)

/-- The upper semicircle follows the first actual arc and the lower follows
the second; their endpoint agreements are the only gluing input. -/
def circleMap : C(Circle,V) :=
  ⟨fun z => if 0 ≤ (z : ℂ).im then A.left (circleTime z) else A.right (circleTime z), by
    apply (A.left.continuous.comp continuous_circleTime).if_le
      (A.right.continuous.comp continuous_circleTime) continuous_const
      (Complex.continuous_im.comp continuous_subtype_val)
    intro z hz
    change A.left (circleTime z) = A.right (circleTime z)
    rcases circleTime_eq_of_im_zero z hz.symm with ht|ht
    · rw [ht]; exact A.start
    · rw [ht]; exact A.finish⟩

theorem circleMap_injective : Injective (circleMap A) := by
  intro z w he
  change (if 0 ≤ (z : ℂ).im then A.left (circleTime z) else A.right (circleTime z)) =
    (if 0 ≤ (w : ℂ).im then A.left (circleTime w) else A.right (circleTime w)) at he
  by_cases hz : 0 ≤ (z : ℂ).im <;> by_cases hw : 0 ≤ (w : ℂ).im
  · simp only [ite_eq_left hz,ite_eq_left hw] at he
    exact circle_eq_of_time_and_side z w (A.left_injective he) (iff_of_true hz hw)
  · simp only [ite_eq_left hz,ite_eq_right hw] at he
    rcases A.cross _ _ he with ⟨hs,ht⟩|⟨hs,ht⟩
    · exact False.elim (hw (circleTime_endpoint_im_zero w (Or.inl ht)).ge)
    · exact False.elim (hw (circleTime_endpoint_im_zero w (Or.inr ht)).ge)
  · simp only [ite_eq_right hz,ite_eq_left hw] at he
    rcases A.cross _ _ he.symm with ⟨hs,ht⟩|⟨hs,ht⟩
    · exact False.elim (hz (circleTime_endpoint_im_zero z (Or.inl ht)).ge)
    · exact False.elim (hz (circleTime_endpoint_im_zero z (Or.inr ht)).ge)
  · simp only [ite_eq_right hz,ite_eq_right hw] at he
    exact circle_eq_of_time_and_side z w (A.right_injective he) (iff_of_false hz hw)

theorem circleMap_isClosedEmbedding [T2Space V] : IsClosedEmbedding (circleMap A) :=
  (circleMap A).continuous.isClosedEmbedding (circleMap_injective A)

/-- Explicit points on the two semicircles, retaining the entire interval. -/
def semicirclePoint (t : unitInterval) (upper : Bool) : Circle :=
  ⟨⟨2*(t : ℝ)-1,if upper then Real.sqrt (1-(2*(t : ℝ)-1)^2)
      else -Real.sqrt (1-(2*(t : ℝ)-1)^2)⟩,by
    apply mem_sphere_zero_iff_norm.mpr
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [←Complex.normSq_eq_norm_sq]
    have hnonneg : 0 ≤ 1-(2*(t : ℝ)-1)^2 := by
      nlinarith [t.property.1,t.property.2]
    cases upper <;> simp only [Bool.false_eq_true,↓reduceIte,Complex.normSq_mk,
      neg_mul_neg] <;> nlinarith [Real.sq_sqrt hnonneg]⟩

theorem circleTime_semicirclePoint (t : unitInterval) (upper : Bool) :
    circleTime (semicirclePoint t upper) = t := by
  apply Subtype.ext
  rw [circleTime_val]
  change (2*(t : ℝ)-1+1)/2 = t
  ring

theorem circleMap_range : range (circleMap A) = range A.left ∪ range A.right := by
  apply subset_antisymm
  · rintro _ ⟨z,rfl⟩
    change (if 0 ≤ (z : ℂ).im then A.left (circleTime z) else A.right (circleTime z)) ∈ _
    split_ifs
    · exact Or.inl (mem_range_self _)
    · exact Or.inr (mem_range_self _)
  · rintro _ (⟨t,rfl⟩|⟨t,rfl⟩)
    · refine ⟨semicirclePoint t true,?_⟩
      change (if 0 ≤ Real.sqrt _ then _ else _) = _
      rw [ite_eq_left (Real.sqrt_nonneg _),circleTime_semicirclePoint]
    · refine ⟨semicirclePoint t false,?_⟩
      change (if 0 ≤ -Real.sqrt _ then _ else _) = _
      split_ifs with hz
      · rw [circleTime_semicirclePoint]
        have hi : ((semicirclePoint t false : Circle) : ℂ).im = 0 := by
          change -Real.sqrt _ = 0
          linarith [Real.sqrt_nonneg (1-(2*(t : ℝ)-1)^2)]
        have ht := circleTime_eq_of_im_zero (semicirclePoint t false) hi
        rw [circleTime_semicirclePoint] at ht
        rcases ht with ht|ht
        · rw [ht]; exact A.start
        · rw [ht]; exact A.finish
      · rw [circleTime_semicirclePoint]

end Poincare4D.ActualWhitneyCircle
