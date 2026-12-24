import Submission.P4D.Port436
import Submission.P4D.ThreeEquatorTargets
import Submission.P4D.OriginalHalfRestrictionFibration

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
set_option autoImplicit false
open Set Topology Metric
open scoped RealInnerProductSpace
open LashofOriginalHigherEquatorComparison LashofHigherHandleTargets
open LashofThreeHandleGeometry LashofCompactNormalThickening

namespace LashofThreeEquatorCoordinates

abbrev Plane := LashofTwoHandleGeometry.Plane

def tail (x : Side) : Plane := WithLp.toLp 2 (fun i => x i.succ)

def split : Side ≃ₜ (Plane × ℝ) where
  toFun x := (tail x,x 0)
  invFun z := WithLp.toLp 2 (Fin.cons z.2 z.1)
  left_inv x := by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  right_inv z := by apply Prod.ext; ext i; rfl; rfl
  continuous_toFun :=
    ((PiLp.continuous_toLp 2 _).comp (by
      apply continuous_pi; intro i
      exact PiLp.continuous_apply 2 _ i.succ)).prodMk (PiLp.continuous_apply 2 _ 0)
  continuous_invFun := by
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact continuous_snd
    · exact (PiLp.continuous_apply 2 _ j).comp continuous_fst

def coordinates : Space ≃ₜ (Plane × (ℝ × Free)) :=
  (split.prodCongr (Homeomorph.refl Free)).trans (Homeomorph.prodAssoc Plane ℝ Free)

@[simp] theorem coordinates_apply (x : Space) : coordinates x = (tail x.1,(x.1 0,x.2)) := rfl

/-- The original three-dimensional norm is the actual two-dimensional tail
norm on x₀=0; this is not a replacement norm on the ambient product. -/
theorem tail_norm_of_zero {x : Side} (hx : x 0 = 0) : ‖tail x‖ = ‖x‖ := by
  have hs : ‖x‖ ^ 2 = ‖tail x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ]
    simp only [tail,hx,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_add]
  nlinarith [norm_nonneg x,norm_nonneg (tail x)]

private theorem image_preimage (S : Set (Plane × (ℝ × Free))) :
    coordinates '' (coordinates ⁻¹' S) = S := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact hy
  · intro hx
    exact ⟨coordinates.symm x,by simpa using hx,coordinates.apply_symm_apply x⟩

/-- Exact carrier image of the negative second-coordinate half. -/
theorem image_negative : coordinates '' threeSecondNegative =
    thin (LashofAmbientStereographicChart.hemisphere (v:=LashofOriginalHigherHalves.twoPole))
      (closedBall (0:Free) 1) := by
  have hp : coordinates ⁻¹' thin
      (LashofAmbientStereographicChart.hemisphere (v:=LashofOriginalHigherHalves.twoPole))
      (closedBall (0:Free) 1) = threeSecondNegative := by
    ext x
    simp only [thin,mem_preimage,coordinates_apply,mem_prod,mem_closedBall_zero_iff,mem_singleton_iff]
    change (‖tail x.1‖ = 1 ∧ _ ≤ 0) ∧ (x.1 0 = 0 ∧ ‖x.2‖ ≤ 1) ↔
      ((‖x.1‖ = 1 ∧ ‖x.2‖ ≤ 1) ∧ x.1 0 = 0) ∧ x.1 1 ≤ 0
    rw [LashofOriginalHigherHalves.twoPole,EuclideanSpace.inner_single_left]
    simp only [map_one,one_mul]
    change (‖tail x.1‖ = 1 ∧ x.1 1 ≤ 0) ∧ (x.1 0 = 0 ∧ ‖x.2‖ ≤ 1) ↔ _
    constructor
    · intro hx
      exact ⟨⟨⟨(tail_norm_of_zero hx.2.1).symm.trans hx.1.1,hx.2.2⟩,hx.2.1⟩,hx.1.2⟩
    · intro hx
      exact ⟨⟨(tail_norm_of_zero hx.1.2).trans hx.1.1.1,hx.2⟩,hx.1.2,hx.1.1.2⟩
  rw [← hp]
  exact image_preimage _

/-- Exact carrier image of the positive second-coordinate half. -/
theorem image_positive : coordinates '' threeSecondPositive =
    thin (LashofAmbientStereographicChart.hemisphere (v:=-LashofOriginalHigherHalves.twoPole))
      (closedBall (0:Free) 1) := by
  have hp : coordinates ⁻¹' thin
      (LashofAmbientStereographicChart.hemisphere (v:=-LashofOriginalHigherHalves.twoPole))
      (closedBall (0:Free) 1) = threeSecondPositive := by
    ext x
    simp only [thin,mem_preimage,coordinates_apply,mem_prod,mem_closedBall_zero_iff,mem_singleton_iff]
    change (‖tail x.1‖ = 1 ∧ _ ≤ 0) ∧ (x.1 0 = 0 ∧ ‖x.2‖ ≤ 1) ↔
      ((‖x.1‖ = 1 ∧ ‖x.2‖ ≤ 1) ∧ x.1 0 = 0) ∧ 0 ≤ x.1 1
    rw [inner_neg_left,LashofOriginalHigherHalves.twoPole,EuclideanSpace.inner_single_left]
    simp only [map_one,one_mul,neg_nonpos]
    change (‖tail x.1‖ = 1 ∧ 0 ≤ x.1 1) ∧ (x.1 0 = 0 ∧ ‖x.2‖ ≤ 1) ↔ _
    constructor
    · intro hx
      exact ⟨⟨⟨(tail_norm_of_zero hx.2.1).symm.trans hx.1.1,hx.2.2⟩,hx.2.1⟩,hx.1.2⟩
    · intro hx
      exact ⟨⟨(tail_norm_of_zero hx.1.2).trans hx.1.1.1,hx.2⟩,hx.1.2,hx.1.1.2⟩
  rw [← hp]
  exact image_preimage _

/-- Both signed poles give the same actual subequator image. -/
theorem image_subequator : coordinates '' threeSubEquator =
    thin (LashofAmbientStereographicChart.equator (v:=LashofOriginalHigherHalves.twoPole))
      (closedBall (0:Free) 1) := by
  have hp : coordinates ⁻¹' thin
      (LashofAmbientStereographicChart.equator (v:=LashofOriginalHigherHalves.twoPole))
      (closedBall (0:Free) 1) = threeSubEquator := by
    ext x
    simp only [thin,mem_preimage,coordinates_apply,mem_prod,mem_closedBall_zero_iff,mem_singleton_iff]
    change (‖tail x.1‖ = 1 ∧ _ = 0) ∧ (x.1 0 = 0 ∧ ‖x.2‖ ≤ 1) ↔
      ((‖x.1‖ = 1 ∧ ‖x.2‖ ≤ 1) ∧ x.1 0 = 0) ∧ x.1 1 = 0
    rw [LashofOriginalHigherHalves.twoPole,EuclideanSpace.inner_single_left]
    simp only [map_one,one_mul]
    change (‖tail x.1‖ = 1 ∧ x.1 1 = 0) ∧ (x.1 0 = 0 ∧ ‖x.2‖ ≤ 1) ↔ _
    constructor
    · intro hx
      exact ⟨⟨⟨(tail_norm_of_zero hx.2.1).symm.trans hx.1.1,hx.2.2⟩,hx.2.1⟩,hx.1.2⟩
    · intro hx
      exact ⟨⟨(tail_norm_of_zero hx.1.2).trans hx.1.1.1,hx.2⟩,hx.1.2,hx.1.1.2⟩
  rw [← hp]
  exact image_preimage _

theorem equator_neg (v : Plane) : LashofAmbientStereographicChart.equator (v:=-v) =
    LashofAmbientStereographicChart.equator (v:=v) := by
  ext x
  simp only [LashofAmbientStereographicChart.equator,mem_ofPred_eq,inner_neg_left,neg_eq_zero]

#print axioms tail
#print axioms split
#print axioms coordinates
#print axioms coordinates_apply
#print axioms tail_norm_of_zero
#print axioms image_preimage
#print axioms image_negative
#print axioms image_positive
#print axioms image_subequator
#print axioms equator_neg
end LashofThreeEquatorCoordinates
