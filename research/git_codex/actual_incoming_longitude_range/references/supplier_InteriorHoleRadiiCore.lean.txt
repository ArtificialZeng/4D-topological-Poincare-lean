import InteriorHoleRadiiTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualPureMarkedCutNextSpec
open Set Function Topology unitInterval
open GlobalSelfPlumbing (normalRadius portRadius)
open ThreeStageMeridian (meridianRadius faceRadius)

private theorem radii_numbers :
    normalRadius = 1/8 ∧ portRadius = 1/4 ∧ meridianRadius = 1/16 ∧ faceRadius = 3/16 :=
  ThreeStageMeridian.radii_val

theorem interiorHoleRadii_continuous (b : Bool) : Continuous (interiorHoleRadii b) := by
  cases b
  · change Continuous (fun t : ℝ =>
      (max (7/64) (portRadius-2*(portRadius-7/64)*t),
       max meridianRadius (meridianRadius+2*(faceRadius-meridianRadius)*(t-1/2))))
    fun_prop
  · change Continuous (fun t : ℝ =>
      ((1-t)*portRadius+t*faceRadius, (1-t)*meridianRadius+t*(7/64)))
    fun_prop

theorem interiorHoleRadii_start (b : Bool) :
    interiorHoleRadii b 0 = (portRadius,meridianRadius) := by
  obtain ⟨hn,hp,hm,hf⟩ := radii_numbers
  cases b <;> norm_num [interiorHoleRadii,hp,hm,hf]

theorem interiorHoleRadii_end_false : interiorHoleRadii false 1 = (7/64,faceRadius) := by
  obtain ⟨hn,hp,hm,hf⟩ := radii_numbers
  norm_num [interiorHoleRadii,hp,hm,hf]

theorem interiorHoleRadii_end_true : interiorHoleRadii true 1 = (faceRadius,7/64) := by
  simp [interiorHoleRadii]

theorem interiorHoleRadii_bounds (b : Bool) (t : I) :
    (0 < (interiorHoleRadii b t).1 ∧ 0 < (interiorHoleRadii b t).2) ∧
    (‖(interiorHoleRadii b t).1‖ ≤ portRadius ∧ ‖(interiorHoleRadii b t).2‖ ≤ portRadius) ∧
    ((interiorHoleRadii b t).1 < normalRadius ∨
      (interiorHoleRadii b t).2 < normalRadius) := by
  obtain ⟨hn,hp,hm,hf⟩ := radii_numbers
  have ht0 := t.2.1
  have ht1 := t.2.2
  cases b
  · simp only [interiorHoleRadii, Bool.false_eq_true, ↓reduceIte,hp,hm,hf,hn]
    have hpos1 : (0:ℝ) < max (7/64) (1/4-2*(1/4-7/64)*(t:ℝ)) :=
      lt_max_of_lt_left (by norm_num)
    have hpos2 : (0:ℝ) < max (1/16) (1/16+2*(3/16-1/16)*((t:ℝ)-1/2)) :=
      lt_max_of_lt_left (by norm_num)
    refine ⟨⟨hpos1,hpos2⟩,⟨?_,?_⟩,?_⟩
    · rw [Real.norm_of_nonneg hpos1.le]
      apply max_le <;> nlinarith
    · rw [Real.norm_of_nonneg hpos2.le]
      apply max_le <;> nlinarith
    · by_cases ht : (t:ℝ) ≤ 1/2
      · right
        rw [max_eq_left (by linarith : (1:ℝ)/16+2*(3/16-1/16)*((t:ℝ)-1/2) ≤ 1/16)]
        norm_num
      · left
        rw [max_eq_left (by linarith : (1:ℝ)/4-2*(1/4-7/64)*(t:ℝ) ≤ 7/64)]
        norm_num
  · simp only [interiorHoleRadii, ↓reduceIte,hp,hm,hf,hn]
    have hpos1 : 0 < (1-(t:ℝ))*(1/4)+(t:ℝ)*(3/16) := by nlinarith
    have hpos2 : 0 < (1-(t:ℝ))*(1/16)+(t:ℝ)*(7/64) := by nlinarith
    refine ⟨⟨hpos1,hpos2⟩,⟨?_,?_⟩,Or.inr ?_⟩
    · rw [Real.norm_of_nonneg hpos1.le]; nlinarith
    · rw [Real.norm_of_nonneg hpos2.le]; nlinarith
    · nlinarith

theorem interiorHoleRadiiTarget_holds : interiorHoleRadiiTarget :=
  ⟨interiorHoleRadii_continuous, interiorHoleRadii_start,
    interiorHoleRadii_end_false, interiorHoleRadii_end_true, interiorHoleRadii_bounds⟩

#print axioms interiorHoleRadiiTarget_holds
end Poincare4D.ActualPureMarkedCutNextSpec
