import Poincare4D.GlobalPlumbingCore
import Mathlib.Tactic

/-!
The two proposed zeros, their actual positions in the source disk and outside
piece, and the exact quadratic zero set.  No framing invariant is asserted.
-/

noncomputable section

open Set Metric Topology
open Poincare4D.GlobalSelfPlumbing

namespace Poincare4D.NormalSectionZeros

def zeroPoint (b : Bool) : Plane :=
  if b then (3 / 2 : ℂ) * Complex.I else -(3 / 2 : ℂ) * Complex.I

@[simp] theorem zeroPoint_re (b : Bool) : (zeroPoint b).re = 0 := by
  cases b <;> norm_num [zeroPoint]

@[simp] theorem zeroPoint_im (b : Bool) : (zeroPoint b).im = if b then 3 / 2 else -3 / 2 := by
  cases b <;> norm_num [zeroPoint]

@[simp] theorem norm_zeroPoint (b : Bool) : ‖zeroPoint b‖ = 3 / 2 := by
  cases b <;> norm_num [zeroPoint, norm_mul]

theorem zeroPoint_injective : Function.Injective zeroPoint := by
  intro b c h
  cases b <;> cases c <;> try rfl
  all_goals have hi := congrArg Complex.im h; norm_num [zeroPoint] at hi

theorem zeroPoint_quadratic (b : Bool) : (zeroPoint b)^2 + (9 / 4 : Plane) = 0 := by
  cases b <;> norm_num [zeroPoint, mul_pow, Complex.I_sq]

theorem quadratic_factorization (z : Plane) :
    z^2 + (9 / 4 : Plane) = (z - zeroPoint true) * (z - zeroPoint false) := by
  simp only [zeroPoint, Bool.false_eq_true, ↓reduceIte]
  calc
    z^2 + (9 / 4 : Plane) = z^2 - ((3 / 2 : ℂ) * Complex.I)^2 := by
      norm_num [mul_pow, Complex.I_sq]
    _ = (z - (3 / 2 : ℂ) * Complex.I) * (z - -(3 / 2 : ℂ) * Complex.I) := by ring

theorem quadratic_eq_zero_iff (z : Plane) :
    z^2 + (9 / 4 : Plane) = 0 ↔ z = zeroPoint false ∨ z = zeroPoint true := by
  rw [quadratic_factorization, mul_eq_zero]
  constructor
  · rintro (h | h)
    · exact Or.inr (sub_eq_zero.mp h)
    · exact Or.inl (sub_eq_zero.mp h)
  · rintro (h | h)
    · exact Or.inr (sub_eq_zero.mpr h)
    · exact Or.inl (sub_eq_zero.mpr h)

theorem zeroPoint_far_from_center (b c : Bool) :
    3 / 2 ≤ dist (zeroPoint b) (center c) := by
  have h := Complex.abs_im_le_norm (zeroPoint b - center c)
  have hc : (center c).im = 0 := by cases c <;> norm_num [GlobalSelfPlumbing.center]
  rw [dist_eq_norm]
  cases b <;> norm_num [Complex.sub_im, hc, zeroPoint] at h ⊢ <;> exact h

theorem zeroPoint_mem_sourceInterior (b : Bool) : zeroPoint b ∈ ball (0 : Plane) 3 := by
  rw [mem_ball_zero_iff, norm_zeroPoint]
  norm_num

def zeroSource (b : Bool) : Poincare4D.GlobalPlumbingCore.SourceDisk :=
  ⟨zeroPoint b, ball_subset_closedBall (zeroPoint_mem_sourceInterior b)⟩

theorem zeroPoint_before_retainedCollar (b : Bool) : ‖zeroPoint b‖ < 2 := by
  rw [norm_zeroPoint]
  norm_num

theorem zeroPoint_mem_outsideBase (b : Bool) : zeroPoint b ∈ outsideBase := by
  refine ⟨(zeroSource b).property, ?_⟩
  rintro (h | h)
  · have hd := zeroPoint_far_from_center b false
    have hl := mem_ball.mp h
    norm_num [GlobalSelfPlumbing.center, portRadius] at hd hl
    linarith
  · have hd := zeroPoint_far_from_center b true
    have hl := mem_ball.mp h
    norm_num [GlobalSelfPlumbing.center, portRadius] at hd hl
    linarith

theorem zeroSource_mem_outerPiece (b : Bool) :
    zeroSource b ∈ Poincare4D.GlobalPlumbingCore.outerPiece :=
  zeroPoint_mem_outsideBase b

theorem near_zeroPoint_norm {b : Bool} {z : Plane}
    (hz : z ∈ ball (zeroPoint b) (1 / 8)) : ‖z‖ < 7 / 4 := by
  have hn := norm_add_le (z - zeroPoint b) (zeroPoint b)
  have hsum : z - zeroPoint b + zeroPoint b = z := by abel
  rw [hsum, norm_zeroPoint] at hn
  have hd := mem_ball.mp hz
  rw [dist_eq_norm] at hd
  linarith

theorem near_zeroPoint_far_from_center {b : Bool} {z : Plane}
    (hz : z ∈ ball (zeroPoint b) (1 / 8)) (c : Bool) : 1 / 2 < dist z (center c) := by
  have ht := dist_triangle (zeroPoint b) z (center c)
  have hf := zeroPoint_far_from_center b c
  have hd := mem_ball.mp hz
  rw [dist_comm (zeroPoint b) z] at ht
  linarith

theorem near_zeroPoint_mem_outsideBase {b : Bool} {z : Plane}
    (hz : z ∈ ball (zeroPoint b) (1 / 8)) :
    z ∈ outsideBase ∧ ‖z‖ < 2 := by
  have hn := near_zeroPoint_norm hz
  refine ⟨⟨mem_closedBall_zero_iff.mpr (by linarith), ?_⟩, by linarith⟩
  rintro (h | h)
  · have hf := near_zeroPoint_far_from_center hz false
    have hl := mem_ball.mp h
    norm_num [GlobalSelfPlumbing.center, portRadius] at hf hl
    linarith
  · have hf := near_zeroPoint_far_from_center hz true
    have hl := mem_ball.mp h
    norm_num [GlobalSelfPlumbing.center, portRadius] at hf hl
    linarith

end Poincare4D.NormalSectionZeros
