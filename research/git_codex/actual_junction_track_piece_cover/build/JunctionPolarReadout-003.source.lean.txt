import JunctionEndpointCoords
import JunctionBlowupIFT
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualJunctionTrackPieceCover
open Set Metric Topology
open ThreeStageSmoothAtlas

def polarComplex (j : Bool) (q : ℂ × ℂ) : ℂ := ⟨jSide j*(q.1.re-jTau j),-q.1.im⟩
def polarReadout (j : Bool) (q : ℂ × ℂ) : ℂ × ℂ :=
  (⟨‖polarComplex j q‖,(polarComplex j q).arg⟩,q.2)
def angularAxis (A : ℝ) : ℂ × ℂ := (⟨0,A⟩,0)

theorem polarReadout_nonneg (j : Bool) (q : ℂ × ℂ) : 0 ≤ (polarReadout j q).1.re := norm_nonneg _

theorem polarReadout_angle (j : Bool) (q : ℂ × ℂ) (h : q.1.im ≤ 0) :
    (polarReadout j q).1.im ∈ Icc (0:ℝ) Real.pi :=
  ⟨Complex.arg_nonneg_iff.mpr (neg_nonneg.mpr h),Complex.arg_le_pi _⟩

/-- Exact polar reconstruction, including the zero vector and both axis edges. -/
theorem polarReadout_reconstruct (j : Bool) (q : ℂ × ℂ) :
    blowSource j (polarReadout j q) = q := by
  apply Prod.ext
  · apply Complex.ext
    · change jTau j+jSide j*‖polarComplex j q‖*Real.cos (polarComplex j q).arg=q.1.re
      rw [mul_assoc,Complex.norm_mul_cos_arg]
      cases j <;> simp [polarComplex,jSide,jTau]
    · change -‖polarComplex j q‖*Real.sin (polarComplex j q).arg=q.1.im
      rw [neg_mul,Complex.norm_mul_sin_arg]
      simp [polarComplex]
  · rfl

theorem polarComplex_norm_bound (j : Bool) (q : ℂ × ℂ) :
    ‖polarComplex j q‖ ≤ 2*dist q (endpointCoord j 0) := by
  have hfst : ‖q.1-(jTau j:ℂ)‖ ≤ dist q (endpointCoord j 0) := by
    rw [←dist_eq_norm,Prod.dist_eq]
    have he : (endpointCoord j 0).1=(jTau j:ℂ) := by
      apply Complex.ext <;> simp [endpointCoord]
    rw [he]
    exact le_max_left _ _
  have hre : |q.1.re-jTau j| ≤ dist q (endpointCoord j 0) :=
    calc |q.1.re-jTau j| ≤ ‖q.1-(jTau j:ℂ)‖ := by simpa using Complex.abs_re_le_norm (q.1-(jTau j:ℂ))
         _ ≤ dist q (endpointCoord j 0) := hfst
  have him : |q.1.im| ≤ dist q (endpointCoord j 0) :=
    calc |q.1.im| ≤ ‖q.1-(jTau j:ℂ)‖ := by simpa using Complex.abs_im_le_norm (q.1-(jTau j:ℂ))
         _ ≤ dist q (endpointCoord j 0) := hfst
  have hn := Complex.norm_le_abs_re_add_abs_im (polarComplex j q)
  have hside : |jSide j|=1 := by cases j <;> norm_num [jSide]
  simp only [polarComplex,abs_mul,hside,one_mul,abs_neg] at hn
  change ‖polarComplex j q‖ ≤ |q.1.re-jTau j|+|q.1.im| at hn
  linarith

theorem polarReadout_dist_bound (j : Bool) (q : ℂ × ℂ) :
    dist (polarReadout j q) (angularAxis (polarReadout j q).1.im) ≤
      2*dist q (endpointCoord j 0) := by
  have hf : dist (polarReadout j q).1 (angularAxis (polarReadout j q).1.im).1 = ‖polarComplex j q‖ := by
    rw [dist_eq_norm]
    have he : (polarReadout j q).1-(angularAxis (polarReadout j q).1.im).1 = (‖polarComplex j q‖:ℂ) := by
      apply Complex.ext <;> simp [polarReadout,angularAxis]
    rw [he,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
  have hs : dist (polarReadout j q).2 (angularAxis (polarReadout j q).1.im).2 ≤ dist q (endpointCoord j 0) := by
    change dist q.2 0 ≤ max (dist q.1 (endpointCoord j 0).1) (dist q.2 (endpointCoord j 0).2)
    simpa [endpointCoord] using le_max_right (dist q.1 (endpointCoord j 0).1) (dist q.2 (0:ℂ))
  rw [Prod.dist_eq,hf]
  exact max_le (polarComplex_norm_bound j q) (by linarith [dist_nonneg (x:=q) (y:=endpointCoord j 0)])

end Poincare4D.ActualJunctionTrackPieceCover
#print axioms Poincare4D.ActualJunctionTrackPieceCover.polarReadout_reconstruct
#print axioms Poincare4D.ActualJunctionTrackPieceCover.polarReadout_dist_bound
