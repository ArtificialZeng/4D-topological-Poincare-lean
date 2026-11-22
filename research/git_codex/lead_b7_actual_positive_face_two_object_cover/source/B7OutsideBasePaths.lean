import B7PositiveFaceReads
import Mathlib.Analysis.Normed.Module.Connected

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Topology unitInterval Metric
namespace Poincare4D.B7PositiveFaceCover

open B7PositiveRoot
open GlobalSelfPlumbing (Plane normalRadius portRadius)
open FiniteKinkPorts (Base outerRadius center)

private theorem real_rank_plane : 1 < Module.rank ℝ Plane := by
  rw [Complex.rank_real_complex]
  norm_num

private theorem sq_norm_plane (z : Plane) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

private def capHeight (n : ℕ) (z : Plane) : ℝ :=
  Real.sqrt ((outerRadius n)^2 - z.re^2)

private theorem capHeight_sq {n : ℕ} (z : Base n) :
    capHeight n z.val ^ 2 = (outerRadius n)^2 - z.val.re^2 := by
  have hz := mem_closedBall_zero_iff.mp z.2.1
  have hz' := sq_le_sq₀ (norm_nonneg z.val) (FiniteKinkPorts.outerRadius_pos n).le |>.mpr hz
  rw [sq_norm_plane] at hz'
  unfold capHeight
  rw [Real.sq_sqrt (by nlinarith [sq_nonneg z.val.im])]

private theorem abs_im_le_height {n : ℕ} (z : Base n) :
    |z.val.im| ≤ capHeight n z.val := by
  apply (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp
  change |z.val.im| ^ 2 ≤ capHeight n z.val ^ 2
  rw [sq_abs, capHeight_sq z]
  have hz := mem_closedBall_zero_iff.mp z.2.1
  have hz' := (sq_le_sq₀ (norm_nonneg z.val) (FiniteKinkPorts.outerRadius_pos n).le).mpr hz
  rw [sq_norm_plane] at hz'
  linarith

private def heightAlong {n : ℕ} (z : Base n) (t : I) : ℝ :=
  (1-(t : ℝ))*|z.val.im| + (t : ℝ)*capHeight n z.val

private theorem heightAlong_bounds {n : ℕ} (z : Base n) (t : I) :
    |z.val.im| ≤ heightAlong z t ∧ heightAlong z t ≤ capHeight n z.val := by
  have h := abs_im_le_height z
  have h₁ := mul_le_mul_of_nonneg_left h t.2.1
  have h₂ := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr t.2.2)
  unfold heightAlong
  constructor <;> linarith

private def verticalPoint {n : ℕ} (z : Base n) (t : I) : Plane :=
  ⟨z.val.re, if 0 ≤ z.val.im then heightAlong z t else -heightAlong z t⟩

private theorem verticalPoint_im_sq {n : ℕ} (z : Base n) (t : I) :
    (verticalPoint z t).im ^ 2 = heightAlong z t ^ 2 := by
  change (if 0 ≤ z.val.im then heightAlong z t else -heightAlong z t) ^ 2 = _
  split <;> ring

private theorem verticalPoint_zero {n : ℕ} (z : Base n) : verticalPoint z 0 = z.val := by
  refine Complex.ext rfl ?_
  have h : heightAlong z 0 = |z.val.im| := by
    change (1-(0:ℝ))*|z.val.im| + (0:ℝ)*capHeight n z.val = _
    ring
  change (if 0 ≤ z.val.im then heightAlong z 0 else -heightAlong z 0) = _
  rw [h]
  split_ifs with hsign
  · exact abs_of_nonneg hsign
  · rw [abs_of_neg (lt_of_not_ge hsign), neg_neg]

private theorem continuous_verticalPoint {n : ℕ} (z : Base n) : Continuous (verticalPoint z) := by
  have h : Continuous (heightAlong z) := by unfold heightAlong; fun_prop
  have hr : Continuous (fun _ : I => z.val.re) := continuous_const
  have hv : Continuous (fun t : I =>
      if 0 ≤ z.val.im then heightAlong z t else -heightAlong z t) := by
    by_cases hs : 0 ≤ z.val.im
    · simpa only [ite_eq_left hs] using h
    · simp only [ite_eq_right hs]
      change Continuous (-heightAlong z)
      exact h.neg
  exact Complex.equivRealProdCLM.symm.continuous.comp (hr.prodMk hv)

private theorem verticalPoint_mem {n : ℕ} (z : Base n) (t : I) :
    verticalPoint z t ∈ FiniteKinkPorts.outsideBase n := by
  have hb := heightAlong_bounds z t
  have hh : 0 ≤ heightAlong z t := (abs_nonneg _).trans hb.1
  constructor
  · apply mem_closedBall_zero_iff.mpr
    apply (sq_le_sq₀ (norm_nonneg _) (FiniteKinkPorts.outerRadius_pos n).le).mp
    have hu := (sq_le_sq₀ hh (Real.sqrt_nonneg _)).mpr hb.2
    change heightAlong z t ^ 2 ≤ capHeight n z.val ^ 2 at hu
    rw [capHeight_sq z] at hu
    rw [sq_norm_plane, verticalPoint_im_sq]
    change z.val.re^2 + heightAlong z t^2 ≤ (outerRadius n)^2
    linarith
  · intro hm
    obtain ⟨a, ha⟩ := mem_iUnion.mp hm
    have hnot : z.val ∉ ball (center a) portRadius :=
      fun hz => z.2.2 (mem_iUnion.mpr ⟨a,hz⟩)
    have hdist : dist z.val (center a) ≤ dist (verticalPoint z t) (center a) := by
      rw [dist_eq_norm, dist_eq_norm]
      apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      have hi : (center a).im = 0 := by simp [FiniteKinkPorts.center]
      have hr : (verticalPoint z t).re = z.val.re := rfl
      have hl := (sq_le_sq₀ (abs_nonneg z.val.im) hh).mpr hb.1
      rw [sq_abs] at hl
      simp only [sq_norm_plane, Complex.sub_re, Complex.sub_im, hi, sub_zero, hr,
        verticalPoint_im_sq]
      linarith
    exact hnot (mem_ball.mpr (hdist.trans_lt (mem_ball.mp ha)))

private theorem verticalPoint_one_norm {n : ℕ} (z : Base n) :
    ‖verticalPoint z 1‖ = outerRadius n := by
  have h : heightAlong z 1 = capHeight n z.val := by
    change (1-(1:ℝ))*|z.val.im| + (1:ℝ)*capHeight n z.val = _
    ring
  have hn : ‖verticalPoint z 1‖ ^ 2 = (outerRadius n)^2 := by
    rw [sq_norm_plane, verticalPoint_im_sq, h, capHeight_sq z]
    change z.val.re^2 + ((outerRadius n)^2-z.val.re^2) = _
    ring
  exact le_antisymm ((sq_le_sq₀ (norm_nonneg _) (FiniteKinkPorts.outerRadius_pos n).le).mp hn.le)
    ((sq_le_sq₀ (FiniteKinkPorts.outerRadius_pos n).le (norm_nonneg _)).mp hn.ge)

def outerCircleIntoBase (n : ℕ) (z : sphere (0 : Plane) (outerRadius n)) : Base n :=
  ⟨z.val, FiniteKinkPorts.outer_band_mem_base (mem_sphere_zero_iff_norm.mp z.2).le (by
    rw [mem_sphere_zero_iff_norm.mp z.2]
    dsimp [FiniteKinkPorts.bandRadius,outerRadius]
    linarith)⟩

private def verticalEnd {n : ℕ} (z : Base n) : sphere (0 : Plane) (outerRadius n) :=
  ⟨verticalPoint z 1,mem_sphere_zero_iff_norm.mpr (verticalPoint_one_norm z)⟩

private def pathToOuterCircle {n : ℕ} (z : Base n) : Path z (outerCircleIntoBase n (verticalEnd z)) where
  toFun t := ⟨verticalPoint z t,verticalPoint_mem z t⟩
  continuous_toFun := (continuous_verticalPoint z).subtype_mk _
  source' := Subtype.ext (verticalPoint_zero z)
  target' := rfl

theorem outsideBase_joined {n : ℕ} (z w : Base n) : Joined z w := by
  let : PathConnectedSpace ↥(sphere (0 : Plane) (outerRadius n)) :=
    isPathConnected_iff_pathConnectedSpace.mp
      (isPathConnected_sphere real_rank_plane _ (FiniteKinkPorts.outerRadius_pos n).le)
  have h := (PathConnectedSpace.joined (verticalEnd z) (verticalEnd w)).map
    (show Continuous (outerCircleIntoBase n) from continuous_subtype_val.subtype_mk _)
  exact (show Joined z _ from ⟨pathToOuterCircle z⟩).trans
    (h.trans (show Joined w _ from ⟨pathToOuterCircle w⟩).symm)

theorem outsideRim_joined {n : ℕ} (z w : OutsideRim n) : Joined z w := by
  let : PathConnectedSpace ↥(sphere (0 : Plane) normalRadius) :=
    isPathConnected_iff_pathConnectedSpace.mp
      (isPathConnected_sphere real_rank_plane _ (by norm_num [normalRadius]))
  exact ⟨(outsideBase_joined z.1 w.1).somePath.prod (PathConnectedSpace.joined z.2 w.2).somePath⟩

end Poincare4D.B7PositiveFaceCover
