import A9XStrictCoreRank4
import A9XNegativeA93

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
open Set Topology Metric
open scoped Manifold ContDiff
namespace Poincare4D.A9X
open PlacementContractR3 Thm51Rows34 Thm51Rows34.R2
open FiniteBranchingPlumbingTower (LevelTree PortIndex)

private theorem circleExp_im (θ : ℝ) : (Circle.exp θ : ℂ).im = Real.sin θ := by
  rw [Circle.coe_exp,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
  simp
  exact (congrArg Complex.re (Complex.ofReal_sin θ)).symm

theorem leftTerminalRaw_corner_inequality_reversed (u : unitInterval)
    {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < bendWidth u.val) :
    (leftTerminalRaw (u.val,s)).1.im - (leftTerminalRaw (u.val,s)).2.im < 0 := by
  have hw := hs₀.trans hs₁
  let θ := Real.pi/2 + bendPositive (bendWidth u.val) s
  have hP : bendPositive (bendWidth u.val) s < s := by
    rw [bendPositive,ite_eq_left hw]
    apply mul_lt_of_lt_one_right hs₀
    apply Real.smoothTransition.lt_one_of_lt_one
    exact (div_lt_one (by positivity)).mpr (by linarith)
  have hP₀ : 0 ≤ bendPositive (bendWidth u.val) s := by
    rw [bendPositive,ite_eq_left hw]
    exact mul_nonneg hs₀.le (Real.smoothTransition.nonneg _)
  have ht : 0 < Real.sin θ := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · dsimp [θ]; linarith [Real.pi_pos]
    · dsimp [θ]
      linarith [Real.two_le_pi,(bendWidth_bounds u).2.1,u.property.2]
  have hn : (2-u.val)*(bendPositive (bendWidth u.val) s-s) < 0 :=
    mul_neg_of_pos_of_neg (by linarith [u.property.2]) (sub_neg.mpr hP)
  have he : (leftTerminalRaw (u.val,s)).1.im - (leftTerminalRaw (u.val,s)).2.im =
      ((2-u.val)*(bendPositive (bendWidth u.val) s-s)) * Real.sin θ := by
    simp only [leftTerminalRaw,leftBendRaw,leftBendAngle,leftBendRadius,movingBendPositive,sub_self,zero_mul,one_mul,zero_add,
      Complex.real_smul,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,
      circleExp_im]
    change _ = _ * Real.sin (Real.pi/2 + bendPositive (bendWidth u.val) s)
    ring
  rw [he]
  exact mul_neg_of_neg_of_pos hn ht

/-- The terminal germ violates a supporting inequality of the old exact
image at arbitrarily small positive parameters on the same cylinder slice. -/
theorem negativeLeftRoundedCore_breaks_corner {Q : LevelTree} (a : PortIndex Q 1)
    (hb : Q.sign 1 a.1 a.2 = true) (S : SmoothStage Q 2)
    (u : unitInterval) (hu₀ : 0 < u.val) (hu₁ : u.val < 1)
    (V : Set (Stage Q 2)) (hV : IsOpen V)
    (hp : strictRawCoreRead a leftTerminalRaw (u.val,0) ∈ V) :
    ∃ z : Plane, (negativeLeftRoundedCore a hb z).val ∈ V ∧
      (coreRawRead a (negativeLeftRoundedCore a hb z).val).1.im -
        (coreRawRead a (negativeLeftRoundedCore a hb z).val).2.im < 0 := by
  letI := S.charts
  have hw := bendWidth_pos ⟨hu₀,hu₁⟩
  have hc := (leftBend_stage_regular S a u hu₀ hu₁ 0 (by simpa using hw.le)).1.continuousAt
  have hassoc : ContinuousAt (fun s : ℝ => (u.val,s)) 0 := by fun_prop
  have hnear : {s | strictRawCoreRead a leftTerminalRaw (u.val,s) ∈ V} ∈ 𝓝 (0 : ℝ) :=
    (hc.comp hassoc).preimage_mem_nhds (hV.mem_nhds hp)
  obtain ⟨d,hd,hdV⟩ := Metric.mem_nhds_iff.mp hnear
  let s := min (d/2) (bendWidth u.val/2)
  have hs₀ : 0 < s := lt_min (by linarith) (by linarith)
  have hs₁ : s < bendWidth u.val := (min_le_right _ _).trans_lt (by linarith)
  have hs₂ : s < d := (min_le_left _ _).trans_lt (by linarith)
  have hs₃ : |s| ≤ bendWidth u.val := (abs_of_pos hs₀).symm ▸ hs₁.le
  have hbnd : |s| ≤ 1/64 := hs₃.trans (by linarith [(bendWidth_bounds u).2.1,u.property.2])
  let x : LeftBendParameter := ⟨s,abs_le.mp hbnd⟩
  obtain ⟨z,hz⟩ := leftBend_stage_read a hb u hu₀ hu₁ x hs₃
  have hx : unscaleGenerator (leftTerminalRaw (u.val,s)) ∈ strictStrip :=
    leftBendRaw_strict 1 u hu₀ hu₁ hs₃
  refine ⟨z,?_,?_⟩
  · rw [hz]
    exact hdV (mem_ball_zero_iff.mpr (by simpa [x,Real.norm_eq_abs,abs_of_pos hs₀] using hs₂))
  · rw [hz,strictRawCoreRead,dite_eq_left hx,coreRawRead_native,stripScaling_unscaleGenerator]
    exact leftTerminalRaw_corner_inequality_reversed u hs₀ hs₁

end Poincare4D.A9X
