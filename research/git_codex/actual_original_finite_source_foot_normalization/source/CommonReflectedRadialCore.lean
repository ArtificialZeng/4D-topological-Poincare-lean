import CommonReflectedRadialTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalFiniteSourceFootNormalization
open Set Function Metric Topology
open TwoRadiusRadial

/-- Positive scaling used in the literal threshold construction. -/
def commonScale (s : ℝ) (hs : 0<s) : ℂ ≃ₜ ℂ where
  toFun := fun z => s • z
  invFun := fun z => s⁻¹ • z
  left_inv := by intro z;simp [ne_of_gt hs]
  right_inv := by intro z;simp [ne_of_gt hs]
  continuous_toFun := (continuous_const : Continuous (fun _ : ℂ => s)).smul continuous_id
  continuous_invFun := (continuous_const : Continuous (fun _ : ℂ => s⁻¹)).smul continuous_id

theorem commonScale_norm (s : ℝ) (hs : 0<s) (z : ℂ) :
    ‖commonScale s hs z‖=s*‖z‖ := by
  change ‖s • z‖=s*‖z‖
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hs]

theorem common_image_ball (ψ : ℂ ≃ₜ ℂ) (r R : ℝ)
    (h : ∀ z, ‖ψ z‖≤R ↔ ‖z‖≤r) :
    ψ '' closedBall (0:ℂ) r=closedBall 0 R := by
  ext y
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact mem_closedBall_zero_iff.mpr ((h z).mpr (mem_closedBall_zero_iff.mp hz))
  · intro hy
    refine ⟨ψ.symm y,?_,ψ.apply_symm_apply y⟩
    apply mem_closedBall_zero_iff.mpr
    apply (h (ψ.symm y)).mp
    simpa only [ψ.apply_symm_apply] using mem_closedBall_zero_iff.mp hy

/-- Strengthen the existing two-radius construction by its literal outer
sphere formula. The same actual threshold map acts on BOTH coordinates. -/
theorem commonReflectedRadialTarget_holds : commonReflectedRadialTarget := by
  intro r a hr hra
  let b := r/2
  let B : ℝ := 1/8
  let A : ℝ := 1/4
  have hb : 0<b := half_pos hr
  have hba : b<a := hra
  have hB : 0<B := by norm_num [B]
  have hBA : B<A := by norm_num [B,A]
  let s := scale b B
  let k := slope b a B A
  have hs : 0<s := scale_pos hb hB
  have hk : 0<k := slope_pos hb hba hB hBA
  have ha : 0<a := hb.trans hba
  obtain ⟨T,hTmap,_hTinv,hfix,hout,hzero,hconj⟩ :=
    RadialThreshold.radialThresholdTarget_holds B k hB hk
  let L := commonScale s hs
  let ψ := L.trans T
  let χ := Complex.conjCLE.toHomeomorph.trans ψ
  have hnorm (z : ℂ) : ‖ψ z‖=outputRadius b a B A ‖z‖ := by
    change ‖T (L z)‖=_
    have hL : ‖L z‖=s*‖z‖ := commonScale_norm s hs z
    unfold outputRadius
    split_ifs with h
    · rw [hfix (L z) (by rw [hL];exact h),hL]
    · rw [hout (L z) (by rw [hL];exact (lt_of_not_ge h).le),hL]
  have hχnorm (z : ℂ) : ‖χ z‖=outputRadius b a B A ‖z‖ := by
    change ‖ψ (star z)‖=_
    rw [hnorm,norm_star]
  have hconjψ (z : ℂ) : ψ (star z)=star (ψ z) := by
    change T (s • star z)=star (T (s • z))
    simpa only [star_smul,star_trivial] using hconj (s • z)
  have hInner (z : ℂ) (hz : ‖z‖≤b) : ψ z=(B/b) • z := by
    change T (L z)=(B/b) • z
    rw [hfix (L z) ?_]
    · rfl
    · rw [commonScale_norm]
      exact (scaled_le_base_iff hb hB ‖z‖).mpr hz
  have hOuter (z : ℂ) (hz : ‖z‖=a) : ψ z=(A/a) • z := by
    have hsa : B ≤ s*a := by
      have hsb : s*b=B := scale_mul_base hb
      nlinarith
    have hN : ‖s • z‖=s*a := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hs,hz]
    have hScalar : (k+(1-k)*B/(s*a))*s=A/a := by
      apply (eq_div_iff (ne_of_gt ha)).mpr
      calc
        (k+(1-k)*B/(s*a))*s*a = k*(s*a)+(1-k)*B := by
          field_simp [ne_of_gt hs,ne_of_gt ha]
        _ = B+k*(s*a-B) := by ring
        _ = A := by
          have := slope_mul_denom (A:=A) hb hba hB
          linarith
    change T (s • z)=(A/a) • z
    rw [hTmap,RadialThreshold.thresholdMap,hN,max_eq_right hsa,smul_smul,hScalar]
  refine ⟨χ,?_,?_,?_,?_,?_,?_⟩
  · change T (s • star (0:ℂ))=0
    simpa only [star_zero,smul_zero] using hzero
  · change χ '' closedBall (0:ℂ) a=closedBall 0 A
    apply common_image_ball
    intro z
    rw [hχnorm]
    exact outputRadius_le_outer_iff hb hba hB hBA ‖z‖
  · change χ '' closedBall (0:ℂ) b=closedBall 0 B
    apply common_image_ball
    intro z
    rw [hχnorm]
    exact outputRadius_le_inner_iff hb hba hB hBA ‖z‖
  · intro z
    change ψ (star (star z))=star (ψ (star z))
    exact hconjψ (star z)
  · intro z hz
    change ψ (star z)=(A/a) • star z
    exact hOuter (star z) (by simpa only [norm_star] using hz)
  · intro z hz
    change ψ (star z)=(B/b) • star z
    exact hInner (star z) (by simpa only [norm_star] using hz)

end Poincare4D.ActualOriginalFiniteSourceFootNormalization
#print axioms Poincare4D.ActualOriginalFiniteSourceFootNormalization.commonReflectedRadialTarget_holds
