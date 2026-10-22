import ReadingAlgebra
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology unitInterval
open scoped Classical
namespace Poincare4D.ActualMultifrequencyBoundaryWinding
open ActualIntegerFramingObstruction

theorem circle_sq (z : Circle) : (z : ℂ).re^2+(z : ℂ).im^2=1 := by
  have h := Complex.sq_norm (z : ℂ)
  simp only [Circle.norm_coe,one_pow,Complex.normSq_apply] at h
  nlinarith [h]

theorem radius_sq (z : Circle) : radius z ^ 2 = 1+(z : ℂ).im^2/4 :=
  Real.sq_sqrt (by nlinarith [sq_nonneg (z : ℂ).im])

theorem denominator_pos (z : Circle) : 0 < denominator z := by
  have h := denominator_margin (z : ℂ).im (z : ℂ).re (radius z)
    (circle_sq z) (Real.sqrt_nonneg _) (radius_sq z)
  change 0 < radius z*(radius z-(z : ℂ).im/2)
  nlinarith [sq_nonneg (z : ℂ).im]

theorem radius_continuous : Continuous radius := by unfold radius; fun_prop
theorem denominator_continuous : Continuous denominator := by
  unfold denominator
  exact radius_continuous.mul (radius_continuous.sub
    ((Complex.continuous_im.comp continuous_subtype_val).div_const 2))

theorem reading_continuous : Continuous reading := by
  have hc := Complex.continuous_re.comp (continuous_subtype_val : Continuous (fun z : Circle => (z : ℂ)))
  have hs := Complex.continuous_im.comp (continuous_subtype_val : Continuous (fun z : Circle => (z : ℂ)))
  unfold reading
  exact Complex.equivRealProdCLM.symm.continuous.comp
    (((hs.neg.mul hc).div denominator_continuous (fun z => ne_of_gt (denominator_pos z))).prodMk
      (continuous_const.add ((hs.pow 2).div denominator_continuous (fun z => ne_of_gt (denominator_pos z)))))

def ellipse (z : Circle) : ℂ := Complex.equivRealProdCLM.symm (-(z : ℂ).re,(z : ℂ).im/2)
def bridge (t : ℝ) (z : Circle) : ℂ := (1-t) • reading z + t • ellipse z

theorem bridge_ne_zero (t : I) (z : Circle) : bridge t z ≠ 0 := by
  intro h
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  apply bridge_algebra (z : ℂ).im (z : ℂ).re (radius z) t (circle_sq z)
    (Real.sqrt_nonneg _) (radius_sq z) t.2.1 t.2.2
  constructor
  · simpa [bridge,reading,ellipse,denominator,Complex.real_smul] using hr
  · simpa [bridge,reading,ellipse,denominator,Complex.real_smul] using hi

theorem reading_ne_zero (z : Circle) : reading z ≠ 0 := by
  simpa [bridge] using bridge_ne_zero 0 z

theorem ellipse_ne_zero (z : Circle) : ellipse z ≠ 0 := by
  simpa [bridge] using bridge_ne_zero 1 z

def Rcircle : C(Circle,Punctured) :=
  ⟨fun z => ⟨reading z,reading_ne_zero z⟩,reading_continuous.subtype_mk _⟩
def ellipseLoop : C(Circle,Punctured) :=
  ⟨fun z => ⟨ellipse z,ellipse_ne_zero z⟩,by unfold ellipse; fun_prop⟩

def readingHomotopy : Rcircle.Homotopy ellipseLoop where
  toFun p := ⟨bridge p.1 p.2,bridge_ne_zero p.1 p.2⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    unfold bridge
    exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (reading_continuous.comp continuous_snd)).add
      ((continuous_subtype_val.comp continuous_fst).smul
        (by unfold ellipse; fun_prop))
  map_zero_left z := by apply Subtype.ext; simp [bridge,Rcircle]
  map_one_left z := by apply Subtype.ext; simp [bridge,ellipseLoop]

/-- Positive vertical stretching, with real coordinate fixed. -/
def stretch (t : ℝ) (z : Circle) : ℂ :=
  Complex.equivRealProdCLM.symm (-(z : ℂ).re, ((1+t)/2)*(z : ℂ).im)

theorem stretch_ne_zero (t : I) (z : Circle) : stretch t z ≠ 0 := by
  intro h
  have hr : -(z : ℂ).re=0 := congrArg Complex.re h
  have hi : ((1+(t : ℝ))/2)*(z : ℂ).im=0 := congrArg Complex.im h
  have ha : 0<(1+(t : ℝ))/2 := by linarith [t.2.1]
  have hs := (mul_eq_zero.mp hi).resolve_left (ne_of_gt ha)
  have hu := circle_sq z
  rw [neg_eq_zero.mp hr,hs] at hu
  norm_num at hu

def negConjugateLoop : C(Circle,Punctured) :=
  ⟨fun z => ⟨stretch 1 z,stretch_ne_zero 1 z⟩,by unfold stretch; fun_prop⟩

theorem negConjugate_value (z : Circle) :
    (negConjugateLoop z : ℂ) = -starRingEnd ℂ (z : ℂ) := by
  apply Complex.ext <;> simp [negConjugateLoop,stretch]

def stretchHomotopy : ellipseLoop.Homotopy negConjugateLoop where
  toFun p := ⟨stretch p.1 p.2,stretch_ne_zero p.1 p.2⟩
  continuous_toFun := by apply Continuous.subtype_mk; unfold stretch; fun_prop
  map_zero_left z := by apply Subtype.ext; apply Complex.ext <;> simp [stretch,ellipseLoop,ellipse]; ring
  map_one_left z := by apply Subtype.ext; rfl

#print axioms readingHomotopy
#print axioms stretchHomotopy
end Poincare4D.ActualMultifrequencyBoundaryWinding
