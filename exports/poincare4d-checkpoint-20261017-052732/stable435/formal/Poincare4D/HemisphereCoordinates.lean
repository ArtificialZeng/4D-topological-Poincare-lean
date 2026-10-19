import Poincare4D.StandardKirbyReference

/-! Concrete hemisphere coordinates with an unbounded normal complex
parameter. All normalization and inverse formulas are explicit. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.CocoreSphereChart
open Set Metric Topology
abbrev Plane := ℂ
abbrev Sphere := StandardKirbyReference.Sphere

def centerSign (b : Bool) : ℝ := if b then 1 else -1

@[simp] theorem centerSign_sq (b : Bool) : centerSign b ^ 2 = 1 := by
  cases b <;> norm_num [centerSign]

@[simp] theorem centerSign_ne_zero (b : Bool) : centerSign b ≠ 0 := by
  cases b <;> norm_num [centerSign]

def phaseRadius (y : ℝ) : ℝ := Real.sqrt (1+y^2)

theorem phaseRadius_pos (y : ℝ) : 0 < phaseRadius y := Real.sqrt_pos.mpr (by positivity)

theorem phaseRadius_sq (y : ℝ) : phaseRadius y ^ 2 = 1+y^2 :=
  Real.sq_sqrt (by positivity)

def rawDirection (b : Bool) (y : ℝ) : Plane := (centerSign b : Plane)+Complex.I*(y:Plane)
def direction (b : Bool) (y : ℝ) : Plane := (phaseRadius y)⁻¹ • rawDirection b y

theorem rawDirection_re (b : Bool) (y : ℝ) : (rawDirection b y).re = centerSign b := by
  simp [rawDirection]

theorem rawDirection_im (b : Bool) (y : ℝ) : (rawDirection b y).im = y := by
  simp [rawDirection]

theorem norm_rawDirection (b : Bool) (y : ℝ) : ‖rawDirection b y‖ = phaseRadius y := by
  have hn := Complex.normSq_eq_norm_sq (rawDirection b y)
  rw [Complex.normSq_apply,rawDirection_re,rawDirection_im] at hn
  have hs := phaseRadius_sq y
  have hc := centerSign_sq b
  nlinarith [norm_nonneg (rawDirection b y),(phaseRadius_pos y).le]

theorem norm_direction (b : Bool) (y : ℝ) : ‖direction b y‖ = 1 := by
  rw [direction,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (phaseRadius_pos y)),
    norm_rawDirection,inv_mul_cancel₀ (phaseRadius_pos y).ne']

theorem direction_re (b : Bool) (y : ℝ) :
    (direction b y).re = (phaseRadius y)⁻¹ * centerSign b := by
  simp only [direction,Complex.smul_re,smul_eq_mul,rawDirection_re]

theorem direction_im (b : Bool) (y : ℝ) :
    (direction b y).im = (phaseRadius y)⁻¹ * y := by
  simp only [direction,Complex.smul_im,smul_eq_mul,rawDirection_im]

theorem signed_direction_re_pos (b : Bool) (y : ℝ) :
    0 < centerSign b * (direction b y).re := by
  rw [direction_re]
  have hc := centerSign_sq b
  have hp := inv_pos.mpr (phaseRadius_pos y)
  nlinarith

theorem continuous_direction (b : Bool) : Continuous (direction b) :=
  (((continuous_const.add (continuous_id.pow 2)).sqrt).inv₀
    (fun y => (phaseRadius_pos y).ne')).smul (by unfold rawDirection; fun_prop)

theorem direction_inverse (b : Bool) (z : Plane) (hz : 0 < centerSign b * z.re) :
    direction b (centerSign b*z.im/z.re) = ‖z‖⁻¹ • z := by
  have hc := centerSign_sq b
  have hre : z.re ≠ 0 := by intro h; simp [h] at hz
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr (by intro h; simp [h] at hz)
  have hnorm : ‖z‖^2 = z.re^2+z.im^2 := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    ring
  have hsquare : (‖z‖/(centerSign b*z.re))^2 = 1+(centerSign b*z.im/z.re)^2 := by
    simp only [div_pow,mul_pow,centerSign_sq,one_mul]
    field_simp [hre]
    nlinarith
  have hrad : phaseRadius (centerSign b*z.im/z.re) = ‖z‖/(centerSign b*z.re) := by
    rw [phaseRadius,← hsquare,Real.sqrt_sq (div_nonneg hn.le hz.le)]
  apply Complex.ext
  · rw [direction_re,hrad,Complex.smul_re,smul_eq_mul]
    field_simp [hn.ne',hre]
    simp only [centerSign_sq]
  · rw [direction_im,hrad,Complex.smul_im,smul_eq_mul]
    field_simp [hn.ne',hre]
    simp only [centerSign_sq,one_mul]

def normalRadius (w : Plane) : ℝ := Real.sqrt (1+‖w‖^2)

theorem normalRadius_pos (w : Plane) : 0 < normalRadius w := Real.sqrt_pos.mpr (by positivity)
theorem normalRadius_sq (w : Plane) : normalRadius w ^ 2 = 1+‖w‖^2 := Real.sq_sqrt (by positivity)

def point (b : Bool) (p : ℝ × Plane) : Sphere :=
  ⟨((normalRadius p.2)⁻¹ • direction b p.1,(normalRadius p.2)⁻¹ • p.2),by
    change ‖(normalRadius p.2)⁻¹ • direction b p.1‖^2+
      ‖(normalRadius p.2)⁻¹ • p.2‖^2=1
    rw [norm_smul,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (normalRadius_pos p.2)),norm_direction,mul_one]
    have hs := normalRadius_sq p.2
    field_simp [(normalRadius_pos p.2).ne']
    nlinarith⟩

theorem point_long_norm (b : Bool) (p : ℝ × Plane) :
    ‖(point b p).val.1‖ = (normalRadius p.2)⁻¹ := by
  change ‖(normalRadius p.2)⁻¹ • direction b p.1‖ = _
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (normalRadius_pos p.2)),
    norm_direction,mul_one]

def hemisphere (b : Bool) : Set Sphere := {p | 0 < centerSign b * p.val.1.re}

theorem point_mem_hemisphere (b : Bool) (p : ℝ × Plane) : point b p ∈ hemisphere b := by
  change 0 < centerSign b * ((normalRadius p.2)⁻¹ • direction b p.1).re
  rw [Complex.smul_re,smul_eq_mul]
  simpa only [mul_left_comm] using mul_pos (inv_pos.mpr (normalRadius_pos p.2))
    (signed_direction_re_pos b p.1)

theorem continuous_point (b : Bool) : Continuous (point b) := by
  apply Continuous.subtype_mk
  have hn : Continuous (fun p : ℝ × Plane => (normalRadius p.2)⁻¹) :=
    (((continuous_const.add (continuous_snd.norm.pow 2)).sqrt).inv₀
      (fun p => (normalRadius_pos p.2).ne'))
  exact (hn.smul ((continuous_direction b).comp continuous_fst)).prodMk
    (hn.smul continuous_snd)

def inverse (b : Bool) (p : hemisphere b) : ℝ × Plane :=
  (centerSign b*p.val.val.1.im/p.val.val.1.re,‖p.val.val.1‖⁻¹ • p.val.val.2)

theorem long_norm_pos (b : Bool) (p : hemisphere b) : 0 < ‖p.val.val.1‖ := by
  apply norm_pos_iff.mpr
  intro h
  have hp := p.property
  change 0 < centerSign b * p.val.val.1.re at hp
  simp [h] at hp

theorem normalRadius_inverse (b : Bool) (p : hemisphere b) :
    normalRadius (inverse b p).2 = ‖p.val.val.1‖⁻¹ := by
  have ha := long_norm_pos b p
  have hp := p.val.property
  change ‖p.val.val.1‖^2+‖p.val.val.2‖^2=1 at hp
  have he : (‖p.val.val.1‖⁻¹)^2 = 1+‖(inverse b p).2‖^2 := by
    change _ = 1+‖‖p.val.val.1‖⁻¹ • p.val.val.2‖^2
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha)]
    field_simp
    nlinarith
  change Real.sqrt (1+‖(inverse b p).2‖^2) = _
  rw [← he,Real.sqrt_sq (inv_pos.mpr ha).le]

theorem inverse_point (b : Bool) (p : ℝ × Plane) :
    inverse b ⟨point b p,point_mem_hemisphere b p⟩ = p := by
  apply Prod.ext
  · change centerSign b*((normalRadius p.2)⁻¹ • direction b p.1).im /
      ((normalRadius p.2)⁻¹ • direction b p.1).re = p.1
    rw [Complex.smul_im,Complex.smul_re,smul_eq_mul,smul_eq_mul,direction_im,direction_re]
    field_simp [centerSign_ne_zero b,(normalRadius_pos p.2).ne',(phaseRadius_pos p.1).ne']
  · change ‖(point b p).val.1‖⁻¹ • ((normalRadius p.2)⁻¹ • p.2) = p.2
    rw [point_long_norm,inv_inv,smul_smul,mul_inv_cancel₀ (normalRadius_pos p.2).ne',one_smul]

theorem point_inverse (b : Bool) (p : hemisphere b) : point b (inverse b p) = p.val := by
  apply Subtype.ext
  apply Prod.ext
  · change (normalRadius (inverse b p).2)⁻¹ •
      direction b (centerSign b*p.val.val.1.im/p.val.val.1.re) = p.val.val.1
    rw [normalRadius_inverse,direction_inverse b p.val.val.1 p.property,inv_inv,smul_smul,
      mul_inv_cancel₀ (long_norm_pos b p).ne',one_smul]
  · change (normalRadius (inverse b p).2)⁻¹ • (‖p.val.val.1‖⁻¹ • p.val.val.2) = p.val.val.2
    rw [normalRadius_inverse,inv_inv,smul_smul,mul_inv_cancel₀ (long_norm_pos b p).ne',one_smul]

theorem isOpen_hemisphere (b : Bool) : IsOpen (hemisphere b) :=
  isOpen_lt continuous_const (continuous_const.mul
    (Complex.continuous_re.comp (continuous_fst.comp continuous_subtype_val)))

/-- All of R × C, not a bounded coordinate window. -/
def hemisphereHomeomorph (b : Bool) : (ℝ × Plane) ≃ₜ hemisphere b where
  toFun p := ⟨point b p,point_mem_hemisphere b p⟩
  invFun := inverse b
  left_inv := inverse_point b
  right_inv p := Subtype.ext (point_inverse b p)
  continuous_toFun := (continuous_point b).subtype_mk _
  continuous_invFun := by
    apply Continuous.prodMk
    · apply Continuous.div
      · exact continuous_const.mul (Complex.continuous_im.comp
          (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)))
      · exact Complex.continuous_re.comp
          (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val))
      · intro p h
        have hp := p.property
        change 0 < centerSign b * p.val.val.1.re at hp
        simp [h] at hp
    · have hn : Continuous (fun p : hemisphere b => ‖p.val.val.1‖⁻¹) :=
        ((continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).norm).inv₀
          (fun p => (long_norm_pos b p).ne')
      exact hn.smul (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))

end Poincare4D.CocoreSphereChart
