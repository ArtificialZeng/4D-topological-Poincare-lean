import Poincare4D.CutPlaneRoof

/-! Global radial coordinates for the actual cut-seam base region.
The real slope and the absorbed long length are independent coordinates.
All denominators and both inverses are derived from the literal domain. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.CutSeamRadialCoordinates
open Set Metric Topology
open GlobalSelfPlumbing

def source : Set Plane := {z | z.re < 1 ∧ portRadius < ‖1-z‖}

theorem isOpen_source : IsOpen source := by
  exact (isOpen_lt Complex.continuous_re continuous_const).inter
    (isOpen_lt continuous_const (continuous_const.sub continuous_id).norm)

abbrev Target := ℝ × Ioi portRadius

def slope (z : Plane) : ℝ := z.im / (1-z.re)

def radialNorm (y : ℝ) : ℝ := Real.sqrt (1+y^2)

theorem radialNorm_sq (y : ℝ) : radialNorm y ^ 2 = 1+y^2 :=
  Real.sq_sqrt (by positivity)

theorem one_le_radialNorm (y : ℝ) : 1 ≤ radialNorm y := by
  have hs := radialNorm_sq y
  have hp : 0 ≤ radialNorm y := Real.sqrt_nonneg _
  nlinarith [sq_nonneg y]

theorem radialNorm_pos (y : ℝ) : 0 < radialNorm y :=
  lt_of_lt_of_le (by norm_num) (one_le_radialNorm y)

theorem radialNorm_sub_portRadius_pos (y : ℝ) : 0 < radialNorm y-portRadius := by
  have h := one_le_radialNorm y
  norm_num [portRadius] at *
  linarith

def radialPoint (y ρ : ℝ) : Plane :=
  ((1-ρ/radialNorm y : ℝ) : Plane) + Complex.I * ((ρ/radialNorm y*y : ℝ) : Plane)

@[simp] theorem radialPoint_re (y ρ : ℝ) : (radialPoint y ρ).re = 1-ρ/radialNorm y := by
  simp [radialPoint]

@[simp] theorem radialPoint_im (y ρ : ℝ) : (radialPoint y ρ).im = ρ/radialNorm y*y := by
  simp [radialPoint]

theorem norm_one_sub_radialPoint (y ρ : ℝ) (hρ : 0 ≤ ρ) :
    ‖1-radialPoint y ρ‖ = ρ := by
  have hd := radialNorm_sq y
  have hn : ‖1-radialPoint y ρ‖^2 = ρ^2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      radialPoint_re, radialPoint_im]
    field_simp [(radialNorm_pos y).ne']
    nlinarith
  nlinarith [norm_nonneg (1-radialPoint y ρ)]

theorem radialPoint_mem_source (y : ℝ) {ρ : ℝ} (hρ : portRadius < ρ) :
    radialPoint y ρ ∈ source := by
  have hp : 0 < ρ := lt_trans (by norm_num : (0:ℝ) < portRadius) hρ
  refine ⟨?_, ?_⟩
  · rw [radialPoint_re]
    have h := div_pos hp (radialNorm_pos y)
    linarith
  · rw [norm_one_sub_radialPoint y ρ hp.le]
    exact hρ

theorem slope_radialPoint (y : ℝ) {ρ : ℝ} (hρ : portRadius < ρ) :
    slope (radialPoint y ρ) = y := by
  have hp : 0 < ρ := lt_trans (by norm_num : (0:ℝ) < portRadius) hρ
  dsimp [slope]
  rw [radialPoint_re, radialPoint_im]
  field_simp [(radialNorm_pos y).ne', hp.ne']
  ring

theorem norm_eq_realFactor (z : source) :
    ‖1-(z:Plane)‖ = (1-(z:Plane).re)*radialNorm (slope z) := by
  have ha : 0 < 1-(z:Plane).re := sub_pos.mpr z.property.1
  have hs : ‖1-(z:Plane)‖^2 = (1-(z:Plane).re)^2+(z:Plane).im^2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp
    ring
  have hd := radialNorm_sq (slope z)
  have he : ((1-(z:Plane).re)*radialNorm (slope z))^2 = ‖1-(z:Plane)‖^2 := by
    rw [mul_pow, hd, hs]
    dsimp [slope]
    field_simp [ha.ne']
  have hp := mul_pos ha (radialNorm_pos (slope z))
  nlinarith [norm_nonneg (1-(z:Plane))]

theorem radialPoint_slope_norm (z : source) :
    radialPoint (slope z) ‖1-(z:Plane)‖ = (z:Plane) := by
  rw [norm_eq_realFactor]
  apply Complex.ext
  · rw [radialPoint_re]
    field_simp [(radialNorm_pos (slope z)).ne']
    ring
  · rw [radialPoint_im]
    rw [mul_div_cancel_right₀ _ (radialNorm_pos (slope z)).ne']
    dsimp [slope]
    field_simp [(sub_pos.mpr z.property.1).ne']

/-- First an actual slope/radius decomposition of the whole open region. -/
def polarHomeomorph : source ≃ₜ Target where
  toFun z := (slope z, ⟨‖1-(z:Plane)‖,z.property.2⟩)
  invFun p := ⟨radialPoint p.1 p.2,radialPoint_mem_source p.1 p.2.property⟩
  left_inv z := Subtype.ext (radialPoint_slope_norm z)
  right_inv p := by
    apply Prod.ext
    · exact slope_radialPoint p.1 p.2.property
    · apply Subtype.ext
      exact norm_one_sub_radialPoint p.1 p.2 (le_of_lt
        (lt_trans (by norm_num : (0:ℝ) < portRadius) p.2.property))
  continuous_toFun := by
    apply Continuous.prodMk
    · apply Continuous.div
      · exact Complex.continuous_im.comp continuous_subtype_val
      · exact continuous_const.sub (Complex.continuous_re.comp continuous_subtype_val)
      · intro z
        exact (sub_pos.mpr z.property.1).ne'
    · exact ((continuous_const.sub continuous_subtype_val).norm).subtype_mk _
  continuous_invFun := by
    apply Continuous.subtype_mk
    unfold radialPoint radialNorm
    fun_prop (disch := intro p; exact (radialNorm_pos p.1).ne')

def longLength (y ρ : ℝ) : ℝ :=
  portRadius + (1-portRadius)*(ρ-portRadius)/(radialNorm y-portRadius)

def recoveredRadius (y L : ℝ) : ℝ :=
  portRadius + (L-portRadius)/(1-portRadius)*(radialNorm y-portRadius)

theorem longLength_gt (y : ℝ) {ρ : ℝ} (hρ : portRadius < ρ) :
    portRadius < longLength y ρ := by
  have h := div_pos
    (mul_pos (by norm_num : 0 < 1-portRadius) (sub_pos.mpr hρ))
      (radialNorm_sub_portRadius_pos y)
  dsimp [longLength]
  linarith

theorem recoveredRadius_gt (y : ℝ) {L : ℝ} (hL : portRadius < L) :
    portRadius < recoveredRadius y L := by
  have h := mul_pos (div_pos (sub_pos.mpr hL) (by norm_num : 0 < 1-portRadius))
    (radialNorm_sub_portRadius_pos y)
  dsimp [recoveredRadius]
  linarith

theorem recoveredRadius_longLength (y ρ : ℝ) :
    recoveredRadius y (longLength y ρ) = ρ := by
  dsimp [recoveredRadius, longLength]
  have hd : -1+radialNorm y*4 ≠ 0 := by
    have hp := one_le_radialNorm y
    linarith
  norm_num [portRadius]
  field_simp [hd]
  linear_combination (4*ρ-1)*(mul_inv_cancel₀ hd)

theorem longLength_recoveredRadius (y L : ℝ) :
    longLength y (recoveredRadius y L) = L := by
  dsimp [recoveredRadius, longLength]
  have hd : -1+radialNorm y*4 ≠ 0 := by
    have hp := one_le_radialNorm y
    linarith
  norm_num [portRadius]
  field_simp [hd]
  linear_combination (4*L-1)*(mul_inv_cancel₀ hd)

/-- The positive affine change of the second coordinate is global. -/
def lengthHomeomorph : Target ≃ₜ Target where
  toFun p := (p.1, ⟨longLength p.1 p.2,longLength_gt p.1 p.2.property⟩)
  invFun p := (p.1, ⟨recoveredRadius p.1 p.2,recoveredRadius_gt p.1 p.2.property⟩)
  left_inv p := by
    apply Prod.ext
    · rfl
    exact Subtype.ext (recoveredRadius_longLength p.1 p.2)
  right_inv p := by
    apply Prod.ext
    · rfl
    exact Subtype.ext (longLength_recoveredRadius p.1 p.2)
  continuous_toFun := by
    apply continuous_fst.prodMk
    apply Continuous.subtype_mk
    unfold longLength radialNorm
    fun_prop (disch := intro p; exact (radialNorm_sub_portRadius_pos p.1).ne')
  continuous_invFun := by
    apply continuous_fst.prodMk
    apply Continuous.subtype_mk
    unfold recoveredRadius radialNorm
    fun_prop

/-- The literal source is globally parameterized by slope and actual long
length, with no local inverse or geometric recognition assumption. -/
def homeomorph : source ≃ₜ Target := polarHomeomorph.trans lengthHomeomorph

theorem homeomorph_apply (z : source) :
    homeomorph z = (slope z,
      ⟨longLength (slope z) ‖1-(z:Plane)‖,longLength_gt (slope z) z.property.2⟩) := rfl

theorem homeomorph_symm_apply (p : Target) :
    (homeomorph.symm p : Plane) = radialPoint p.1 (recoveredRadius p.1 p.2) := rfl

/-- Exactly the rational collar-time formula occurring in the actual roof
calculation, in the original base coordinates. -/
theorem longLength_eq_collar_ratio (z : source) :
    longLength (slope z) ‖1-(z:Plane)‖ =
      portRadius + (1-portRadius)*
        ((1-(z:Plane).re)*(‖1-(z:Plane)‖-portRadius)/
          (‖1-(z:Plane)‖-portRadius*(1-(z:Plane).re))) := by
  have ha : 0 < 1-(z:Plane).re := sub_pos.mpr z.property.1
  have hd := radialNorm_sub_portRadius_pos (slope z)
  rw [norm_eq_realFactor]
  dsimp [longLength]
  field_simp [ha.ne', hd.ne']

theorem rho_eq_norm (z : Plane) :
    CutPlaneRoof.rho (1-z.re) z.im = ‖1-z‖ := by
  rw [Complex.norm_def]
  unfold CutPlaneRoof.rho
  congr 1
  simp [Complex.normSq_apply]
  ring

/-- The second coordinate is precisely the long length of the actual
half-outside collar absorption, for either original port label. -/
theorem longLength_eq_halfInverse (b : Bool) (p : ActualParentKirbyBridge.halfOutside b)
    (z : source) (hheight : |slope z| ≤ 3)
    (hvector : (p.val.1 : Plane)-GlobalSelfPlumbing.center b =
      CutPlaneRoof.rayVector b (1-(z:Plane).re) (z:Plane).im) :
    longLength (slope z) ‖1-(z:Plane)‖ =
      portRadius*(1+3*(((ParentHalfOutsideCollar.halfCollarHomeomorph b).symm p).2:ℝ)) := by
  rw [CutPlaneRoof.halfInverse_time b p (sub_pos.mpr z.property.1) hheight hvector,
    rho_eq_norm, longLength_eq_collar_ratio]
  norm_num [portRadius]
  ring

end Poincare4D.CutSeamRadialCoordinates
