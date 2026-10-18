import ClaspIntersectionSigns

/-! The explicit cylindrical parameterization in the original real coordinate
order (Re z, Im z, Re w, Im w). Its outward-first frame has determinant +1.
No linking or homology theorem is inferred from this orientation calculation. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Poincare4D.ClaspSpanning
open Set Metric Topology IndependentSignedClasp StandardKirbyReference

def sphereRadius (a h : ℝ) : ℝ := Real.sqrt (1-a^2-h^2)
def ambientChart (α a h : ℝ) : Fin 4 → ℝ :=
  ![sphereRadius a h*Real.cos α,sphereRadius a h*Real.sin α,a,h]

theorem height_mk (a h : ℝ) : height (⟨a,h⟩:ℂ)=sphereRadius a h := by
  unfold height sphereRadius
  congr 1
  have he := Complex.normSq_eq_norm_sq (⟨a,h⟩:ℂ)
  simp only [Complex.normSq_apply] at he
  nlinarith

theorem ambientChart_original (α a h : ℝ) (i : Fin 4) :
    realCoordinates (cylinder (α,a,h)) i=ambientChart α a h i := by
  change ![(cylinder (α,a,h)).1.re,(cylinder (α,a,h)).1.im,
    (cylinder (α,a,h)).2.re,(cylinder (α,a,h)).2.im] i=ambientChart α a h i
  fin_cases i <;>
    simp [cylinder,ambientChart,height_mk,Circle.coe_exp,
      Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin]

theorem sphereRadius_pos (a h : ℝ) (hb : a^2+h^2<1) : 0<sphereRadius a h := by
  apply Real.sqrt_pos.mpr
  linarith

theorem sphereRadius_sq (a h : ℝ) (hb : a^2+h^2<1) :
    sphereRadius a h^2=1-a^2-h^2 :=
  Real.sq_sqrt (by linarith)

def ambientDα (α a h : ℝ) : Fin 4 → ℝ :=
  ![-sphereRadius a h*Real.sin α,sphereRadius a h*Real.cos α,0,0]
def ambientDa (α a h : ℝ) : Fin 4 → ℝ :=
  ![-a/sphereRadius a h*Real.cos α,-a/sphereRadius a h*Real.sin α,1,0]
def ambientDh (α a h : ℝ) : Fin 4 → ℝ :=
  ![-h/sphereRadius a h*Real.cos α,-h/sphereRadius a h*Real.sin α,0,1]

theorem ambientChart_hasDerivAt_α (α a h : ℝ) (i : Fin 4) :
    HasDerivAt (fun u => ambientChart u a h i) (ambientDα α a h i) α := by
  fin_cases i
  · convert (Real.hasDerivAt_cos α).const_mul (sphereRadius a h) using 1
    · rfl
    · simp [ambientDα]
  · exact (Real.hasDerivAt_sin α).const_mul (sphereRadius a h)
  · exact hasDerivAt_const α a
  · exact hasDerivAt_const α h

theorem sphereRadius_hasDerivAt_a (a h : ℝ) (hb : a^2+h^2<1) :
    HasDerivAt (fun u => sphereRadius u h) (-a/sphereRadius a h) a := by
  have hd := (((hasDerivAt_id a).pow 2).const_sub 1).sub_const (h^2)
  convert hd.sqrt (by change 1-a^2-h^2≠0; linarith) using 1
  · rfl
  · dsimp [sphereRadius]
    ring

theorem sphereRadius_hasDerivAt_h (a h : ℝ) (hb : a^2+h^2<1) :
    HasDerivAt (fun u => sphereRadius a u) (-h/sphereRadius a h) h := by
  have hd := ((hasDerivAt_id h).pow 2).const_sub (1-a^2)
  convert hd.sqrt (by change 1-a^2-h^2≠0; linarith) using 1
  · rfl
  · dsimp [sphereRadius]
    ring

theorem ambientChart_hasDerivAt_a (α a h : ℝ) (hb : a^2+h^2<1) (i : Fin 4) :
    HasDerivAt (fun u => ambientChart α u h i) (ambientDa α a h i) a := by
  fin_cases i
  · exact (sphereRadius_hasDerivAt_a a h hb).mul_const (Real.cos α)
  · exact (sphereRadius_hasDerivAt_a a h hb).mul_const (Real.sin α)
  · exact hasDerivAt_id a
  · exact hasDerivAt_const a h

theorem ambientChart_hasDerivAt_h (α a h : ℝ) (hb : a^2+h^2<1) (i : Fin 4) :
    HasDerivAt (fun u => ambientChart α a u i) (ambientDh α a h i) h := by
  fin_cases i
  · exact (sphereRadius_hasDerivAt_h a h hb).mul_const (Real.cos α)
  · exact (sphereRadius_hasDerivAt_h a h hb).mul_const (Real.sin α)
  · exact hasDerivAt_const h a
  · exact hasDerivAt_id h

/-- Columns: outward radial vector, angular derivative, real-normal
derivative, imaginary-normal derivative. Coordinates are the original C2 order. -/
def outwardFrame (α a h : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i => ![ambientChart α a h i,ambientDα α a h i,ambientDa α a h i,ambientDh α a h i]

theorem outwardFrame_det (α a h : ℝ) (hb : a^2+h^2<1) :
    (outwardFrame α a h).det=1 := by
  have hr := (sphereRadius_pos a h hb).ne'
  have hr2 := sphereRadius_sq a h hb
  have htrig := Real.sin_sq_add_cos_sq α
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ,Matrix.det_fin_three,Matrix.submatrix_apply,
    outwardFrame,ambientChart,ambientDα,ambientDa,ambientDh]
  norm_num [Fin.succAbove]
  field_simp
  nlinarith [sq_nonneg (sphereRadius a h)]

/-- Every actual intersection is in this positive-radius sphere chart. -/
theorem axis_chart_bound (negative : Bool) (k : Fin 4) :
    (diskLift negative (axisP k:ℂ).re (axisP k:ℂ).im).2.1^2+
      (diskLift negative (axisP k:ℂ).re (axisP k:ℂ).im).2.2^2<1 := by
  cases negative <;> fin_cases k <;> norm_num [diskLift,axisP,signedUnit]

theorem outwardFrame_eq_of_phase_eq (α β a h : ℝ) (he : Circle.exp α=Circle.exp β) :
    outwardFrame α a h=outwardFrame β a h := by
  have hc := congrArg (fun q : Circle => (q:ℂ).re) he
  have hs := congrArg (fun q : Circle => (q:ℂ).im) he
  simp only [Circle.coe_exp,Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin,
    Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,Complex.ofReal_im,
    Complex.I_im,mul_zero,zero_mul,sub_zero,add_zero] at hc
  simp only [Circle.coe_exp,Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin,
    Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.I_im,Complex.ofReal_re,
    Complex.I_re,mul_zero,add_zero,zero_add,mul_one] at hs
  unfold outwardFrame ambientChart ambientDα ambientDa ambientDh
  rw [hc,hs]

/-- Although the two real longitude lifts can differ by 2π, the actual
ambient derivative frames agree at every intersection. -/
theorem intersection_frames_agree (negative : Bool) (p : UnitDisk) (q : Circle)
    (he : (spanningDisk negative p).val=(parallel negative q).val) :
    outwardFrame (diskLift negative (p:ℂ).re (p:ℂ).im).1
      (diskLift negative (p:ℂ).re (p:ℂ).im).2.1
      (diskLift negative (p:ℂ).re (p:ℂ).im).2.2=
    outwardFrame (parallelLift negative q).1 (parallelLift negative q).2.1
      (parallelLift negative q).2.2 := by
  obtain ⟨hy,hh,hphase⟩ := (intersection_iff negative p q).mp he
  dsimp [diskLift,parallelLift]
  rw [hy,mul_assoc,hh]
  exact outwardFrame_eq_of_phase_eq _ _ _ _ hphase

end Poincare4D.ClaspSpanning
