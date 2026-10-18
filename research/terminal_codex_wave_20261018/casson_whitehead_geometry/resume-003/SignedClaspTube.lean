import SignedClaspCurve

/-! An explicit complete closed normal disk around the independent signed
annular clasp. Injectivity is proved quantitatively in the periodic cylinder:
distinct longitude lifts differ by 4/3, which is incompatible with the
specified annulus and height bounds. No tubular-neighborhood witness or
desired geometric recognition is an input. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Poincare4D.IndependentSignedClasp
open Set Metric Topology StandardKirbyReference

abbrev Disk := closedBall (0:ℂ) (1/100)
abbrev Torus := Circle × Disk

def radial (p : Torus) : ℝ := 1 + (p.2:ℂ).re
def base (p : Torus) : ℂ := (radial p:ℂ)*(p.1:ℂ)

theorem disk_re (w : Disk) : |(w:ℂ).re| ≤ 1/100 :=
  (Complex.abs_re_le_norm _).trans (mem_closedBall_zero_iff.mp w.property)

theorem disk_im (w : Disk) : |(w:ℂ).im| ≤ 1/100 :=
  (Complex.abs_im_le_norm _).trans (mem_closedBall_zero_iff.mp w.property)

theorem radial_bounds (p : Torus) : 99/100 ≤ radial p ∧ radial p ≤ 101/100 := by
  have h := abs_le.mp (disk_re p.2)
  dsimp [radial]
  constructor <;> linarith

theorem radial_pos (p : Torus) : 0 < radial p := by
  have h := (radial_bounds p).1
  linarith

theorem norm_base (p : Torus) : ‖base p‖ = radial p := by
  rw [base,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (radial_pos p),Circle.norm_coe,mul_one]

theorem base_re_bound (p : Torus) : |(base p).re| ≤ 101/100 := by
  exact (Complex.abs_re_le_norm _).trans ((norm_base p).le.trans (radial_bounds p).2)

theorem base_im_bound (p : Torus) : |(base p).im| ≤ 101/100 := by
  exact (Complex.abs_im_le_norm _).trans ((norm_base p).le.trans (radial_bounds p).2)

theorem base_annulus (p : Torus) :
    (99/100:ℝ)^2 ≤ (base p).re^2+(base p).im^2 ∧
    (base p).re^2+(base p).im^2 ≤ (101/100:ℝ)^2 := by
  have he : (base p).re^2+(base p).im^2 = radial p^2 := by
    rw [pow_two,pow_two,←Complex.normSq_apply,Complex.normSq_eq_norm_sq,norm_base]
  rw [he]
  have h := radial_bounds p
  constructor <;> nlinarith

def tubeNormal (negative : Bool) (p : Torus) : ℂ :=
  ⟨1/2+(base p).im/8,
    (crossingHeight negative (base p).re (base p).im+(p.2:ℂ).im)/8⟩

def tubeLongitude (p : Torus) : Circle := Circle.exp (3*Real.pi/2*(base p).re)

theorem tubeNormal_re_lower (negative : Bool) (p : Torus) :
    1/3 ≤ (tubeNormal negative p).re := by
  have h := (abs_le.mp (base_im_bound p)).1
  dsimp [tubeNormal]
  linarith

theorem tubeNormal_norm_upper (negative : Bool) (p : Torus) :
    ‖tubeNormal negative p‖ ≤ 4/5 := by
  have hx := base_re_bound p
  have hy := base_im_bound p
  have hv := disk_im p.2
  have hxy : |(base p).re*(base p).im| ≤ (101/100:ℝ)^2 := by
    rw [abs_mul]
    simpa [pow_two] using mul_le_mul hx hy (abs_nonneg _) (by norm_num : (0:ℝ)≤101/100)
  have hre : |(tubeNormal negative p).re| ≤ 501/800 := by
    have h := abs_le.mp hy
    rw [abs_le]
    dsimp [tubeNormal]
    constructor <;> linarith
  have him : |(tubeNormal negative p).im| ≤ 10301/80000 := by
    have h := abs_le.mp hxy
    have hv' := abs_le.mp hv
    rw [abs_le]
    cases negative <;> dsimp [tubeNormal,crossingHeight] <;> constructor <;> linarith
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)

theorem tubeNormal_mem_unit_ball (negative : Bool) (p : Torus) :
    tubeNormal negative p ∈ ball (0:ℂ) 1 :=
  mem_ball_zero_iff.mpr ((tubeNormal_norm_upper negative p).trans_lt (by norm_num))

theorem tubeHeight_lower (negative : Bool) (p : Torus) :
    1/2 ≤ height (tubeNormal negative p) := by
  have hh := height_sq (tubeNormal_mem_unit_ball negative p)
  have hp := height_pos (tubeNormal_mem_unit_ball negative p)
  have hn := tubeNormal_norm_upper negative p
  nlinarith [norm_nonneg (tubeNormal negative p)]

def tubeValue (negative : Bool) (p : Torus) : ℂ × ℂ :=
  ((height (tubeNormal negative p):ℂ)*(tubeLongitude p:ℂ),tubeNormal negative p)

theorem tubeValue_sphere (negative : Bool) (p : Torus) :
    ‖(tubeValue negative p).1‖^2+‖(tubeValue negative p).2‖^2 = 1 := by
  dsimp [tubeValue]
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (height_pos (tubeNormal_mem_unit_ball negative p)),Circle.norm_coe,mul_one,
    height_sq (tubeNormal_mem_unit_ball negative p)]
  ring

theorem tubeValue_mem (negative : Bool) (p : Torus) :
    tubeValue negative p ∈ StandardDottedComplement.carrier (1/2) := by
  refine ⟨(tubeValue_sphere negative p).le,?_⟩
  dsimp [tubeValue]
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (height_pos (tubeNormal_mem_unit_ball negative p)),Circle.norm_coe,mul_one]
  exact tubeHeight_lower negative p

theorem continuous_tubeValue (negative : Bool) : Continuous (tubeValue negative) := by
  have hb : Continuous base := by unfold base radial; fun_prop
  have hn : Continuous (tubeNormal negative) := by
    have he : tubeNormal negative = fun p : Torus =>
        ((1/2+(base p).im/8:ℝ):ℂ) +
          (((crossingHeight negative (base p).re (base p).im+(p.2:ℂ).im)/8:ℝ):ℂ)*Complex.I := by
      funext p
      apply Complex.ext <;> simp [tubeNormal]
    rw [he]
    cases negative <;> simp only [crossingHeight, Bool.false_eq_true, ite_false, ite_true] <;> unfold base radial <;> fun_prop
  unfold tubeValue height tubeLongitude base radial
  fun_prop

def tube (negative : Bool) : C(Torus,StandardDottedComplement.Space (1/2)) :=
  ⟨fun p => ⟨tubeValue negative p,tubeValue_mem negative p⟩,
    (continuous_tubeValue negative).subtype_mk _⟩

/-- A nonzero one-period jump cannot preserve both the complete radial
annulus and the finite normal-height interval. -/
theorem no_period_step (negative : Bool) (x x' y v v' : ℝ)
    (hx : (99/100:ℝ)^2 ≤ x^2+y^2 ∧ x^2+y^2 ≤ (101/100:ℝ)^2)
    (hx' : (99/100:ℝ)^2 ≤ x'^2+y^2 ∧ x'^2+y^2 ≤ (101/100:ℝ)^2)
    (hv : |v|≤1/100) (hv' : |v'|≤1/100)
    (hd : x-x'=4/3)
    (hz : crossingHeight negative x y+v = crossingHeight negative x' y+v') : False := by
  have hxx : x'=x-4/3 := by linarith
  rw [hxx] at hx' hz
  have hxr : 0≤x ∧ x≤3/4 := by constructor <;> nlinarith [hx.1,hx.2,hx'.1,hx'.2]
  have hyr : -(1/8:ℝ)≤y ∧ y≤1/8 := by
    have hvb := abs_le.mp hv
    have hvb' := abs_le.mp hv'
    cases negative <;> dsimp [crossingHeight] at hz <;> constructor <;> nlinarith
  have hx2 : x^2 ≤ (3/4:ℝ)^2 := by nlinarith [sq_nonneg (x-3/4)]
  have hy2 : y^2 ≤ (1/8:ℝ)^2 := by nlinarith [sq_nonneg (y-1/8)]
  nlinarith [hx.1]

theorem longitude_lift_unique (negative : Bool) (x x' y v v' : ℝ)
    (hx : (99/100:ℝ)^2 ≤ x^2+y^2 ∧ x^2+y^2 ≤ (101/100:ℝ)^2)
    (hx' : (99/100:ℝ)^2 ≤ x'^2+y^2 ∧ x'^2+y^2 ≤ (101/100:ℝ)^2)
    (hxb : |x|≤101/100) (hxb' : |x'|≤101/100)
    (hv : |v|≤1/100) (hv' : |v'|≤1/100)
    (hphase : Circle.exp (3*Real.pi/2*x)=Circle.exp (3*Real.pi/2*x'))
    (hz : crossingHeight negative x y+v = crossingHeight negative x' y+v') : x=x' := by
  obtain ⟨m,hm⟩ := Circle.exp_eq_exp.mp hphase
  have hc : ((3/2:ℝ)*(x-x')-2*m)*Real.pi=0 := by nlinarith [hm]
  have hc' := (mul_eq_zero.mp hc).resolve_right Real.pi_pos.ne'
  have hd : x-x'=(4/3:ℝ)*m := by linarith
  have hxb0 := abs_le.mp hxb
  have hxb1 := abs_le.mp hxb'
  have hmlo : (-2:ℤ)<m := by exact_mod_cast (show (-2:ℝ)<m by linarith)
  have hmhi : m<(2:ℤ) := by exact_mod_cast (show (m:ℝ)<2 by linarith)
  have hm_cases : m = -1 ∨ m=0 ∨ m=1 := by omega
  rcases hm_cases with hm0|hm0|hm0
  · subst m
    norm_num at hd
    exact False.elim (no_period_step negative x' x y v' v hx' hx hv' hv (by linarith) hz.symm)
  · subst m
    norm_num at hd
    linarith
  · subst m
    norm_num at hd
    exact False.elim (no_period_step negative x x' y v v' hx hx' hv hv' hd hz)

theorem injective_tubeValue (negative : Bool) : Function.Injective (tubeValue negative) := by
  intro p q he
  have hw : tubeNormal negative p=tubeNormal negative q := congrArg Prod.snd he
  have hy : (base p).im=(base q).im := by
    have h := congrArg Complex.re hw
    dsimp [tubeNormal] at h
    linarith
  have hz : crossingHeight negative (base p).re (base p).im+(p.2:ℂ).im =
      crossingHeight negative (base q).re (base p).im+(q.2:ℂ).im := by
    have h := congrArg Complex.im hw
    dsimp [tubeNormal] at h
    rw [←hy] at h
    linarith
  have hphase : tubeLongitude p=tubeLongitude q := by
    apply Subtype.ext
    have h := congrArg Prod.fst he
    change (height (tubeNormal negative p):ℂ)*(tubeLongitude p:ℂ) =
      (height (tubeNormal negative q):ℂ)*(tubeLongitude q:ℂ) at h
    rw [←hw] at h
    exact mul_left_cancel₀
      (Complex.ofReal_ne_zero.mpr (height_pos (tubeNormal_mem_unit_ball negative p)).ne') h
  have ha := base_annulus q
  rw [←hy] at ha
  have hx := longitude_lift_unique negative (base p).re (base q).re (base p).im
    (p.2:ℂ).im (q.2:ℂ).im (base_annulus p) ha (base_re_bound p) (base_re_bound q)
    (disk_im p.2) (disk_im q.2) hphase hz
  have hb : base p=base q := Complex.ext hx hy
  have hr : radial p=radial q := by
    have h := congrArg norm hb
    simpa only [norm_base] using h
  have hu : (p.2:ℂ).re=(q.2:ℂ).re := by dsimp [radial] at hr; linarith
  have hv : (p.2:ℂ).im=(q.2:ℂ).im := by rw [hx] at hz; linarith
  apply Prod.ext
  · apply Subtype.ext
    change (radial p:ℂ)*(p.1:ℂ)=(radial q:ℂ)*(q.1:ℂ) at hb
    rw [←hr] at hb
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (radial_pos p).ne') hb
  · exact Subtype.ext (Complex.ext hu hv)

theorem isClosedEmbedding_tube (negative : Bool) : IsClosedEmbedding (tube negative) :=
  (tube negative).continuous.isClosedEmbedding
    (fun _ _ h => injective_tubeValue negative (congrArg Subtype.val h))

theorem tube_mem_sphereFace (negative : Bool) (p : Torus) :
    tube negative p ∈ StandardDottedComplement.sphereFace (1/2) := tubeValue_sphere negative p

def normalZero : Disk := ⟨0,by norm_num⟩

theorem tube_center (negative : Bool) (q : Circle) :
    tube negative (q,normalZero)=curve negative q := by
  apply Subtype.ext
  change tubeValue negative (q,normalZero)=value negative q
  simp [tubeValue,value,tubeNormal,normal,tubeLongitude,longitude,base,radial,normalZero]

def mirrorDisk (w : Disk) : Disk := ⟨star (w:ℂ),by
  rw [mem_closedBall_zero_iff,norm_star]
  exact mem_closedBall_zero_iff.mp w.property⟩

def diskReflection : Disk ≃ₜ Disk where
  toFun := mirrorDisk
  invFun := mirrorDisk
  left_inv w := Subtype.ext (star_star (w:ℂ))
  right_inv w := Subtype.ext (star_star (w:ℂ))
  continuous_toFun := (continuous_star.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_star.comp continuous_subtype_val).subtype_mk _

def orientedParameters : Torus ≃ₜ Torus := (Homeomorph.refl Circle).prodCongr diskReflection

/-- Reflect the second real normal parameter so the actual derivative frame
has positive determinant in the explicit cylindrical coordinates. -/
def orientedTube (negative : Bool) : C(Torus,StandardDottedComplement.Space (1/2)) :=
  (tube negative).comp orientedParameters

theorem isClosedEmbedding_orientedTube (negative : Bool) : IsClosedEmbedding (orientedTube negative) :=
  (isClosedEmbedding_tube negative).comp orientedParameters.isClosedEmbedding

theorem orientedTube_center (negative : Bool) (q : Circle) :
    orientedTube negative (q,normalZero)=curve negative q := by
  change tube negative (q,mirrorDisk normalZero)=_
  have hz : mirrorDisk normalZero=normalZero := Subtype.ext (by simp [mirrorDisk,normalZero])
  rw [hz,tube_center]

/-- Full normal-disk formula after the orientation adjustment. -/
theorem orientedTube_normal_value (negative : Bool) (p : Torus) :
    (orientedTube negative p).val.2=
      (⟨1/2+(base p).im/8,
        (crossingHeight negative (base p).re (base p).im-(p.2:ℂ).im)/8⟩:ℂ) := by
  change tubeNormal negative (p.1,mirrorDisk p.2)=_
  apply Complex.ext <;> simp [tubeNormal,base,radial,mirrorDisk]
  ring

theorem tube_disjoint_referenceTube (negative : Bool) {r : ℝ} (hr : 0<r)
    (hr1 : r<1) (hsmall : (1/2:ℝ)^2+r^2≤1) (hrsmall : r≤1/8) :
    Disjoint (range (tube negative))
      (range (StandardDottedComplement.referenceTube (by norm_num : (0:ℝ)<1/2)
        hr hr1 hsmall)) := by
  rw [disjoint_left]
  rintro _ ⟨q,rfl⟩ ⟨p,hp⟩
  have hw : (p.2:ℂ)=tubeNormal negative q :=
    congrArg (fun z : StandardDottedComplement.Space (1/2) => z.val.2) hp
  have hn := mem_closedBall_zero_iff.mp p.2.property
  rw [hw] at hn
  have hre := tubeNormal_re_lower negative q
  have hnorm := (le_abs_self (tubeNormal negative q).re).trans
    (Complex.abs_re_le_norm (tubeNormal negative q))
  linarith

theorem tube_nonempty (negative : Bool) : (range (tube negative)).Nonempty :=
  ⟨tube negative (1,normalZero),mem_range_self _⟩

end Poincare4D.IndependentSignedClasp
