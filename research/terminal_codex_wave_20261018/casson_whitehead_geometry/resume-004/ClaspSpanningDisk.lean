import SignedClaspFraming

/-! A concrete spanning disk MAP for the frozen curve, and original-coordinate
polynomial formulas for its frozen reflected corrected parallel. No embedded
Seifert surface, Whitehead recognition, or zero-linking conclusion is assumed.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Poincare4D.ClaspSpanning
open Set Metric Topology StandardKirbyReference
open IndependentSignedClasp

abbrev SphereThree := {p : ℂ × ℂ // ‖p.1‖^2+‖p.2‖^2=1}
abbrev UnitDisk := closedBall (0:ℂ) 1

def diskNormal (negative : Bool) (p : UnitDisk) : ℂ :=
  ⟨1/2+(p:ℂ).im/8,signedUnit negative*(p:ℂ).re*(p:ℂ).im/8⟩

theorem disk_coord_bounds (p : UnitDisk) : |(p:ℂ).re|≤1 ∧ |(p:ℂ).im|≤1 :=
  ⟨(Complex.abs_re_le_norm _).trans (mem_closedBall_zero_iff.mp p.property),
   (Complex.abs_im_le_norm _).trans (mem_closedBall_zero_iff.mp p.property)⟩

theorem disk_equation (p : UnitDisk) : (p:ℂ).re^2+(p:ℂ).im^2≤1 := by
  have hn := mem_closedBall_zero_iff.mp p.property
  have hs := Complex.normSq_eq_norm_sq (p:ℂ)
  simp only [Complex.normSq_apply] at hs
  nlinarith [norm_nonneg (p:ℂ)]

theorem diskNormal_bound (negative : Bool) (p : UnitDisk) : ‖diskNormal negative p‖≤3/4 := by
  obtain ⟨hx,hy⟩ := disk_coord_bounds p
  have hp : |(p:ℂ).re*(p:ℂ).im|≤1 := by
    rw [abs_mul]
    simpa using mul_le_mul hx hy (abs_nonneg _) (by norm_num : (0:ℝ)≤1)
  have hre : |(diskNormal negative p).re|≤5/8 := by
    rw [abs_le]
    have h := abs_le.mp hy
    dsimp [diskNormal]
    constructor <;> linarith
  have him : |(diskNormal negative p).im|≤1/8 := by
    cases negative <;> simpa [diskNormal,signedUnit,abs_div] using
      div_le_div_of_nonneg_right hp (by norm_num : (0:ℝ)≤8)
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)

theorem diskNormal_mem (negative : Bool) (p : UnitDisk) : diskNormal negative p∈ball (0:ℂ) 1 :=
  mem_ball_zero_iff.mpr ((diskNormal_bound negative p).trans_lt (by norm_num))

def diskLongitude (p : UnitDisk) : Circle := Circle.exp (3*Real.pi/2*(p:ℂ).re)

def diskValue (negative : Bool) (p : UnitDisk) : ℂ × ℂ :=
  ((height (diskNormal negative p):ℂ)*(diskLongitude p:ℂ),diskNormal negative p)

theorem diskValue_sphere (negative : Bool) (p : UnitDisk) :
    ‖(diskValue negative p).1‖^2+‖(diskValue negative p).2‖^2=1 := by
  dsimp [diskValue]
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (height_pos (diskNormal_mem negative p)),Circle.norm_coe,mul_one,
    height_sq (diskNormal_mem negative p)]
  ring

theorem continuous_diskValue (negative : Bool) : Continuous (diskValue negative) := by
  have hn : Continuous (diskNormal negative) := by
    have he : diskNormal negative=fun p : UnitDisk =>
      ((1/2+(p:ℂ).im/8:ℝ):ℂ)+((signedUnit negative*(p:ℂ).re*(p:ℂ).im/8:ℝ):ℂ)*Complex.I := by
      funext p
      apply Complex.ext <;> simp [diskNormal]
    rw [he]
    fun_prop
  unfold diskValue height diskLongitude
  fun_prop

def spanningDisk (negative : Bool) : C(UnitDisk,SphereThree) :=
  ⟨fun p => ⟨diskValue negative p,diskValue_sphere negative p⟩,
    (continuous_diskValue negative).subtype_mk _⟩

def boundaryPoint (q : Circle) : UnitDisk := ⟨q,by simp⟩

theorem spanningDisk_boundary (negative : Bool) (q : Circle) :
    (spanningDisk negative (boundaryPoint q)).val=(curve negative q).val := by
  change diskValue negative (boundaryPoint q)=value negative q
  simp [diskValue,value,diskNormal,normal,longitude,diskLongitude,boundaryPoint,crossingHeight_eq]

def rho (q : Circle) : ℝ := 1+((q:ℂ).re^2-(q:ℂ).im^2)/200
def px (q : Circle) : ℝ := rho q*(q:ℂ).re
def py (q : Circle) : ℝ := rho q*(q:ℂ).im
def extra (q : Circle) : ℝ := (q:ℂ).re*(q:ℂ).im/100

theorem rho_bounds (q : Circle) : 199/200≤rho q ∧ rho q≤201/200 := by
  have h := circle_equation q
  dsimp [rho]
  constructor <;> nlinarith [sq_nonneg (q:ℂ).re,sq_nonneg (q:ℂ).im]

theorem rho_pos (q : Circle) : 0<rho q := by have h := (rho_bounds q).1; linarith

theorem px_bound (q : Circle) : |px q|≤201/200 := by
  rw [px,abs_mul,abs_of_pos (rho_pos q)]
  exact (mul_le_mul_of_nonneg_left (re_bound q) (rho_pos q).le).trans (by simpa using (rho_bounds q).2)

/-- The frozen reflected disk parameter is evaluated as a polynomial;
the reflection and both signs are retained. -/
theorem reflected_parameter (negative : Bool) (q : Circle) :
    (mirrorDisk (parallelParameter negative q).2:ℂ)=
      (⟨((q:ℂ).re^2-(q:ℂ).im^2)/200,
        signedUnit negative*(q:ℂ).re*(q:ℂ).im/100⟩:ℂ) := by
  have hr : (mirrorDisk (parallelParameter negative q).2:ℂ)=
      if negative then star ((q:ℂ)^2)/200 else (q:ℂ)^2/200 := by
    cases negative
    · change star (((q^(-2:ℤ):Circle):ℂ)*(1/200:ℂ))=(q:ℂ)^2/200
      rw [zpow_neg,zpow_ofNat,Circle.coe_inv_eq_conj]
      simp [Circle.coe_pow,div_eq_mul_inv]
    · change star (((q^(2:ℤ):Circle):ℂ)*(1/200:ℂ))=star ((q:ℂ)^2)/200
      simp [div_eq_mul_inv]
  rw [hr]
  cases negative <;> apply Complex.ext <;> simp [signedUnit,pow_two] <;> ring

theorem parallel_base (negative : Bool) (q : Circle) :
    base (orientedParameters (parallelParameter negative q))=⟨px q,py q⟩ := by
  change ((1+(mirrorDisk (parallelParameter negative q).2:ℂ).re:ℝ):ℂ)*(q:ℂ)=_
  rw [reflected_parameter]
  change (rho q:ℂ)*(q:ℂ)=_
  apply Complex.ext <;> simp [px,py]

theorem parallel_normal (negative : Bool) (q : Circle) :
    (parallel negative q).val.2=
      (⟨1/2+py q/8,signedUnit negative*(px q*py q+extra q)/8⟩:ℂ) := by
  change tubeNormal negative (orientedParameters (parallelParameter negative q))=_
  rw [tubeNormal,parallel_base]
  change (⟨1/2+py q/8,(crossingHeight negative (px q) (py q)+
    (mirrorDisk (parallelParameter negative q).2:ℂ).im)/8⟩:ℂ)=_
  rw [reflected_parameter,crossingHeight_eq]
  apply Complex.ext <;> dsimp [extra]
  ring

theorem parallel_first (negative : Bool) (q : Circle) :
    (parallel negative q).val.1=
      (height ((parallel negative q).val.2):ℂ)*(Circle.exp (3*Real.pi/2*px q):ℂ) := by
  change (height (tubeNormal negative (orientedParameters (parallelParameter negative q))):ℂ)*
    (tubeLongitude (orientedParameters (parallelParameter negative q)):ℂ)=_
  rw [tubeLongitude,parallel_base]
  rfl

/-- Equality in original C2 coordinates is equivalent to all three genuine
cylindrical equations, not to a numerical projection test. -/
theorem intersection_iff (negative : Bool) (p : UnitDisk) (q : Circle) :
    (spanningDisk negative p).val=(parallel negative q).val ↔
      (p:ℂ).im=py q ∧
      (p:ℂ).re*py q=px q*py q+extra q ∧
      Circle.exp (3*Real.pi/2*(p:ℂ).re)=Circle.exp (3*Real.pi/2*px q) := by
  constructor
  · intro he
    have hn := congrArg Prod.snd he
    change diskNormal negative p=(parallel negative q).val.2 at hn
    have hn0 := hn
    rw [parallel_normal] at hn
    have hy : (p:ℂ).im=py q := by
      have h := congrArg Complex.re hn
      dsimp [diskNormal] at h
      linarith
    have hh : (p:ℂ).re*py q=px q*py q+extra q := by
      have h := congrArg Complex.im hn
      rw [diskNormal,hy] at h
      cases negative <;> dsimp [signedUnit] at h <;> nlinarith
    refine ⟨hy,hh,?_⟩
    apply Subtype.ext
    have hz := congrArg Prod.fst he
    change (height (diskNormal negative p):ℂ)*(Circle.exp (3*Real.pi/2*(p:ℂ).re):ℂ)=_ at hz
    rw [parallel_first,←hn0] at hz
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (height_pos (diskNormal_mem negative p)).ne') hz
  · rintro ⟨hy,hh,hphase⟩
    have hn : diskNormal negative p=(parallel negative q).val.2 := by
      rw [parallel_normal]
      apply Complex.ext
      · dsimp [diskNormal]; rw [hy]
      · dsimp [diskNormal]; rw [hy, mul_assoc, hh]
    apply Prod.ext
    · change (height (diskNormal negative p):ℂ)*(Circle.exp (3*Real.pi/2*(p:ℂ).re):ℂ)=_
      rw [parallel_first,hn,hphase]
    · exact hn

end Poincare4D.ClaspSpanning
