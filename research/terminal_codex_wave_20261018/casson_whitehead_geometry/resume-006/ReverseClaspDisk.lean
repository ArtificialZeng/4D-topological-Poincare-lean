import ClaspPunctureExcision
import ClaspAmbientOrientation

/-! A disk map bounding the SAME frozen reflected corrected parallel.
Its target and boundary are in the original sphere; no embedding, framing
recognition, or prescribed homology value is an input. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace Poincare4D.ReverseClasp
open Set Metric Topology ContinuousMap
open IndependentSignedClasp ClaspSpanning StandardKirbyReference

def rhoD (s t : ℝ) : ℝ := 1+(s^2-t^2)/200
def xD (s t : ℝ) : ℝ := rhoD s t*s
def yD (s t : ℝ) : ℝ := rhoD s t*t

def normalD (negative : Bool) (s t : ℝ) : ℂ :=
  ⟨1/2+yD s t/8,signedUnit negative*(xD s t*yD s t+s*t/100)/8⟩

theorem rhoD_bounds (p : UnitDisk) :
    199/200≤rhoD (p:ℂ).re (p:ℂ).im ∧ rhoD (p:ℂ).re (p:ℂ).im≤201/200 := by
  have h := disk_equation p
  dsimp [rhoD]
  constructor <;> nlinarith [sq_nonneg (p:ℂ).re,sq_nonneg (p:ℂ).im]

theorem rhoD_pos (p : UnitDisk) : 0<rhoD (p:ℂ).re (p:ℂ).im := by
  have h := (rhoD_bounds p).1
  linarith

theorem xyD_bounds (p : UnitDisk) :
    |xD (p:ℂ).re (p:ℂ).im|≤201/200 ∧ |yD (p:ℂ).re (p:ℂ).im|≤201/200 := by
  obtain ⟨hs,ht⟩ := disk_coord_bounds p
  have hr := rhoD_bounds p
  constructor
  · rw [xD,abs_mul,abs_of_pos (rhoD_pos p)]
    exact (mul_le_mul_of_nonneg_left hs (rhoD_pos p).le).trans (by simpa using hr.2)
  · rw [yD,abs_mul,abs_of_pos (rhoD_pos p)]
    exact (mul_le_mul_of_nonneg_left ht (rhoD_pos p).le).trans (by simpa using hr.2)

theorem normalD_bound (negative : Bool) (p : UnitDisk) :
    ‖normalD negative (p:ℂ).re (p:ℂ).im‖≤4/5 := by
  obtain ⟨hs,ht⟩ := disk_coord_bounds p
  obtain ⟨hx,hy⟩ := xyD_bounds p
  have hxy : |xD (p:ℂ).re (p:ℂ).im*yD (p:ℂ).re (p:ℂ).im|≤(201/200:ℝ)^2 := by
    rw [abs_mul]
    simpa [pow_two] using mul_le_mul hx hy (abs_nonneg _) (by norm_num : (0:ℝ)≤201/200)
  have hst : |(p:ℂ).re*(p:ℂ).im|≤1 := by
    rw [abs_mul]
    simpa using mul_le_mul hs ht (abs_nonneg _) (by norm_num : (0:ℝ)≤1)
  have hre : |(normalD negative (p:ℂ).re (p:ℂ).im).re|≤1001/1600 := by
    rw [abs_le]
    have h := abs_le.mp hy
    dsimp [normalD]
    constructor <;> linarith
  have him : |(normalD negative (p:ℂ).re (p:ℂ).im).im|≤40801/320000 := by
    have h := abs_le.mp hxy
    have h' := abs_le.mp hst
    rw [abs_le]
    cases negative <;> dsimp [normalD,signedUnit] <;> constructor <;> linarith
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)

theorem normalD_mem (negative : Bool) (p : UnitDisk) :
    normalD negative (p:ℂ).re (p:ℂ).im∈ball (0:ℂ) 1 :=
  mem_ball_zero_iff.mpr ((normalD_bound negative p).trans_lt (by norm_num))

def valueD (negative : Bool) (p : UnitDisk) : ℂ × ℂ :=
  ((height (normalD negative (p:ℂ).re (p:ℂ).im):ℂ)*
    (Circle.exp (3*Real.pi/2*xD (p:ℂ).re (p:ℂ).im):ℂ),
    normalD negative (p:ℂ).re (p:ℂ).im)

theorem valueD_sphere (negative : Bool) (p : UnitDisk) :
    ‖(valueD negative p).1‖^2+‖(valueD negative p).2‖^2=1 := by
  simp only [valueD]
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (height_pos (normalD_mem negative p)),Circle.norm_coe,mul_one,
    height_sq (normalD_mem negative p)]
  ring

theorem valueD_continuous (negative : Bool) : Continuous (valueD negative) := by
  have hn : Continuous (fun p : UnitDisk => normalD negative (p:ℂ).re (p:ℂ).im) := by
    have he : (fun p : UnitDisk => normalD negative (p:ℂ).re (p:ℂ).im)=
      fun p : UnitDisk => ((1/2+yD (p:ℂ).re (p:ℂ).im/8:ℝ):ℂ)+
        ((signedUnit negative*(xD (p:ℂ).re (p:ℂ).im*yD (p:ℂ).re (p:ℂ).im+
          (p:ℂ).re*(p:ℂ).im/100)/8:ℝ):ℂ)*Complex.I := by
      funext p
      apply Complex.ext <;> simp [normalD]
    rw [he]
    unfold xD yD rhoD
    fun_prop
  unfold valueD height xD rhoD
  fun_prop

def reverseDisk (negative : Bool) : C(UnitDisk,ClaspSpanning.SphereThree) :=
  ⟨fun p => ⟨valueD negative p,valueD_sphere negative p⟩,
    (valueD_continuous negative).subtype_mk _⟩

/-- Literal original-coordinate boundary equality to the unchanged parallel. -/
theorem reverseDisk_boundary (negative : Bool) (q : Circle) :
    reverseDisk negative (boundaryPoint q)=sphereParallel negative q := by
  apply Subtype.ext
  apply Prod.ext
  · change (height (normalD negative (q:ℂ).re (q:ℂ).im):ℂ)*
      (Circle.exp (3*Real.pi/2*xD (q:ℂ).re (q:ℂ).im):ℂ)=(parallel negative q).val.1
    rw [parallel_first,parallel_normal]
    rfl
  · exact (parallel_normal negative q).symm

/-- Equality with the frozen CORE is equivalent to original coordinate and
phase equations. The sign cancels algebraically; it is not ignored. -/
theorem core_intersection_iff (negative : Bool) (p : UnitDisk) (q : Circle) :
    reverseDisk negative p=sphereCurve negative q ↔
      (q:ℂ).im=yD (p:ℂ).re (p:ℂ).im ∧
      (q:ℂ).re*(q:ℂ).im=xD (p:ℂ).re (p:ℂ).im*yD (p:ℂ).re (p:ℂ).im+
        (p:ℂ).re*(p:ℂ).im/100 ∧
      Circle.exp (3*Real.pi/2*(q:ℂ).re)=
        Circle.exp (3*Real.pi/2*xD (p:ℂ).re (p:ℂ).im) := by
  constructor
  · intro he
    have hn := congrArg (fun z : ClaspSpanning.SphereThree => z.val.2) he
    change normalD negative (p:ℂ).re (p:ℂ).im=normal negative q at hn
    have hy : (q:ℂ).im=yD (p:ℂ).re (p:ℂ).im := by
      have h := congrArg Complex.re hn
      dsimp [normalD,normal] at h
      linarith
    have hh : (q:ℂ).re*(q:ℂ).im=xD (p:ℂ).re (p:ℂ).im*yD (p:ℂ).re (p:ℂ).im+
        (p:ℂ).re*(p:ℂ).im/100 := by
      have h := congrArg Complex.im hn
      cases negative <;> dsimp [normalD,normal,crossingHeight,signedUnit] at h <;> linarith
    refine ⟨hy,hh,?_⟩
    apply Subtype.ext
    have hz := congrArg (fun z : ClaspSpanning.SphereThree => z.val.1) he
    change (height (normalD negative (p:ℂ).re (p:ℂ).im):ℂ)*
      (Circle.exp (3*Real.pi/2*xD (p:ℂ).re (p:ℂ).im):ℂ)=
      (height (normal negative q):ℂ)*(Circle.exp (3*Real.pi/2*(q:ℂ).re):ℂ) at hz
    rw [hn] at hz
    exact (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (height_pos (normal_mem_unit_ball negative q)).ne') hz).symm
  · rintro ⟨hy,hh,hphase⟩
    have hn : normalD negative (p:ℂ).re (p:ℂ).im=normal negative q := by
      apply Complex.ext
      · dsimp [normalD,normal]; rw [hy]
      · dsimp [normalD,normal]
        rw [crossingHeight_eq]
        rw [←hh]
        ring
    apply Subtype.ext
    apply Prod.ext
    · change (height (normalD negative (p:ℂ).re (p:ℂ).im):ℂ)*
        (Circle.exp (3*Real.pi/2*xD (p:ℂ).re (p:ℂ).im):ℂ)=_
      rw [hn,←hphase]
      rfl
    · exact hn

end Poincare4D.ReverseClasp
