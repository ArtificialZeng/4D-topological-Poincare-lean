import RayBoundaryRadius
import RadialCollarIsotopy

noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped NNReal
namespace Poincare4D.PositiveConeCompactCollar
open PositiveConeGauge PositiveRadialCompactCollar

variable {m : ℕ}

/-- Only the original positive dimensions and a strict physical outer radius;
no homeomorphism or comparison is supplied as input. -/
structure Config where
  (r₀ h r₁ outer : ℝ)
  r₀_pos : 0<r₀
  h_pos : 0<h
  r₁_pos : 0<r₁
  source_lt_outer : Real.sqrt (r₀^2+2*h)<outer
  target_lt_outer : r₁<outer

theorem Config.outer_pos (C : Config) : 0<C.outer := C.r₁_pos.trans C.target_lt_outer

def radius (w : Cone m) : ℝ≥0 := ⟨Real.sqrt (energy w),Real.sqrt_nonneg _⟩
@[simp] theorem coe_radius (w : Cone m) : (radius w:ℝ)=Real.sqrt (energy w) := rfl
@[simp] theorem radius_zero : radius (0 : Cone m)=0 := NNReal.eq (by simp [coe_radius])
theorem radius_pos (w : Cone m) (hw : w≠0) : 0<(radius w:ℝ) :=
  Real.sqrt_pos.2 (energy_pos w hw)

theorem continuous_radius : Continuous (radius (m:=m)) := by
  exact (Real.continuous_sqrt.comp continuous_energy).subtype_mk _

theorem radius_dilate (a : ℝ) (ha : 0≤a) (w : Cone m) :
    (radius (dilate a w):ℝ)=a*(radius w:ℝ) := by
  rw [coe_radius,energy_dilate,Real.sqrt_mul (sq_nonneg a),Real.sqrt_sq ha]
  rfl

def parameters (C : Config) (w : Cone m) : Parameters :=
  ⟨(rayRadius C.r₀ C.h w,C.r₁,C.outer),
    rayRadius_pos C.r₀ C.h C.r₀_pos C.h_pos w,C.r₁_pos,
    (rayRadius_le C.r₀ C.h C.r₀_pos C.h_pos w).trans_lt C.source_lt_outer,
    C.target_lt_outer⟩

@[simp] theorem parameters_a (C : Config) (w : Cone m) :
    (parameters C w).a=rayRadius C.r₀ C.h w := rfl
@[simp] theorem parameters_b (C : Config) (w : Cone m) :
    (parameters C w).b=C.r₁ := rfl
@[simp] theorem parameters_outer (C : Config) (w : Cone m) :
    (parameters C w).outer=C.outer := rfl

theorem parameters_dilate (C : Config) (a : ℝ) (ha : 0<a) (w : Cone m) :
    parameters C (dilate a w)=parameters C w := by
  apply Subtype.ext
  change (rayRadius C.r₀ C.h (dilate a w),C.r₁,C.outer)=(rayRadius C.r₀ C.h w,C.r₁,C.outer)
  rw [rayRadius_dilate C.r₀ C.h a ha]

theorem continuousAt_parameters (C : Config) (w : Cone m) (hw : w≠0) :
    ContinuousAt (parameters C) w := by
  apply IsInducing.subtypeVal.continuousAt_iff.mpr
  change ContinuousAt (fun z : Cone m => (rayRadius C.r₀ C.h z,C.r₁,C.outer)) w
  exact (continuousAt_rayRadius C.r₀ C.h C.r₀_pos C.h_pos w hw).prodMk
    (continuousAt_const.prodMk continuousAt_const)

def scaleForward (C : Config) (s : unitInterval) (w : Cone m) : ℝ :=
  (isotopy (parameters C w) s (radius w):ℝ)/(radius w:ℝ)
def scaleBackward (C : Config) (s : unitInterval) (w : Cone m) : ℝ :=
  ((isotopy (parameters C w) s).symm (radius w):ℝ)/(radius w:ℝ)

def compactForward (C : Config) (s : unitInterval) (w : Cone m) : Cone m :=
  dilate (scaleForward C s w) w
def compactBackward (C : Config) (s : unitInterval) (w : Cone m) : Cone m :=
  dilate (scaleBackward C s w) w

@[simp] theorem compactForward_zero (C : Config) (s : unitInterval) :
    compactForward C s (0 : Cone m)=0 := dilate_zero _
@[simp] theorem compactBackward_zero (C : Config) (s : unitInterval) :
    compactBackward C s (0 : Cone m)=0 := dilate_zero _

@[simp] theorem isotopy_zero_point (p : Parameters) (s : unitInterval) :
    isotopy p s 0=0 := homeomorph_zero (p.interpolate s)
@[simp] theorem isotopy_symm_zero_point (p : Parameters) (s : unitInterval) :
    (isotopy p s).symm 0=0 := by
  apply (isotopy p s).injective
  simp

theorem isotopy_pos (p : Parameters) (s : unitInterval) (r : ℝ≥0) (hr : 0<(r:ℝ)) :
    0<(isotopy p s r:ℝ) := by
  apply lt_of_le_of_ne (by positivity)
  intro hzero
  have h : isotopy p s r=0 := NNReal.eq hzero.symm
  have he := (isotopy p s).injective (h.trans (isotopy_zero_point p s).symm)
  have he' := congrArg (fun x : ℝ≥0 => (x:ℝ)) he
  change (r:ℝ)=0 at he'
  exact hr.ne' he'

theorem isotopy_symm_pos (p : Parameters) (s : unitInterval) (r : ℝ≥0) (hr : 0<(r:ℝ)) :
    0<((isotopy p s).symm r:ℝ) := by
  apply lt_of_le_of_ne (by positivity)
  intro hzero
  have h : (isotopy p s).symm r=0 := NNReal.eq hzero.symm
  have he := (isotopy p s).symm.injective (h.trans (isotopy_symm_zero_point p s).symm)
  have he' := congrArg (fun x : ℝ≥0 => (x:ℝ)) he
  change (r:ℝ)=0 at he'
  exact hr.ne' he'

theorem scaleForward_pos (C : Config) (s : unitInterval) (w : Cone m) (hw : w≠0) :
    0<scaleForward C s w :=
  div_pos (isotopy_pos _ _ _ (radius_pos w hw)) (radius_pos w hw)

theorem scaleBackward_pos (C : Config) (s : unitInterval) (w : Cone m) (hw : w≠0) :
    0<scaleBackward C s w :=
  div_pos (isotopy_symm_pos _ _ _ (radius_pos w hw)) (radius_pos w hw)

end Poincare4D.PositiveConeCompactCollar
