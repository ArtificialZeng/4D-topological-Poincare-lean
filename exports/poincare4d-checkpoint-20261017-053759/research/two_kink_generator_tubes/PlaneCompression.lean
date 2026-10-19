import Poincare4D.TwoKinkQuotient
import Poincare4D.BoundaryProtectedTube

/-! Explicit planar coordinates for fitting one old pair of holes into one
pair of the actual four-hole outside base. The local port order is reversed
between the old and new conventions, so the final label is `!b`. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.TwoKinkGeneratorTubes
open Set Metric Topology GlobalSelfPlumbing

def squeeze (x : ℝ) : ℝ := x-(2/3)*max (-(3/4)) (min (3/4) x)
def unsqueeze (x : ℝ) : ℝ := x+2*max (-(1/4)) (min (1/4) x)

theorem squeeze_left {x : ℝ} (hx : x≤-(3/4)) : squeeze x=x+1/2 := by
  simp only [squeeze,min_eq_right (by linarith : x≤3/4),max_eq_left hx]
  ring

theorem squeeze_middle {x : ℝ} (h₁ : -(3/4)≤x) (h₂ : x≤3/4) : squeeze x=x/3 := by
  simp only [squeeze,min_eq_right h₂,max_eq_right h₁]
  ring

theorem squeeze_right {x : ℝ} (hx : 3/4≤x) : squeeze x=x-1/2 := by
  simp only [squeeze,min_eq_left hx,max_eq_right (by norm_num : -(3/4:ℝ)≤3/4)]
  ring

theorem unsqueeze_left {x : ℝ} (hx : x≤-(1/4)) : unsqueeze x=x-1/2 := by
  simp only [unsqueeze,min_eq_right (by linarith : x≤1/4),max_eq_left hx]
  ring

theorem unsqueeze_middle {x : ℝ} (h₁ : -(1/4)≤x) (h₂ : x≤1/4) : unsqueeze x=3*x := by
  simp only [unsqueeze,min_eq_right h₂,max_eq_right h₁]
  ring

theorem unsqueeze_right {x : ℝ} (hx : 1/4≤x) : unsqueeze x=x+1/2 := by
  simp only [unsqueeze,min_eq_left hx,max_eq_right (by norm_num : -(1/4:ℝ)≤1/4)]
  ring

theorem unsqueeze_squeeze (x : ℝ) : unsqueeze (squeeze x)=x := by
  by_cases h₁:x≤-(3/4)
  · rw [squeeze_left h₁,unsqueeze_left (by linarith)]
    ring
  · by_cases h₂:3/4≤x
    · rw [squeeze_right h₂,unsqueeze_right (by linarith)]
      ring
    · rw [squeeze_middle (by linarith) (by linarith),unsqueeze_middle (by linarith) (by linarith)]
      ring

theorem squeeze_unsqueeze (x : ℝ) : squeeze (unsqueeze x)=x := by
  by_cases h₁:x≤-(1/4)
  · rw [unsqueeze_left h₁,squeeze_left (by linarith)]
    ring
  · by_cases h₂:1/4≤x
    · rw [unsqueeze_right h₂,squeeze_right (by linarith)]
      ring
    · rw [unsqueeze_middle (by linarith) (by linarith),squeeze_middle (by linarith) (by linarith)]
      ring

def squeezeHomeomorph : ℝ ≃ₜ ℝ where
  toFun:=squeeze
  invFun:=unsqueeze
  left_inv:=unsqueeze_squeeze
  right_inv:=squeeze_unsqueeze
  continuous_toFun:=by unfold squeeze;fun_prop
  continuous_invFun:=by unfold unsqueeze;fun_prop

def planeCompression : Plane ≃ₜ Plane :=
  Complex.equivRealProdCLM.toHomeomorph.trans
    ((squeezeHomeomorph.prodCongr (Homeomorph.refl ℝ)).trans
      Complex.equivRealProdCLM.toHomeomorph.symm)

theorem planeCompression_re (z : Plane) : (planeCompression z).re=squeeze z.re := rfl
theorem planeCompression_im (z : Plane) : (planeCompression z).im=z.im := rfl

theorem planeCompression_symm_re (z : Plane) :
    (planeCompression.symm z).re=unsqueeze z.re := rfl

theorem planeCompression_symm_im (z : Plane) : (planeCompression.symm z).im=z.im := rfl

def halfCenter (b : Bool) : Plane := (1/2:ℝ) • GlobalSelfPlumbing.center b

theorem planeCompression_hole (b : Bool) (z : Plane) (hz : ‖z‖≤portRadius) :
    planeCompression (GlobalSelfPlumbing.center b+z)=halfCenter b+z := by
  have hr : |z.re|≤1/4 := (Complex.abs_re_le_norm z).trans hz
  have hr' := abs_le.mp hr
  apply Complex.ext
  · rw [planeCompression_re]
    cases b
    · rw [show (GlobalSelfPlumbing.center false+z).re=1+z.re by simp [GlobalSelfPlumbing.center],
        squeeze_right (by linarith)]
      norm_num [halfCenter,GlobalSelfPlumbing.center,Complex.real_smul]
      ring
    · rw [show (GlobalSelfPlumbing.center true+z).re=-1+z.re by simp [GlobalSelfPlumbing.center],
        squeeze_left (by linarith)]
      norm_num [halfCenter,GlobalSelfPlumbing.center,Complex.real_smul]
      ring
  · rw [planeCompression_im]
    cases b <;> simp [halfCenter,GlobalSelfPlumbing.center,Complex.real_smul]

theorem planeCompression_symm_hole (b : Bool) (z : Plane) (hz : ‖z‖≤portRadius) :
    planeCompression.symm (halfCenter b+z)=GlobalSelfPlumbing.center b+z := by
  rw [←planeCompression_hole b z hz,Homeomorph.symm_apply_apply]

theorem planeCompression_mem_hole_iff (b : Bool) (z : Plane) :
    planeCompression z∈ball (halfCenter b) portRadius ↔ z∈ball (GlobalSelfPlumbing.center b) portRadius := by
  constructor
  · intro hz
    have hn : ‖planeCompression z-halfCenter b‖<portRadius := by simpa [dist_eq_norm] using mem_ball.mp hz
    have he := planeCompression_symm_hole b (planeCompression z-halfCenter b) hn.le
    rw [add_sub_cancel,Homeomorph.symm_apply_apply] at he
    rw [he]
    simpa [dist_eq_norm] using hn
  · intro hz
    have hn : ‖z-GlobalSelfPlumbing.center b‖<portRadius := by simpa [dist_eq_norm] using mem_ball.mp hz
    have he := planeCompression_hole b (z-GlobalSelfPlumbing.center b) hn.le
    rw [add_sub_cancel] at he
    rw [he]
    simpa [dist_eq_norm] using hn

/-- The group center is distinct from the side-label convention. -/
def groupCenter (k : Bool) : Plane := if k then 1 else -1

theorem center_halfCenter (k b : Bool) :
    groupCenter k+halfCenter b=TwoKinkPorts.center (k,!b) := by
  cases k <;> cases b <;> norm_num [groupCenter,halfCenter,GlobalSelfPlumbing.center,TwoKinkPorts.center,Complex.real_smul]

/-- Full planar map, not a supplied embedding of a generator. -/
def shiftedCompression (k : Bool) : Plane ≃ₜ Plane :=
  planeCompression.trans (Homeomorph.addLeft (groupCenter k))

theorem shiftedCompression_hole (k b : Bool) (z : Plane) (hz : ‖z‖≤portRadius) :
    shiftedCompression k (GlobalSelfPlumbing.center b+z)=TwoKinkPorts.center (k,!b)+z := by
  change groupCenter k+planeCompression (GlobalSelfPlumbing.center b+z)=_
  rw [planeCompression_hole b z hz,←add_assoc,center_halfCenter]

end Poincare4D.TwoKinkGeneratorTubes
