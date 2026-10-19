import Poincare4D.HalfRadialShell

/-! Actual half-outside collars, with the complete inner-port torus
parameter preserved pointwise, including the normal disk boundary. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ParentHalfOutsideCollar
open Set Metric Topology
open GlobalSelfPlumbing
open ActualParentKirbyBridge

abbrev NormalDisk := closedBall (0 : Plane) normalRadius

theorem one_le_dist_opposite (b : Bool) (z : Plane) (hz : sideCondition b z) :
    1 ≤ dist z (GlobalSelfPlumbing.center (!b)) := by
  have h := Complex.abs_re_le_norm (z-GlobalSelfPlumbing.center (!b))
  rw [dist_eq_norm]
  have hre : 1 ≤ |(z-GlobalSelfPlumbing.center (!b)).re| := by
    cases b
    · change 0 ≤ z.re at hz
      rw [show (z-GlobalSelfPlumbing.center (!false)).re=z.re+1 by simp [GlobalSelfPlumbing.center]]
      rw [abs_of_nonneg (by linarith)]
      linarith
    · change z.re ≤ 0 at hz
      rw [show (z-GlobalSelfPlumbing.center (!true)).re=z.re-1 by simp [GlobalSelfPlumbing.center]]
      rw [abs_of_nonpos (by linarith)]
      linarith
  exact hre.trans h

theorem shell_translate_mem_outside (b : Bool) (v : shell b) :
    GlobalSelfPlumbing.center b+(v : Plane) ∈ outsideBase := by
  have hv := (mem_shiftedHalf b v).mp v.property.1
  have hd (c : Bool) : portRadius ≤ dist (GlobalSelfPlumbing.center b+(v : Plane))
      (GlobalSelfPlumbing.center c) := by
    by_cases hc : c=b
    · subst c
      simpa only [dist_eq_norm,add_sub_cancel_left] using v.property.2
    · have he : c = !b := by cases b <;> cases c <;> simp_all
      rw [he]
      exact (by norm_num : portRadius ≤ (1:ℝ)).trans (one_le_dist_opposite b _ hv.2)
  refine ⟨mem_closedBall_zero_iff.mpr hv.1,?_⟩
  rintro (h | h)
  · exact (not_lt_of_ge (hd false)) (by simpa [GlobalSelfPlumbing.center] using h)
  · exact (not_lt_of_ge (hd true)) (by simpa [GlobalSelfPlumbing.center] using h)

def shellToHalf (b : Bool) (p : shell b × NormalDisk) : halfOutside b :=
  ⟨(⟨GlobalSelfPlumbing.center b+(p.1 : Plane),shell_translate_mem_outside b p.1⟩,p.2),
    ((mem_shiftedHalf b p.1).mp p.1.property.1).2⟩

theorem outsideBase_dist_center (z : outsideBase) (b : Bool) :
    portRadius ≤ dist (z : Plane) (GlobalSelfPlumbing.center b) := by
  apply le_of_not_gt
  intro h
  cases b
  · exact z.property.2 (Or.inl (by simpa [GlobalSelfPlumbing.center] using h))
  · exact z.property.2 (Or.inr (by simpa [GlobalSelfPlumbing.center] using h))

def halfToShell (b : Bool) (p : halfOutside b) : shell b × NormalDisk :=
  (⟨(p.val.1 : Plane)-GlobalSelfPlumbing.center b,by
    have he : GlobalSelfPlumbing.center b+((p.val.1 : Plane)-GlobalSelfPlumbing.center b) =
        (p.val.1 : Plane) := by abel
    refine ⟨(mem_shiftedHalf b _).mpr ?_,?_⟩
    · rw [he]
      exact ⟨mem_closedBall_zero_iff.mp p.val.1.property.1,p.property⟩
    · simpa only [dist_eq_norm] using outsideBase_dist_center p.val.1 b⟩,p.val.2)

theorem halfToShell_shellToHalf (b : Bool) (p : shell b × NormalDisk) :
    halfToShell b (shellToHalf b p) = p := by
  apply Prod.ext
  · apply Subtype.ext
    change GlobalSelfPlumbing.center b+(p.1 : Plane)-GlobalSelfPlumbing.center b = (p.1 : Plane)
    abel
  · rfl

theorem shellToHalf_halfToShell (b : Bool) (p : halfOutside b) :
    shellToHalf b (halfToShell b p) = p := by
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    change GlobalSelfPlumbing.center b+((p.val.1 : Plane)-GlobalSelfPlumbing.center b) = (p.val.1 : Plane)
    abel
  · rfl

def shellHalfHomeomorph (b : Bool) : shell b × NormalDisk ≃ₜ halfOutside b where
  toFun := shellToHalf b
  invFun := halfToShell b
  left_inv := halfToShell_shellToHalf b
  right_inv := shellToHalf_halfToShell b
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      exact continuous_const.add (continuous_subtype_val.comp continuous_fst)
    · exact continuous_snd
  continuous_invFun := by
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      exact ((continuous_subtype_val.comp continuous_fst).comp continuous_subtype_val).sub continuous_const
    · exact continuous_snd.comp continuous_subtype_val

private def collarParameters : Torus × unitInterval ≃ₜ RaySource × NormalDisk where
  toFun p := ((p.1.1,p.2),p.1.2)
  invFun p := ((p.1.1,p.2),p.1.2)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Genuine half-outside collar. Its inner torus is the original actual
port, with the original angle and normal disk unchanged. -/
def halfCollarHomeomorph (b : Bool) : Torus × unitInterval ≃ₜ halfOutside b :=
  collarParameters.trans (((radialHomeomorph b).prodCongr (Homeomorph.refl NormalDisk)).trans
    (shellHalfHomeomorph b))

theorem halfCollarHomeomorph_base (b : Bool) (z : sphere (0 : Plane) portRadius)
    (w : NormalDisk) (t : unitInterval) :
    (((halfCollarHomeomorph b ((z,w),t)).val.1) : Plane) =
      GlobalSelfPlumbing.center b+(1+(t:ℝ)*(roof b z-1)) • (z : Plane) := rfl

theorem halfCollarHomeomorph_normal (b : Bool) (z : sphere (0 : Plane) portRadius)
    (w : NormalDisk) (t : unitInterval) :
    (halfCollarHomeomorph b ((z,w),t)).val.2 = w := rfl

theorem halfCollarHomeomorph_zero (b : Bool) (p : Torus) :
    halfCollarHomeomorph b (p,0) = ⟨outsidePort b p,outsidePorts_side (b,p)⟩ := by
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    rw [halfCollarHomeomorph_base]
    change GlobalSelfPlumbing.center b+(1+(0:ℝ)*(roof b p.1-1)) • (p.1 : Plane) =
      GlobalSelfPlumbing.center b+(p.1 : Plane)
    simp
  · rfl

theorem halfCollarHomeomorph_zero_sigma (a : Ports) :
    (⟨a.1,halfCollarHomeomorph a.1 (a.2,0)⟩ : CutOutside) = cutOutsidePorts a := by
  exact congrArg (Sigma.mk a.1) (halfCollarHomeomorph_zero a.1 a.2)

theorem halfCollarHomeomorph_one (b : Bool) (z : sphere (0 : Plane) portRadius) (w : NormalDisk) :
    (((halfCollarHomeomorph b ((z,w),1)).val.1) : Plane) =
      GlobalSelfPlumbing.center b+roof b z • (z : Plane) := by
  rw [halfCollarHomeomorph_base]
  simp

theorem halfCollarHomeomorph_symm_normal (b : Bool) (p : halfOutside b) :
    ((halfCollarHomeomorph b).symm p).1.2 = p.val.2 := rfl

theorem halfCollarHomeomorph_symm_base (b : Bool) (p : halfOutside b) :
    (((halfCollarHomeomorph b).symm p).1.1 : Plane) =
      (portRadius/‖(p.val.1 : Plane)-GlobalSelfPlumbing.center b‖) •
        ((p.val.1 : Plane)-GlobalSelfPlumbing.center b) := rfl

theorem halfCollarHomeomorph_symm_time (b : Bool) (p : halfOutside b) :
    (((halfCollarHomeomorph b).symm p).2 : ℝ) =
      (‖(p.val.1 : Plane)-GlobalSelfPlumbing.center b‖/portRadius-1) /
        (roof b ((halfCollarHomeomorph b).symm p).1.1-1) := rfl

end Poincare4D.ParentHalfOutsideCollar
