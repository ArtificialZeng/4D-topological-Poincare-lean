import ClaspRayCircle

/-! One actual radius-preserving map of both original complex coordinates.
Its inverse is explicit; the entire normal disk is fixed. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace Poincare4D.ClaspSourcePlacement
open Set Metric Topology Filter

def direction (z : ℂ) (hz : z≠0) : Circle :=
  ⟨(‖z‖⁻¹:ℝ) • z,mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_nonneg (norm_nonneg z),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)])⟩

theorem norm_direction (z : ℂ) (hz : z≠0) :
    ‖z‖ • (direction z hz:ℂ)=z := by
  change ‖z‖ • ((‖z‖⁻¹:ℝ) • z)=z
  rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz),one_smul]

theorem direction_smul (r : ℝ) (hr : 0<r) (q : Circle) :
    direction (r • (q:ℂ)) (smul_ne_zero (ne_of_gt hr) (Circle.coe_ne_zero q))=q := by
  apply Subtype.ext
  change (‖r • (q:ℂ)‖⁻¹:ℝ) • (r • (q:ℂ))=(q:ℂ)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,Circle.norm_coe,mul_one,
    smul_smul,inv_mul_cancel₀ (ne_of_gt hr),one_smul]

def radialAction (f : ℝ → Circle → Circle) (z : ℂ) : ℂ :=
  if hz : z=0 then 0 else ‖z‖ • (f ‖z‖ (direction z hz):ℂ)

theorem radialAction_norm (f : ℝ → Circle → Circle) (z : ℂ) : ‖radialAction f z‖=‖z‖ := by
  by_cases hz : z=0
  · simp [radialAction,hz]
  · rw [radialAction,dite_eq_right hz,norm_smul,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg z),Circle.norm_coe,mul_one]

theorem radialAction_comp (f g : ℝ → Circle → Circle)
    (h : ∀ r q, g r (f r q)=q) (z : ℂ) : radialAction g (radialAction f z)=z := by
  by_cases hz : z=0
  · simp [radialAction,hz]
  · have hn : radialAction f z≠0 := by
      intro he
      have hh:=radialAction_norm f z
      rw [he,norm_zero] at hh
      exact hz (norm_eq_zero.mp hh.symm)
    rw [radialAction,dite_eq_right hn,radialAction_norm]
    have hd : direction (radialAction f z) hn=f ‖z‖ (direction z hz) := by
      simp only [radialAction,dite_eq_right hz]
      exact direction_smul ‖z‖ (norm_pos_iff.mpr hz) _
    rw [hd,h,norm_direction]

theorem continuous_radialAction (f : ℝ → Circle → Circle)
    (hf : Continuous (fun p : ℝ × Circle => f p.1 p.2)) : Continuous (radialAction f) := by
  let U : Set ℂ := {z | z≠0}
  have hu : IsOpen U := isOpen_ne_fun continuous_id continuous_const
  have hd : Continuous (fun z : U => direction z.val z.property) := by
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.norm.inv₀ (fun z => norm_ne_zero_iff.mpr z.property)).smul continuous_subtype_val
  have hc : Continuous (fun z : U => radialAction f z) := by
    have he : (fun z : U => radialAction f z)=fun z : U => ‖z.val‖ • (f ‖z.val‖ (direction z.val z.property):ℂ) := by
      funext z
      exact dite_eq_right z.property
    rw [he]
    exact continuous_subtype_val.norm.smul
      (continuous_subtype_val.comp (hf.comp (continuous_subtype_val.norm.prodMk hd)))
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z=0
  · subst z
    rw [ContinuousAt,show radialAction f 0=0 by simp [radialAction],tendsto_zero_iff_norm_tendsto_zero]
    simpa only [ContinuousAt,norm_zero,radialAction_norm] using (continuous_norm.continuousAt (x:=(0:ℂ)))
  · exact (continuousOn_iff_continuous_domRestrict.mpr hc).continuousAt (hu.mem_nhds hz)

def radialVariable (f : ℝ → Circle ≃ₜ Circle)
    (hf : Continuous (fun p : ℝ × Circle => f p.1 p.2))
    (hi : Continuous (fun p : ℝ × Circle => (f p.1).symm p.2)) : ℂ ≃ₜ ℂ where
  toFun := radialAction (fun r => f r)
  invFun := radialAction (fun r => (f r).symm)
  left_inv := radialAction_comp _ _ (fun r q => (f r).symm_apply_apply q)
  right_inv := radialAction_comp _ _ (fun r q => (f r).apply_symm_apply q)
  continuous_toFun := continuous_radialAction _ hf
  continuous_invFun := continuous_radialAction _ hi

def amplitude (r : ℝ) : ℝ := min (1/3) (max 0 ((4/9)*(r-1/4)))

theorem amplitude_bounds (r : ℝ) : 0≤amplitude r ∧ amplitude r≤1/3 :=
  ⟨le_min (by norm_num) (le_max_left _ _),min_le_left _ _⟩

def displacement (side : Bool) (r : ℝ) : Shift :=
  ⟨(if side then -1 else 1)*amplitude r,by
    have h:=amplitude_bounds r
    cases side <;> constructor <;> dsimp <;> linarith⟩

theorem continuous_displacement (side : Bool) : Continuous (displacement side) := by
  apply Continuous.subtype_mk
  unfold amplitude
  fun_prop

theorem displacement_small (side : Bool) (r : ℝ) (hr : r≤1/4) :
    displacement side r=⟨0,by norm_num⟩ := by
  apply Subtype.ext
  have h : (4/9)*(r-1/4)≤0 := by linarith
  change (if side then -1 else 1)*min (1/3) (max 0 ((4/9)*(r-1/4)))=0
  rw [max_eq_left h,min_eq_right (by norm_num : (0:ℝ)≤1/3),mul_zero]

def unitDisplacement (side : Bool) : Shift := ⟨(if side then -1 else 1)/3,by cases side <;> norm_num⟩

theorem displacement_one (side : Bool) : displacement side 1=unitDisplacement side := by
  apply Subtype.ext
  cases side <;> norm_num [displacement,unitDisplacement,amplitude]

/-- One plane homeomorphism, with a radial interpolation that fixes every
point of the full original normal disk. Its angular inverse is `ray`. -/
def plane (side : Bool) : ℂ ≃ₜ ℂ :=
  radialVariable (fun r => angular (displacement side r))
    (continuous_unray.comp ((continuous_displacement side).comp continuous_fst |>.prodMk continuous_snd))
    (continuous_ray.comp ((continuous_displacement side).comp continuous_fst |>.prodMk continuous_snd))

theorem plane_norm (side : Bool) (z : ℂ) : ‖plane side z‖=‖z‖ := radialAction_norm _ z

theorem plane_small (side : Bool) (z : ℂ) (hz : ‖z‖≤1/4) : plane side z=z := by
  by_cases h : z=0
  · simp [plane,radialVariable,radialAction,h]
  · change radialAction (fun r => angular (displacement side r)) z=z
    rw [radialAction,dite_eq_right h,displacement_small side ‖z‖ hz,angular_zero,norm_direction]

theorem plane_circle (side : Bool) (q : Circle) :
    plane side (q:ℂ)=(angular (unitDisplacement side) q:ℂ) := by
  change radialAction (fun r => angular (displacement side r)) (q:ℂ)=_
  rw [radialAction,dite_eq_right (Circle.coe_ne_zero q),Circle.norm_coe,one_smul,displacement_one]
  congr 2
  apply Subtype.ext
  change (‖(q:ℂ)‖⁻¹:ℝ) • (q:ℂ)=(q:ℂ)
  rw [Circle.norm_coe,inv_one,one_smul]

theorem plane_ray (side : Bool) (q : Circle) :
    plane side (ray (unitDisplacement side) q:ℂ)=(q:ℂ) := by
  rw [plane_circle]
  exact congrArg (fun q : Circle => (q:ℂ)) (unray_ray (unitDisplacement side) q)

/-- A single ambient map of both coordinates. In particular, no independent
maps are assigned to overlapping band, foot, and generator pieces. -/
def ambientCross : (ℂ × ℂ) ≃ₜ (ℂ × ℂ) := (plane false).prodCongr (plane true)

theorem ambientCross_norms (p : ℂ × ℂ) :
    ‖(ambientCross p).1‖=‖p.1‖ ∧ ‖(ambientCross p).2‖=‖p.2‖ :=
  ⟨plane_norm false p.1,plane_norm true p.2⟩

end Poincare4D.ClaspSourcePlacement
