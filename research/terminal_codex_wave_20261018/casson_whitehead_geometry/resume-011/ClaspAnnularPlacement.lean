import ClaspMixedPlacement

/-! An actual whole-normal-disk placement chart, with its explicit inverse.
The domain and codomain of this chart are stated literally; no global sphere
extension or marked-foot comparison is asserted. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Poincare4D.ClaspSimultaneousPlacement
open Set Metric Topology
open IndependentSignedClasp ClaspRelativeCut ClaspSourcePlacement

abbrev PositiveNormal := {v : ℂ // -1<v.re}
abbrev PolarSpace := {p : ℝ × ℂ // (⟨p.1,p.2.re⟩:ℂ)≠0}

def planarPart (p : ℝ × ℂ) : ℂ := ⟨p.1,p.2.re⟩

def annularWide (p : Circle × PositiveNormal) : ℝ × ℂ :=
  ((1+p.2.val.re)*(p.1:ℂ).re,⟨(1+p.2.val.re)*(p.1:ℂ).im,p.2.val.im⟩)

theorem planarPart_annularWide (p : Circle × PositiveNormal) :
    planarPart (annularWide p)=(1+p.2.val.re:ℝ) • (p.1:ℂ) := by
  apply Complex.ext <;> simp [planarPart,annularWide,Complex.real_smul]

theorem norm_planarPart_annularWide (p : Circle × PositiveNormal) :
    ‖planarPart (annularWide p)‖=1+p.2.val.re := by
  rw [planarPart_annularWide,norm_smul,Real.norm_eq_abs,
    abs_of_pos (by linarith [p.2.property] : 0<1+p.2.val.re),Circle.norm_coe,mul_one]

def annularForward (p : Circle × PositiveNormal) : PolarSpace :=
  ⟨annularWide p,by
    change planarPart (annularWide p)≠0
    apply norm_ne_zero_iff.mp
    rw [norm_planarPart_annularWide]
    linarith [p.2.property]⟩

def annularBackward (p : PolarSpace) : Circle × PositiveNormal :=
  (ClaspSourcePlacement.direction (planarPart p.val) p.property,
   ⟨⟨‖planarPart p.val‖-1,p.val.2.im⟩,by
     change -1<‖planarPart p.val‖-1
     have hp : 0<‖planarPart p.val‖ := norm_pos_iff.mpr p.property
     linarith⟩)

theorem annularBackward_forward (p : Circle × PositiveNormal) :
    annularBackward (annularForward p)=p := by
  apply Prod.ext
  · apply Subtype.ext
    change ‖planarPart (annularWide p)‖⁻¹ • planarPart (annularWide p)=(p.1:ℂ)
    rw [norm_planarPart_annularWide,planarPart_annularWide,smul_smul,
      inv_mul_cancel₀ (by linarith [p.2.property] : (1+p.2.val.re)≠0),one_smul]
  · apply Subtype.ext
    apply Complex.ext
    · change ‖planarPart (annularWide p)‖-1=p.2.val.re
      rw [norm_planarPart_annularWide]
      ring
    · rfl

theorem annularForward_backward (p : PolarSpace) :
    annularForward (annularBackward p)=p := by
  apply Subtype.ext
  have h:=norm_direction (planarPart p.val) p.property
  apply Prod.ext
  · have hh:=congrArg Complex.re h
    change (1+(‖planarPart p.val‖-1))*
      (ClaspSourcePlacement.direction (planarPart p.val) p.property:ℂ).re=p.val.1
    rw [show 1+(‖planarPart p.val‖-1)=‖planarPart p.val‖ by ring]
    simpa only [Complex.smul_re,smul_eq_mul,planarPart] using hh
  · apply Complex.ext
    · have hh:=congrArg Complex.im h
      change (1+(‖planarPart p.val‖-1))*
        (ClaspSourcePlacement.direction (planarPart p.val) p.property:ℂ).im=p.val.2.re
      rw [show 1+(‖planarPart p.val‖-1)=‖planarPart p.val‖ by ring]
      simpa only [Complex.smul_im,smul_eq_mul,planarPart] using hh
    · rfl

theorem continuous_planarPart : Continuous planarPart :=
  continuous_complex_mk continuous_fst (Complex.continuous_re.comp continuous_snd)

theorem continuous_annularForward : Continuous annularForward := by
  apply Continuous.subtype_mk
  apply Continuous.prodMk
  · fun_prop
  · exact continuous_complex_mk (by fun_prop) (by fun_prop)

theorem continuous_annularBackward : Continuous annularBackward := by
  apply Continuous.prodMk
  · apply Continuous.subtype_mk
    change Continuous (fun p : PolarSpace => ‖planarPart p.val‖⁻¹ • planarPart p.val)
    have h : Continuous (fun p : PolarSpace => planarPart p.val) :=
      continuous_planarPart.comp continuous_subtype_val
    exact (h.norm.inv₀ (fun p => norm_ne_zero_iff.mpr p.property)).smul h
  · apply Continuous.subtype_mk
    exact continuous_complex_mk
      ((continuous_planarPart.comp continuous_subtype_val).norm.sub continuous_const)
      (Complex.continuous_im.comp (continuous_snd.comp continuous_subtype_val))

def annularChart : (Circle × PositiveNormal) ≃ₜ PolarSpace where
  toFun := annularForward
  invFun := annularBackward
  left_inv := annularBackward_forward
  right_inv := annularForward_backward
  continuous_toFun := continuous_annularForward
  continuous_invFun := continuous_annularBackward

def normalInclusion (v : Disk) : PositiveNormal :=
  ⟨v,by have h:=abs_le.mp (disk_re v); linarith⟩

theorem annularChart_closed_disk (p : Torus) :
    (annularChart (p.1,normalInclusion p.2)).val=annular p := by
  change annularWide (p.1,normalInclusion p.2)=annular p
  apply Prod.ext
  · simp [annularWide,annular,base,radial,normalInclusion]
  · apply Complex.ext <;> simp [annularWide,annular,base,radial,normalInclusion]

/-- An explicit inverse recovers every normal parameter, not only the core or
its framing parallel. The domain is the actual chart image, not all of S3. -/
def placedBandChart (b side : Bool) (p : Band side) : PolarSpace :=
  ⟨(placement b side).symm
    (((ClaspBandShear.mixedBand b side p).1:ℝ),
      ((ClaspBandShear.mixedBand b side p).2.val).2),by
    rw [←placement_mixedBand,Homeomorph.symm_apply_apply,←annularChart_closed_disk]
    exact (annularChart ((bandParameters side p).1,normalInclusion p.2)).property⟩

theorem whole_band_recovery (b side : Bool) (p : Band side) :
    annularChart.symm (placedBandChart b side p)=
      ((bandParameters side p).1,normalInclusion p.2) := by
  have he : placedBandChart b side p=
      annularChart ((bandParameters side p).1,normalInclusion p.2) := by
    apply Subtype.ext
    change (placement b side).symm
      (((ClaspBandShear.mixedBand b side p).1:ℝ),
       ((ClaspBandShear.mixedBand b side p).2.val).2)=_
    rw [←placement_mixedBand,Homeomorph.symm_apply_apply]
    exact (annularChart_closed_disk (bandParameters side p)).symm
  rw [he,Homeomorph.symm_apply_apply]

end Poincare4D.ClaspSimultaneousPlacement
