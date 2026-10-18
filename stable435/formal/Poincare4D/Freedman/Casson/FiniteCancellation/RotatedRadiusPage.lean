import Poincare4D.Freedman.Casson.FiniteCancellation.BoundaryRadiusFamily

/-! The actual parent-side normal strip, with its moving boundary lying
on the ORIGINAL attaching normal circle. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
namespace Poincare4D.CassonNormalProduct
open Set Metric Topology
open DifferentialGeometry.Topology GlobalSelfPlumbing GlobalPlumbingBoundaryDefs
open CoreFramedTubeBridge GeneratorRadiusChange GeneratorCompression
open Round6ActualCapNeighborhood
variable {r S : ℝ}

theorem halfChord_pos (hr : 0<r) (v : Transverse r) : 0<halfChord r v := by
  apply Real.sqrt_pos.mpr
  have hv := v.property
  nlinarith [mul_nonneg (sub_nonneg.mpr hv.2) (sub_nonneg.mpr hv.1)]

theorem halfChord_sq (_hr : 0<r) (v : Transverse r) :
    (halfChord r v)^2+(v:ℝ)^2=r^2 := by
  have hv := v.property
  have hn : 0≤r*r-(v:ℝ)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hv.2) (sub_nonneg.mpr hv.1)]
  rw [halfChord,Real.sq_sqrt hn]
  ring

def chordParameter (hr : 0<r) (hrS : r<S) (v : Transverse r) : Ioo (0:ℝ) S :=
  ⟨halfChord r v,halfChord_pos hr v,by
    have hh := halfChord_sq hr v
    have hp := halfChord_pos hr v
    have hle : halfChord r v≤r := by nlinarith [sq_nonneg (v:ℝ)]
    exact hle.trans_lt hrS⟩

theorem continuous_chordParameter (hr : 0<r) (hrS : r<S) :
    Continuous (chordParameter hr hrS) := by
  apply Continuous.subtype_mk
  unfold halfChord
  fun_prop

/-- This is literal covariance in the whole periodic chart, not a germ. -/
theorem boundaryAction_interiorTube (negative : Bool) (v : ℝ)
    (p : TubeDomain negative) (w : ball (0:Plane) (ExplicitProtectedTube.radius negative))
    (hw : (w:Plane)=⟨(p.2:Plane).re,(p.2:Plane).im+v⟩) :
    boundaryAction negative (v,ExplicitProtectedTube.interiorTube negative p)=
      ExplicitProtectedTube.interiorTube negative (p.1,w) := by
  change boundaryAction negative (v,BoundaryPeriodicFamily.periodicFamily negative _)=
    BoundaryPeriodicFamily.periodicFamily negative _
  rw [boundaryAction_periodicFamily]
  apply congrArg (BoundaryPeriodicFamily.periodicFamily negative)
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · apply Subtype.ext
      change (p.2:Plane).re=(w:Plane).re
      have hh:=congrArg Complex.re hw
      exact hh.symm
    · change (p.2:Plane).im+v=(w:Plane).im
      exact congrArg Complex.im hw.symm

private theorem inverse_norm_lt (hr : 0<r) (hrS : r<S)
    (q : Ioo (0:ℝ) S) (z : Plane) (hz : ‖z‖<(q:ℝ)) :
    ‖(normalHomeomorph hr hrS q).symm z‖<r := by
  let w : Plane := (r/(q:ℝ)) • z
  have hw : ‖w‖<r := by
    change ‖(r/(q:ℝ)) • z‖<r
    rw [norm_smul,Real.norm_of_nonneg (div_pos hr q.property.1).le]
    calc
      r/(q:ℝ)*‖z‖ < r/(q:ℝ)*(q:ℝ) := mul_lt_mul_of_pos_left hz (div_pos hr q.property.1)
      _ = r := div_mul_cancel₀ _ q.property.1.ne'
  have he : normalHomeomorph hr hrS q w=z := by
    rw [normalHomeomorph_inner hr hrS q hw.le]
    change ((q:ℝ)/r) • ((r/(q:ℝ)) • z)=z
    rw [smul_smul]
    have h : (q:ℝ)/r*(r/(q:ℝ))=1 := by field_simp [hr.ne',q.property.1.ne']
    rw [h,one_smul]
  rw [←he,Homeomorph.symm_apply_apply]
  exact hw

/-- A retained page point never enters the removed ORIGINAL open tube
under the chord-corrected normal action. -/
theorem rotatedRadius_page_not_openTube (negative : Bool) (hr : 0<r)
    (hrS : 3*r/2<S) (hSR : S<ExplicitProtectedTube.radius negative)
    (hstrip : S≤GeneratorOutsideRibbon.radius)
    (H : Ioo (0:ℝ) S → BoundarySpace negative ≃ₜ BoundarySpace negative)
    (hH : ∀q p,H q (ExplicitProtectedTube.interiorTube negative p)=
      ExplicitProtectedTube.interiorTube negative (tubeRadiusHomeomorph negative hr (by linarith) hSR q p))
    (hpage : ∀q x,((H q x:BoundarySpace negative):Space negative)∈GeneratorSeifertSurface.surfaceSet negative ↔
      (x:Space negative)∈GeneratorSeifertSurface.surfaceSet negative)
    (v : Transverse r) (x : KeptSurface negative ((show r<S by linarith).trans hSR))
    (hx : (x.val:Space negative)∈GeneratorSeifertSurface.surfaceSet negative) :
    boundaryAction negative ((v:ℝ),H (chordParameter hr (by linarith) v) x.val)∉
      range (openTube negative ((show r<S by linarith).trans hSR)) := by
  rintro ⟨p,hp⟩
  let w : Plane := ⟨(p.2:Plane).re,(p.2:Plane).im-(v:ℝ)⟩
  have hrS' : r<S := by linarith
  have hvabs : |(v:ℝ)|≤r/2 := abs_le.mpr ⟨by linarith [v.property.1],v.property.2⟩
  have hpNorm := mem_ball_zero_iff.mp p.2.property
  have hwNorm : ‖w‖<S := by
    have he : w=(p.2:Plane)-((v:ℝ):Plane)*Complex.I := by
      apply Complex.ext <;> simp [w]
    rw [he]
    apply (norm_sub_le _ _).trans_lt
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
    linarith
  let wp : ball (0:Plane) (ExplicitProtectedTube.radius negative) :=
    ⟨w,mem_ball_zero_iff.mpr (hwNorm.trans hSR)⟩
  let pp : TubeDomain negative := (p.1,Set.inclusion (ball_subset_ball (hrS'.trans hSR).le) p.2)
  have hact := boundaryAction_interiorTube negative (-(v:ℝ)) pp wp (by
    apply Complex.ext <;> simp [wp,w,pp,sub_eq_add_neg])
  have he : H (chordParameter hr hrS' v) x.val=
      ExplicitProtectedTube.interiorTube negative (p.1,wp) := by
    have hh := congrArg (fun y=>boundaryAction negative (-(v:ℝ),y)) hp
    change boundaryAction negative (-(v:ℝ),ExplicitProtectedTube.interiorTube negative pp)=_ at hh
    rw [hact] at hh
    apply Subtype.ext
    have hh' := congrArg (fun y : BoundarySpace negative=>(y:Space negative)) hh
    change _=parentAction negative (-(v:ℝ),parentAction negative ((v:ℝ),_)) at hh'
    rw [parentAction_add,neg_add_cancel,parentAction_zero] at hh'
    exact hh'.symm
  have hwpage : (ExplicitProtectedTube.interiorTube negative (p.1,wp):Space negative)∈
      GeneratorSeifertSurface.surfaceSet negative := by
    rw [←he]
    exact (hpage _ _).mpr hx
  have hwim : w.im=0 := by
    have hu : |w.re|≤GeneratorOutsideRibbon.radius :=
      (Complex.abs_re_le_norm w).trans (hwNorm.le.trans hstrip)
    have hsmall : GeneratorOutsideRibbon.radius<1 := by
      have hgap : BoundaryPeriodicLocal.gap<1 := by
        norm_num [BoundaryPeriodicLocal.gap,portRadius,normalRadius]
      exact (GeneratorOutsideRibbon.radius_lt_width.trans BoundaryPeriodicFamily.width_lt_local).trans hgap
    have hv' : |w.im|<1 :=
      (Complex.abs_im_le_norm w).trans_lt (hwNorm.trans_le (hstrip.trans hsmall.le))
    exact (GeneratorSeifertSurface.periodicFamily_mem_surfaceSet_iff negative p.1 _ hu hv').mp hwpage
  have hpIm : (p.2:Plane).im=(v:ℝ) := by simpa [w,sub_eq_zero] using hwim
  have hwChord : ‖w‖<halfChord r v := by
    have hwre : w.re=(p.2:Plane).re := rfl
    have hwq : ‖w‖^2+(v:ℝ)^2=‖(p.2:Plane)‖^2 := by
      rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply,hwim,hwre,hpIm]
      ring
    have hch := halfChord_sq hr v
    have hchpos := halfChord_pos hr v
    nlinarith [norm_nonneg w,norm_nonneg (p.2:Plane)]
  let back := (tubeRadiusHomeomorph negative hr hrS' hSR (chordParameter hr hrS' v)).symm (p.1,wp)
  have hbNorm : ‖(back.2:Plane)‖<r := inverse_norm_lt hr hrS' _ w hwChord
  have hback : x.val=ExplicitProtectedTube.interiorTube negative back := by
    apply (H (chordParameter hr hrS' v)).injective
    rw [hH]
    exact he.trans (congrArg (ExplicitProtectedTube.interiorTube negative)
      ((tubeRadiusHomeomorph negative hr hrS' hSR _).apply_symm_apply _).symm)
  exact x.property.2 ⟨(back.1,⟨back.2,mem_ball_zero_iff.mpr hbNorm⟩),hback.symm⟩

end Poincare4D.CassonNormalProduct
