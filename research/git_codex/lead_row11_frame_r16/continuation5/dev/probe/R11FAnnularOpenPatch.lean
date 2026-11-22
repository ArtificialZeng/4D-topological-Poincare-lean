import R11FAnnularProduct

noncomputable section

namespace Poincare4D.R11F

open Set Function Metric Topology TopologicalSpace
open scoped ContinuousMap

private def punctured : Set ℂ := {z | z ≠ 0}

private def radialValue (r : ℝ) (z : ℂ) : ℂ :=
  (max r (min (2*r) ‖z‖) : ℝ) * (z / (‖z‖ : ℂ))

private theorem normCast_nonzero {z : ℂ} (hz : z ≠ 0) : (↑‖z‖ : ℂ) ≠ 0 := by
  exact_mod_cast norm_ne_zero_iff.mpr hz

private theorem radialValue_norm {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ≠ 0) :
    ‖radialValue r z‖ = max r (min (2*r) ‖z‖) := by
  have hm : 0 ≤ max r (min (2*r) ‖z‖) := hr.le.trans (le_max_left _ _)
  rw [radialValue,norm_mul,Complex.norm_real,Real.norm_of_nonneg hm,norm_div,
    Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),div_self (norm_ne_zero_iff.mpr hz),mul_one]

private def radiallyClamp {r : ℝ} (hr : 0 < r) : C(punctured,annulus r) := by
  have hn (z : punctured) : radialValue r z.val ∈ annulus r := by
    change r ≤ ‖radialValue r z.val‖ ∧ ‖radialValue r z.val‖ ≤ 2*r
    rw [radialValue_norm hr z.property]
    exact ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
  have hcast : Continuous (fun z : punctured => ((‖z.val‖ : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp continuous_subtype_val.norm
  refine ⟨fun z => ⟨radialValue r z.val,hn z⟩,?_⟩
  exact (((Complex.continuous_ofReal.comp
    (continuous_const.max (continuous_const.min continuous_subtype_val.norm))).mul
      (continuous_subtype_val.div hcast (fun z => normCast_nonzero z.property))).subtype_mk hn)

private theorem radiallyClamp_fixed {r : ℝ} (hr : 0 < r) (z : annulus r) (hz : z.val ≠ 0) :
    radiallyClamp hr ⟨z.val,hz⟩ = z := by
  apply Subtype.ext
  change (max r (min (2*r) ‖z.val‖) : ℝ) * (z.val / (‖z.val‖ : ℂ)) = z.val
  rw [min_eq_right z.property.2,max_eq_right z.property.1]
  field_simp [normCast_nonzero hz]

section Twist
variable {r : ℝ} {hr : 0 < r} {a b : C(GaugeCircle r,Circle)}
    (E : AnnularCalibration hr a b)

private def extendedAngle (z : ℂ) : ℂ :=
  if hz : z ≠ 0 then (E.angle (radiallyClamp hr ⟨z,hz⟩) : ℂ) else 1

private theorem extendedAngle_nz (z : punctured) : extendedAngle E z.val ≠ 0 := by
  have hz : z.val ≠ 0 := z.property
  rw [extendedAngle,dite_eq_left hz]
  exact Circle.coe_ne_zero _

private theorem extendedAngle_continuousOn : ContinuousOn (extendedAngle E) punctured := by
  rw [continuousOn_iff_continuous_domRestrict]
  convert (continuous_subtype_val.comp (E.angle.continuous.comp (radiallyClamp hr).continuous)) using 1
  funext z
  exact dite_eq_left z.property

private def openFibers : Set (ℂ × ℂ) := {p | p.1 ≠ 0}

private theorem extendedAngle_fst_continuousOn :
    ContinuousOn (fun p : ℂ × ℂ => extendedAngle E p.1) openFibers :=
  (extendedAngle_continuousOn E).comp continuous_fst.continuousOn (fun _ hp => hp)

/-- The continuous annular phase extends to an open fiber rotation by
radial clamping on the punctured base. It preserves the base coordinate. -/
def AnnularCalibration.openRotation : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ) where
  toFun p := (p.1,extendedAngle E p.1 * p.2)
  invFun p := (p.1,(extendedAngle E p.1)⁻¹ * p.2)
  source := openFibers
  target := openFibers
  map_source' _ hp := hp
  map_target' _ hp := hp
  left_inv' p hp := by
    refine Prod.ext rfl ?_
    change (extendedAngle E p.1)⁻¹ * (extendedAngle E p.1 * p.2) = p.2
    rw [← mul_assoc,inv_mul_cancel₀ (extendedAngle_nz E ⟨p.1,hp⟩),one_mul]
  right_inv' p hp := by
    refine Prod.ext rfl ?_
    change extendedAngle E p.1 * ((extendedAngle E p.1)⁻¹ * p.2) = p.2
    rw [← mul_assoc,mul_inv_cancel₀ (extendedAngle_nz E ⟨p.1,hp⟩),one_mul]
  open_source := isOpen_ne_fun continuous_fst continuous_const
  open_target := isOpen_ne_fun continuous_fst continuous_const
  continuousOn_toFun := continuous_fst.continuousOn.prodMk
    ((extendedAngle_fst_continuousOn E).mul continuous_snd.continuousOn)
  continuousOn_invFun := continuous_fst.continuousOn.prodMk
    (((extendedAngle_fst_continuousOn E).inv₀
      (fun p hp => extendedAngle_nz E ⟨p.1,hp⟩)).mul continuous_snd.continuousOn)

theorem AnnularCalibration.openRotation_exact (z : annulus r) (w : ℂ) :
    (z.val,w) ∈ E.openRotation.source ∧
      E.openRotation (z.val,w) = (z.val,(E.angle z : ℂ)*w) := by
  have hz : z.val ≠ 0 := by
    intro h
    have hp := z.property.1
    change r ≤ ‖z.val‖ at hp
    rw [h,norm_zero] at hp
    exact hr.not_ge hp
  refine ⟨hz,?_⟩
  change (z.val,extendedAngle E z.val*w) = _
  rw [extendedAngle,dite_eq_left hz,radiallyClamp_fixed hr z hz]

end Twist

section Patch

variable {S : Type} [TopologicalSpace S] {r n : ℝ} {ret : C(disk r × disk n,S)}
    {g : C(disk (2*r),S)} {D A : Set S}
    (K : RelativePhaseRead r n ret g D A) (hr : 0 < r)
    (E : AnnularCalibration hr K.seamGauge K.outerGauge)

def RelativePhaseRead.calibratedOpenPatch : OpenPartialHomeomorph (ℂ × ℂ) S :=
  E.openRotation.trans K.tube

/-- With the full comparison-tube domain, the compact calibrated product
has this explicit open extension. The extension is still indexed by the
literal measured frame. -/
theorem RelativePhaseRead.calibratedOpenPatch_exact (room : FullAnnularTube K)
    (z : annulus r) (w : disk n) :
    (z.val,w.val) ∈ (K.calibratedOpenPatch hr E).source ∧
      K.calibratedOpenPatch hr E (z.val,w.val) = K.calibratedProduct hr room E (z,w) := by
  obtain ⟨hs,he⟩ := E.openRotation_exact z w.val
  refine ⟨?_,?_⟩
  · rw [RelativePhaseRead.calibratedOpenPatch,OpenPartialHomeomorph.trans_source]
    refine ⟨hs,?_⟩
    change E.openRotation (z.val,w.val) ∈ K.tube.source
    rw [he]
    exact room (E.rotate (z,w)).1 (E.rotate (z,w)).2
  · change K.tube (E.openRotation (z.val,w.val)) = _
    rw [he]
    rfl

theorem reference_calibrated_open_patch :
    ∃ M : FittedAmbientModel, ∃ K : RelativePhaseRead (1/2 : ℝ) (1/2 : ℝ)
      M.localModel.marked.returnedProduct M.localModel.marked.coreShadow.glue modelD modelA,
      ∃ (room : FullAnnularTube K) (E : AnnularCalibration (by norm_num) K.seamGauge K.outerGauge),
        ∀ (z : annulus (1/2 : ℝ)) (w : disk (1/2 : ℝ)),
          (z.val,w.val) ∈ (K.calibratedOpenPatch (by norm_num) E).source := by
  obtain ⟨M,K,room,E,_⟩ := reference_annular_product_nonempty
  exact ⟨M,K,room,E,fun z w => (K.calibratedOpenPatch_exact (by norm_num) E room z w).1⟩

end Patch
end Poincare4D.R11F
