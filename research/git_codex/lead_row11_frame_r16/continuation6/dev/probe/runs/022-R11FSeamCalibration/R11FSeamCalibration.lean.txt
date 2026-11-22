import R11FAnnularOpenPatch

noncomputable section

namespace Poincare4D.R11F

open Set Metric Topology TopologicalSpace ReferenceWhitneyIsotopy
open scoped ContinuousMap

variable {S : Type} [TopologicalSpace S] {r n : ℝ}
  {ret : C(disk r × disk n,S)} {g : C(disk (2*r),S)} {D A : Set S} {p q : S}
  (K : RelativePhaseRead r n ret g D A) (hr : 0 < r)

/-- The calibrated chart must read the literal H4 marking at every point of
the seam fiber. Normalized phase measurements enforce only a direction. -/
theorem calibrated_seam_product_exact
    (E : AnnularCalibration hr K.seamGauge K.outerGauge)
    (T : RelativeProductAtlas r n ret g D A p q) (h : ChartReadsCalibration K hr E T)
    (z : GaugeCircle r) (w : disk n) :
    ret (innerPoint z,w) ∈ K.tube.target ∧
      K.tube.symm (ret (innerPoint z,w)) = (z.val,(K.seamGauge z : ℂ)*w.val) := by
  have h' := h (seamOnAnnulus hr z) w
  change T.adapted.chart (T.param ((innerPoint z).val,w.val)) ∈ K.tube.target ∧
    K.tube.symm (T.adapted.chart (T.param ((innerPoint z).val,w.val))) =
      (z.val,(E.angle (seamOnAnnulus hr z) : ℂ)*w.val) at h'
  rw [T.handle_eq hr.le (innerPoint z,w),E.seam] at h'
  exact h'

theorem calibrated_seam_probe_radius
    (E : AnnularCalibration hr K.seamGauge K.outerGauge)
    (T : RelativeProductAtlas r n ret g D A p q) (h : ChartReadsCalibration K hr E T)
    (z : GaugeCircle r) :
    ‖(K.tube.symm (seamProbe ret K.radius_pos z)).2‖ = n/2 := by
  have he := (calibrated_seam_product_exact K hr E T h z
    (seamProbeParam K.radius_pos z).2).2
  change K.tube.symm (seamProbe ret K.radius_pos z) =
    (z.val,(K.seamGauge z : ℂ)*normalProbe n) at he
  rw [he,norm_mul,Circle.norm_coe,one_mul,normalProbe,Complex.norm_real,
    Real.norm_of_nonneg (by linarith [K.radius_pos])]

private def halfNormal : (ℂ × ℂ) ≃ₜ (ℂ × ℂ) where
  toFun p := (p.1,p.2/2)
  invFun p := (p.1,2*p.2)
  left_inv := by intro p; exact Prod.ext rfl (by ring)
  right_inv := by intro p; exact Prod.ext rfl (by ring)
  continuous_toFun := continuous_fst.prodMk (continuous_snd.div_const _)
  continuous_invFun := continuous_fst.prodMk (continuous_const.mul continuous_snd)

private def halfTube : OpenPartialHomeomorph (ℂ × ℂ) S :=
  halfNormal.toOpenPartialHomeomorph.trans K.tube

private theorem halfTube_source (x : ℂ × ℂ) :
    x ∈ (halfTube K).source ↔ (x.1,x.2/2) ∈ K.tube.source := by
  rw [halfTube,OpenPartialHomeomorph.trans_source]
  exact ⟨fun h => h.2,fun h => ⟨mem_univ _,h⟩⟩

private theorem halfTube_target :
    (halfTube K).target = K.tube.target := by
  simp [halfTube]

private theorem halfTube_inverse (x : S) :
    (halfTube K).symm x = ((K.tube.symm x).1,2*(K.tube.symm x).2) := rfl

/-- A rescaling in the comparison tube changes the sample radius, while
keeping the same gluing, marked return and prescribed outer Whitney ray. -/
def halfNormalRead : RelativePhaseRead r n ret g D A where
  radius_pos := K.radius_pos
  outer := K.outer
  tube := halfTube K
  center_read z := by
    have h := K.center_read z
    refine ⟨(halfTube_source K _).mpr (by simpa using h.1),?_⟩
    change K.tube (z.val,(0 : ℂ)/2) = _
    simpa using h.2
  seam_in z := by rw [halfTube_target]; exact K.seam_in z
  outer_in z := by rw [halfTube_target]; exact K.outer_in z
  seam_base z := K.seam_base z
  outer_base z := K.outer_base z
  seam_nonzero z := mul_ne_zero (by norm_num) (K.seam_nonzero z)
  outer_nonzero z := mul_ne_zero (by norm_num) (K.outer_nonzero z)

theorem halfNormalRead_full (h : FullAnnularTube K) :
    FullAnnularTube (halfNormalRead K) := by
  intro z w
  change (z.val,w.val) ∈ (halfTube K).source
  apply (halfTube_source K _).mpr
  let v : disk n := ⟨w.val/2,mem_closedBall_zero_iff.mpr (by
    have hw := mem_closedBall_zero_iff.mp w.property
    rw [norm_div,Complex.norm_ofNat]
    linarith [K.radius_pos])⟩
  exact h z v

private theorem standard_tube_full (T : RelativeProductAtlas r n ret g D A p q) (hn : 0 < n) :
    FullAnnularTube (phaseReadOfAtlas T hr hn) := by
  intro z w
  change (z.val,w.val) ∈ (T.param.trans T.adapted.chart).source
  rw [OpenPartialHomeomorph.trans_source]
  have hin : (z.val,w.val) ∈ disk (2*r) ×ˢ disk n :=
    ⟨(annulusInDisk z).property,w.property⟩
  exact ⟨T.domain hin,T.adapted.room (T.in_room hin)⟩

private theorem normalize_double {a : ℂ} (ha : a ≠ 0) :
    (2*a) / ((‖2*a‖ : ℝ) : ℂ) = a / ((‖a‖ : ℝ) : ℂ) := by
  have hn : (↑‖a‖ : ℂ) ≠ 0 := by
    exact_mod_cast norm_ne_zero_iff.mpr ha
  rw [norm_mul,Complex.norm_ofNat,Complex.ofReal_mul,Complex.ofReal_ofNat]
  field_simp

theorem halfNormalRead_seamGauge :
    (halfNormalRead K).seamGauge = K.seamGauge := by
  apply ContinuousMap.ext
  intro z
  apply Subtype.ext
  let v := (K.tube.symm (seamProbe ret K.radius_pos z)).2
  change (2*v) / ((‖2*v‖ : ℝ) : ℂ) = v / ((‖v‖ : ℝ) : ℂ)
  exact normalize_double (K.seam_nonzero z)

theorem halfNormalRead_outerGauge :
    (halfNormalRead K).outerGauge = K.outerGauge := by
  apply ContinuousMap.ext
  intro z
  apply Subtype.ext
  let v := (K.tube.symm (K.outer.sample z)).2
  change (2*v) / ((‖2*v‖ : ℝ) : ℂ) = v / ((‖v‖ : ℝ) : ℂ)
  exact normalize_double (K.outer_nonzero z)

theorem halfNormalRead_defect :
    (halfNormalRead K).defect hr = K.defect hr := by
  unfold RelativePhaseRead.defect
  rw [halfNormalRead_outerGauge,halfNormalRead_seamGauge]

/-- The phase measurements alone cannot fix the scale of the exact
original product. Rescaling any working calibrated input preserves both
gauges and invalidates the calibrated atlas interface. -/
theorem halfNormalRead_blocks_atlas
    (E : AnnularCalibration hr K.seamGauge K.outerGauge)
    (old : CalibratedAtlasInput K hr p q) :
    ¬ CalibratedAtlasInput (halfNormalRead K) hr p q := by
  let E' : AnnularCalibration hr (halfNormalRead K).seamGauge (halfNormalRead K).outerGauge :=
    ⟨E.angle,fun z => by rw [halfNormalRead_seamGauge]; exact E.seam z,
      fun z => by rw [halfNormalRead_outerGauge]; exact E.rim z⟩
  obtain ⟨L,T,hT⟩ := old ⟨E⟩
  intro h
  obtain ⟨L',T',hT'⟩ := h ⟨E'⟩
  let z : GaugeCircle r := ⟨(r : ℂ),mem_sphere_zero_iff_norm.mpr
    (by rw [Complex.norm_real,Real.norm_of_nonneg hr.le])⟩
  have hOld := calibrated_seam_probe_radius K hr L T hT z
  have hNew := calibrated_seam_probe_radius (halfNormalRead K) hr L' T' hT' z
  change ‖2*(K.tube.symm (seamProbe ret K.radius_pos z)).2‖ = n/2 at hNew
  rw [norm_mul,Complex.norm_ofNat,hOld] at hNew
  linarith [K.radius_pos]

/-- An existing adapted atlas, a measured full annular tube and a winding
certificate can coexist with a failure of exact seam calibration. -/
theorem full_annular_tube_zero_winding_without_calibrated_atlas :
    ∃ M : FittedAmbientModel, ∃ K : RelativePhaseRead (1/2 : ℝ) (1/2 : ℝ)
      M.localModel.marked.returnedProduct M.localModel.marked.coreShadow.glue modelD modelA,
      FullAnnularTube K ∧ K.defect (by norm_num) = 0 ∧
      Nonempty (AnnularCalibration (by norm_num) K.seamGauge K.outerGauge) ∧
      ¬ CalibratedAtlasInput K (by norm_num) (whitneyPt 4 (-1)) (whitneyPt 4 1) := by
  obtain ⟨M,⟨T⟩⟩ := referenceRelativeAtlas_nonempty
  have hpos : (0 : ℝ) < 1/2 := by norm_num
  let K₀ := phaseReadOfAtlas T hpos hpos
  let K := halfNormalRead K₀
  have hs (z : GaugeCircle (1/2 : ℝ)) : K.seamGauge z = 1 := by
    rw [halfNormalRead_seamGauge]
    exact phaseReadOfAtlas_seam T hpos hpos z
  have ho (z : GaugeCircle (1/2 : ℝ)) : K.outerGauge z = 1 := by
    rw [halfNormalRead_outerGauge]
    exact phaseReadOfAtlas_outer T hpos hpos z
  let E : AnnularCalibration hpos K.seamGauge K.outerGauge :=
    ⟨ContinuousMap.const _ 1,fun z => (hs z).symm,fun z => (ho z).symm⟩
  have hz : K.defect hpos = 0 := by
    unfold RelativePhaseRead.defect
    rw [show K.outerGauge = K.seamGauge from ContinuousMap.ext (fun z => (ho z).trans (hs z).symm),
      sub_self]
  refine ⟨M,K,halfNormalRead_full K₀ (standard_tube_full hpos T hpos),hz,⟨E⟩,?_⟩
  let E₀ : AnnularCalibration hpos K₀.seamGauge K₀.outerGauge :=
    ⟨ContinuousMap.const _ 1,fun z => (phaseReadOfAtlas_seam T hpos hpos z).symm,
      fun z => (phaseReadOfAtlas_outer T hpos hpos z).symm⟩
  exact halfNormalRead_blocks_atlas K₀ hpos E₀ (phaseReadOfAtlas_geometric T hpos hpos)

end Poincare4D.R11F
