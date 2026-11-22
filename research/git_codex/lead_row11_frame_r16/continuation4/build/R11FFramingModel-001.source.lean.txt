import R11FCalibration

noncomputable section

namespace Poincare4D.R11F

open Set Metric Topology TopologicalSpace ReferenceWhitneyIsotopy
open scoped ContinuousMap

section Construct

variable {S : Type} [TopologicalSpace S] {r n : ℝ} {ret : C(disk r × disk n,S)}
    {g : C(disk (2*r),S)} {D A : Set S} {p q : S}
    (T : RelativeProductAtlas r n ret g D A p q) (hr : 0 < r) (hn : 0 < n)

include hn in
private theorem probe_mem : normalProbe n ∈ disk n := by
  apply mem_closedBall_zero_iff.mpr
  rw [normalProbe,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  linarith

private def atlasTube := T.param.trans T.adapted.chart

private theorem atlasTube_in {z w : ℂ} (hz : z ∈ disk (2*r)) (hw : w ∈ disk n) :
    (z,w) ∈ (atlasTube T).source := by
  rw [atlasTube,OpenPartialHomeomorph.trans_source]
  exact ⟨T.domain ⟨hz,hw⟩,T.adapted.room (T.in_room ⟨hz,hw⟩)⟩

include hr in
private theorem exact_seam_via_atlas (z : GaugeCircle r) :
    atlasTube T (z.val,normalProbe n) = seamProbe ret hn z := by
  exact T.handle_eq hr.le (seamProbeParam hn z)

include hr in
private theorem seam_index_outer_disk (z : GaugeCircle r) : z.val ∈ disk (2*r) := by
  apply mem_closedBall_zero_iff.mpr
  rw [mem_sphere_zero_iff_norm.mp z.property]
  linarith

private def outerOfAtlas : OuterWhitneyRay r n g D A where
  reference := T.param
  collar := T.adapted.chart
  center_domain z :=
    ⟨T.domain ⟨(outerPoint z).property,mem_closedBall_self hn.le⟩,
      T.adapted.room (T.in_room ⟨(outerPoint z).property,mem_closedBall_self hn.le⟩)⟩
  center_read z := T.center_eq hn.le (outerPoint z)
  sample_domain z :=
    ⟨T.domain ⟨(outerPoint z).property,probe_mem hn⟩,
      T.adapted.room (T.in_room ⟨(outerPoint z).property,probe_mem hn⟩)⟩
  sample_normal z := by
    simpa [normalProbe] using T.normal (2*z.val) (normalProbe n)
      ⟨(outerPoint z).property,probe_mem hn⟩
  d_read := T.adapted.d_read
  a_read := T.adapted.a_read

include hr in
private theorem seam_inverse (z : GaugeCircle r) :
    (atlasTube T).symm (seamProbe ret hn z) = (z.val,normalProbe n) := by
  rw [← exact_seam_via_atlas T hr hn z]
  exact (atlasTube T).left_inv (atlasTube_in T (seam_index_outer_disk hr z) (probe_mem hn))

private theorem outer_inverse (z : GaugeCircle r) :
    (atlasTube T).symm ((outerOfAtlas T hn).sample z) = (2*z.val,normalProbe n) :=
  (atlasTube T).left_inv (atlasTube_in T (outerPoint z).property (probe_mem hn))

include hn in
private theorem probe_nonzero : normalProbe n ≠ 0 := by
  change (((n/2 : ℝ) : ℂ)) ≠ 0
  exact_mod_cast (show n/2 ≠ 0 by positivity)

/-- A genuinely calibrated atlas yields a measured witness with zero defect
for its own prescribed rim. This supplies the reference non-vacuity test. -/
def phaseReadOfAtlas : RelativePhaseRead r n ret g D A where
  radius_pos := hn
  outer := outerOfAtlas T hn
  tube := atlasTube T
  center_read z := ⟨atlasTube_in T (annulusInDisk z).property (mem_closedBall_self hn.le),
    T.center_eq hn.le (annulusInDisk z)⟩
  seam_in := fun z => by
    rw [← exact_seam_via_atlas T hr hn z]
    exact (atlasTube T).map_source (atlasTube_in T (seam_index_outer_disk hr z) (probe_mem hn))
  outer_in := fun z => (atlasTube T).map_source
    (atlasTube_in T (outerPoint z).property (probe_mem hn))
  seam_base := fun z => congrArg Prod.fst (seam_inverse T hr hn z)
  outer_base := fun z => congrArg Prod.fst (outer_inverse T hn z)
  seam_nonzero := fun z => by rw [seam_inverse T hr hn z]; exact probe_nonzero hn
  outer_nonzero := fun z => by rw [outer_inverse T hn z]; exact probe_nonzero hn

include hn in
private theorem probe_unit :
    normalProbe n / ((‖normalProbe n‖ : ℝ) : ℂ) = 1 := by
  have he : ((‖normalProbe n‖ : ℝ) : ℂ) = normalProbe n := by
    rw [normalProbe,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  rw [he,div_self (probe_nonzero hn)]

theorem phaseReadOfAtlas_seam (z : GaugeCircle r) :
    (phaseReadOfAtlas T hr hn).seamGauge z = 1 := by
  apply Subtype.ext
  change ((atlasTube T).symm (seamProbe ret hn z)).2 /
    ((‖((atlasTube T).symm (seamProbe ret hn z)).2‖ : ℝ) : ℂ) = 1
  rw [seam_inverse T hr hn z]
  exact probe_unit hn

theorem phaseReadOfAtlas_outer (z : GaugeCircle r) :
    (phaseReadOfAtlas T hr hn).outerGauge z = 1 := by
  apply Subtype.ext
  change ((atlasTube T).symm ((outerOfAtlas T hn).sample z)).2 /
    ((‖((atlasTube T).symm ((outerOfAtlas T hn).sample z)).2‖ : ℝ) : ℂ) = 1
  rw [outer_inverse T hn z]
  exact probe_unit hn

theorem phaseReadOfAtlas_zero : (phaseReadOfAtlas T hr hn).defect hr = 0 := by
  have he : (phaseReadOfAtlas T hr hn).outerGauge = (phaseReadOfAtlas T hr hn).seamGauge :=
    ContinuousMap.ext (fun z => (phaseReadOfAtlas_outer T hr hn z).trans
      (phaseReadOfAtlas_seam T hr hn z).symm)
  unfold RelativePhaseRead.defect
  rw [he,sub_self]

theorem phaseReadOfAtlas_geometric : CalibratedAtlasInput (phaseReadOfAtlas T hr hn) hr p q := by
  intro _
  let E : AnnularCalibration hr (phaseReadOfAtlas T hr hn).seamGauge (phaseReadOfAtlas T hr hn).outerGauge :=
    ⟨ContinuousMap.const _ 1,fun z => (phaseReadOfAtlas_seam T hr hn z).symm,
      fun z => (phaseReadOfAtlas_outer T hr hn z).symm⟩
  refine ⟨E,T,?_⟩
  intro z w
  have hd := atlasTube_in T (annulusInDisk z).property w.property
  change (atlasTube T) (z.val,w.val) ∈ (atlasTube T).target ∧
    (atlasTube T).symm ((atlasTube T) (z.val,w.val)) = (z.val,(1:ℂ)*w.val)
  rw [one_mul]
  exact ⟨(atlasTube T).map_source hd,(atlasTube T).left_inv hd⟩

end Construct

theorem reference_calibrated_framing_nonempty :
    ∃ M : FittedAmbientModel, ∃ K : RelativePhaseRead (1/2 : ℝ) (1/2 : ℝ)
      M.localModel.marked.returnedProduct M.localModel.marked.coreShadow.glue modelD modelA,
      K.defect (by norm_num) = 0 ∧
      CalibratedAtlasInput K (by norm_num) (whitneyPt 4 (-1)) (whitneyPt 4 1) := by
  obtain ⟨M,⟨T⟩⟩ := referenceRelativeAtlas_nonempty
  exact ⟨M,phaseReadOfAtlas T (by norm_num) (by norm_num),phaseReadOfAtlas_zero T _ _,
    phaseReadOfAtlas_geometric T _ _⟩

end Poincare4D.R11F
