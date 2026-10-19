import RadialDeficitWindow
import Poincare4D.GlobalPlumbingInteriorCharts
import Mathlib.Topology.Homeomorph.Lemmas

/-! Two actual single-face chart families for the retained outside region.
The normal Cartesian disk includes zero, and the base Cartesian annulus
contains the radius-two line. No whole-space atlas is assumed or registered. -/

noncomputable section

set_option autoImplicit false

open Set Metric Topology

namespace Poincare4D.PlumbingOuterFaces

open GlobalSelfPlumbing BoundaryPhaseCoordinates PlumbingCorner

theorem mem_outsideBase_of_norm_bounds {z : ℂ} (hz : ‖z‖ ≤ 3)
    (hlo : (3 : ℝ) / 2 < ‖z‖) : z ∈ outsideBase := by
  refine ⟨mem_closedBall_zero_iff.mpr hz, ?_⟩
  have hd (b : Bool) : portRadius ≤ dist z (center b) := by
    have ht := dist_triangle z (center b) 0
    rw [dist_zero_right, dist_zero_right, norm_center] at ht
    norm_num [portRadius] at *
    linarith
  rintro (h | h)
  · exact (not_lt_of_ge (hd false)) (by simpa [GlobalSelfPlumbing.center] using h)
  · exact (not_lt_of_ge (hd true)) (by simpa [GlobalSelfPlumbing.center] using h)

theorem outsidePorts_base_norm_le (a : Ports) :
    ‖((outsidePorts a).1 : ℂ)‖ ≤ (5 : ℝ) / 4 := by
  have h := norm_add_le (center a.1) (a.2.1 : ℂ)
  rw [norm_center, mem_sphere_zero_iff_norm.mp a.2.1.2] at h
  change ‖center a.1 + (a.2.1 : ℂ)‖ ≤ 5 / 4
  norm_num [portRadius] at h ⊢
  exact h

abbrev HalfLine := Ici (0 : ℝ)

/-- A concrete four-real-coordinate closed half-space. -/
abbrev FaceHalfSpace4 := HalfLine × (ℝ × (ℝ × ℝ))

abbrev BaseFaceSource := (Deficit 1 × AngleWindow) × ball (0 : ℂ) normalRadius

def baseFaceOutside (c : ℝ) : BaseFaceSource → Outside :=
  fun p =>
    (⟨(radialWindow 3 1 (by norm_num) c p.1 : ℂ),
      mem_outsideBase_of_norm_bounds
        (mem_closedBall_zero_iff.mp (radialWindow 3 1 (by norm_num) c p.1).2) (by
          rw [norm_radialWindow]
          linarith [p.1.1.2.2])⟩,
      ⟨p.2.1, mem_closedBall_zero_iff.mpr (mem_ball_zero_iff.mp p.2.2).le⟩)

theorem baseFaceOutside_coordinates (c : ℝ) (p : BaseFaceSource) :
    ((baseFaceOutside c p).1.1, (baseFaceOutside c p).2.1) =
      ((3 - (p.1.1 : ℝ)) • (phaseWindow c p.1.2 : ℂ), (p.2 : ℂ)) := rfl

theorem continuous_baseFaceOutside (c : ℝ) : Continuous (baseFaceOutside c) :=
  (((continuous_subtype_val.comp
    ((continuous_radialWindow 3 1 (by norm_num) c).comp continuous_fst)).subtype_mk _).prodMk
      ((continuous_subtype_val.comp continuous_snd).subtype_mk _))

theorem isEmbedding_baseFaceOutside (c : ℝ) : IsEmbedding (baseFaceOutside c) := by
  have hw : IsEmbedding (fun w : ball (0 : ℂ) normalRadius => (w : ℂ)) :=
    IsEmbedding.subtypeVal
  have hraw := (IsEmbedding.subtypeVal.comp
    (isEmbedding_radialWindow 3 1 (by norm_num) c)).prodMap hw
  exact IsEmbedding.of_comp (continuous_baseFaceOutside c)
    GlobalPlumbingInteriorCharts.isEmbedding_outsideCoordinates.continuous hraw

theorem range_baseFaceOutside (c : ℝ) :
    range (baseFaceOutside c) =
      {p : Outside | (p.1 : ℂ) ∈ ambientSector 3 1 c ∧ ‖(p.2 : ℂ)‖ < normalRadius} := by
  ext p
  constructor
  · rintro ⟨⟨a, w⟩, rfl⟩
    constructor
    · have h : radialWindow 3 1 (by norm_num) c a ∈
          {z : closedBall (0 : ℂ) 3 | (z : ℂ) ∈ ambientSector 3 1 c} := by
        rw [← range_radialWindow 3 1 (by norm_num) c]
        exact ⟨a, rfl⟩
      exact h
    · exact mem_ball_zero_iff.mp w.2
  · rintro ⟨ha, hw⟩
    have hbase : (⟨p.1.1, p.1.2.1⟩ : closedBall (0 : ℂ) 3) ∈
        range (radialWindow 3 1 (by norm_num) c) := by
      rw [range_radialWindow]
      exact ha
    obtain ⟨a, ha⟩ := hbase
    refine ⟨(a, ⟨p.2.1, mem_ball_zero_iff.mpr hw⟩), ?_⟩
    refine Prod.ext ?_ rfl
    apply Subtype.ext
    exact congrArg (fun z : closedBall (0 : ℂ) 3 => (z : ℂ)) ha

theorem isOpen_range_baseFaceOutside (c : ℝ) : IsOpen (range (baseFaceOutside c)) := by
  rw [range_baseFaceOutside]
  exact ((isOpen_ambientSector 3 1 (by norm_num) c).preimage
    (continuous_subtype_val.comp continuous_fst)).inter
    (isOpen_lt ((continuous_subtype_val.comp continuous_snd).norm) continuous_const)

theorem outsidePorts_not_mem_range_baseFaceOutside (c : ℝ) (a : Ports) :
    outsidePorts a ∉ range (baseFaceOutside c) := by
  rintro ⟨p, hp⟩
  have hn := congrArg (fun q : Outside => ‖(q.1 : ℂ)‖) hp
  change ‖(radialWindow 3 1 (by norm_num) c p.1 : ℂ)‖ = _ at hn
  rw [norm_radialWindow] at hn
  have hs := outsidePorts_base_norm_le a
  linarith [p.1.1.2.2]

def baseFaceMap (negative : Bool) (c : ℝ) : BaseFaceSource → Space negative :=
  outsideInclusion negative ∘ baseFaceOutside c

theorem isOpenEmbedding_baseFaceMap (negative : Bool) (c : ℝ) :
    IsOpenEmbedding (baseFaceMap negative c) := by
  refine ⟨(isClosedEmbedding_outsideInclusion negative).isEmbedding.comp
    (isEmbedding_baseFaceOutside c), ?_⟩
  rw [baseFaceMap, range_comp]
  exact GlobalPlumbingInteriorCharts.isOpen_outsideInclusion_image negative
    (isOpen_range_baseFaceOutside c) (outsidePorts_not_mem_range_baseFaceOutside c)

def baseFaceDomain : Set FaceHalfSpace4 :=
  {p | (p.1 : ℝ) < 1 ∧ p.2.1 ∈ Ioo (-Real.pi) Real.pi ∧
    Complex.equivRealProdCLM.symm p.2.2 ∈ ball (0 : ℂ) normalRadius}

theorem isOpen_baseFaceDomain : IsOpen baseFaceDomain := by
  change IsOpen ({p : FaceHalfSpace4 | (p.1 : ℝ) < 1} ∩
    ({p : FaceHalfSpace4 | p.2.1 ∈ Ioo (-Real.pi) Real.pi} ∩
      {p : FaceHalfSpace4 | Complex.equivRealProdCLM.symm p.2.2 ∈ ball (0 : ℂ) normalRadius}))
  exact (isOpen_lt (by fun_prop) continuous_const).inter
    ((isOpen_Ioo.preimage (by fun_prop)).inter (isOpen_ball.preimage (by fun_prop)))

def baseFaceCoordinates : BaseFaceSource ≃ₜ baseFaceDomain where
  toFun p := ⟨(⟨(p.1.1 : ℝ), p.1.1.2.1⟩,
      ((p.1.2 : ℝ), Complex.equivRealProdCLM (p.2 : ℂ))),
    p.1.1.2.2, p.1.2.2, by
      change Complex.equivRealProdCLM.symm (Complex.equivRealProdCLM (p.2 : ℂ)) ∈ _
      rw [Complex.equivRealProdCLM.symm_apply_apply]
      exact p.2.2⟩
  invFun p := ((⟨(p.1.1 : ℝ), p.1.1.2, p.2.1⟩, ⟨p.1.2.1, p.2.2.1⟩),
    ⟨Complex.equivRealProdCLM.symm p.1.2.2, p.2.2.2⟩)
  left_inv p := by
    apply Prod.ext rfl
    apply Subtype.ext
    exact Complex.equivRealProdCLM.symm_apply_apply p.2.1
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext rfl
    exact Prod.ext rfl (Complex.equivRealProdCLM.apply_symm_apply p.1.2.2)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def baseFaceChart (negative : Bool) (c : ℝ) : baseFaceDomain → Space negative :=
  baseFaceMap negative c ∘ baseFaceCoordinates.symm

theorem isOpenEmbedding_baseFaceChart (negative : Bool) (c : ℝ) :
    IsOpenEmbedding (baseFaceChart negative c) :=
  (isOpenEmbedding_baseFaceMap negative c).comp baseFaceCoordinates.symm.isOpenEmbedding

def baseFaceHomeomorph (negative : Bool) (c : ℝ) :
    baseFaceDomain ≃ₜ range (baseFaceChart negative c) :=
  (isOpenEmbedding_baseFaceChart negative c).isEmbedding.toHomeomorph

theorem isOpen_range_baseFaceChart (negative : Bool) (c : ℝ) :
    IsOpen (range (baseFaceChart negative c)) :=
  (isOpenEmbedding_baseFaceChart negative c).isOpen_range

theorem exists_baseFaceChart_at (negative : Bool) (z : sphere (0 : ℂ) 3)
    (w : ball (0 : ℂ) normalRadius) :
    ∃ (c : ℝ) (p : baseFaceDomain),
      baseFaceChart negative c p = outerMark negative
        (z, ⟨w.1, mem_closedBall_zero_iff.mpr (mem_ball_zero_iff.mp w.2).le⟩) ∧
      (p.1.1 : ℝ) = 0 := by
  obtain ⟨c, hc⟩ := exists_radiusWindow_center 3 (by norm_num) z
  let q : BaseFaceSource := ((⟨0, le_rfl, by norm_num⟩, zeroAngle), w)
  refine ⟨c, baseFaceCoordinates q, ?_, rfl⟩
  change baseFaceMap negative c (baseFaceCoordinates.symm (baseFaceCoordinates q)) = _
  rw [Homeomorph.symm_apply_apply]
  apply congrArg (outsideInclusion negative)
  refine Prod.ext ?_ rfl
  apply Subtype.ext
  have h := congrArg (fun x : sphere (0 : ℂ) 3 => (x : ℂ)) hc
  change (3 - 0) • (phaseWindow c zeroAngle : ℂ) = (z : ℂ)
  simpa using h

theorem covers_outer_base_face (negative : Bool) (p : Outside)
    (hbase : ‖(p.1 : ℂ)‖ = 3) (hnormal : ‖(p.2 : ℂ)‖ < normalRadius) :
    ∃ (c : ℝ) (q : baseFaceDomain),
      baseFaceChart negative c q = outsideInclusion negative p ∧ (q.1.1 : ℝ) = 0 := by
  exact exists_baseFaceChart_at negative ⟨p.1.1, mem_sphere_zero_iff_norm.mpr hbase⟩
    ⟨p.2.1, mem_ball_zero_iff.mpr hnormal⟩

def baseAnnulus : Set ℂ := {z | (3 : ℝ) / 2 < ‖z‖ ∧ ‖z‖ < 3}

theorem isOpen_baseAnnulus : IsOpen baseAnnulus :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

abbrev NormalFaceSource := baseAnnulus × (Deficit (normalRadius / 2) × AngleWindow)

def normalFaceOutside (c : ℝ) : NormalFaceSource → Outside :=
  fun p => (⟨p.1.1, mem_outsideBase_of_norm_bounds p.1.2.2.le p.1.2.1⟩,
    radialWindow normalRadius (normalRadius / 2) (by norm_num) c p.2)

theorem normalFaceOutside_coordinates (c : ℝ) (p : NormalFaceSource) :
    ((normalFaceOutside c p).1.1, (normalFaceOutside c p).2.1) =
      ((p.1 : ℂ), (normalRadius - (p.2.1 : ℝ)) • (phaseWindow c p.2.2 : ℂ)) := rfl

theorem continuous_normalFaceOutside (c : ℝ) : Continuous (normalFaceOutside c) :=
  ((continuous_subtype_val.comp continuous_fst).subtype_mk _).prodMk
    ((continuous_radialWindow normalRadius (normalRadius / 2) (by norm_num) c).comp continuous_snd)

theorem isEmbedding_normalFaceOutside (c : ℝ) : IsEmbedding (normalFaceOutside c) := by
  have hb : IsEmbedding (fun z : baseAnnulus => (z : ℂ)) := IsEmbedding.subtypeVal
  have hraw := hb.prodMap (IsEmbedding.subtypeVal.comp
    (isEmbedding_radialWindow normalRadius (normalRadius / 2) (by norm_num) c))
  exact IsEmbedding.of_comp (continuous_normalFaceOutside c)
    GlobalPlumbingInteriorCharts.isEmbedding_outsideCoordinates.continuous hraw

theorem range_normalFaceOutside (c : ℝ) :
    range (normalFaceOutside c) =
      {p : Outside | (p.1 : ℂ) ∈ baseAnnulus ∧
        (p.2 : ℂ) ∈ ambientSector normalRadius (normalRadius / 2) c} := by
  ext p
  constructor
  · rintro ⟨⟨z, b⟩, rfl⟩
    refine ⟨z.2, ?_⟩
    have h : radialWindow normalRadius (normalRadius / 2) (by norm_num) c b ∈
        {w : closedBall (0 : ℂ) normalRadius |
          (w : ℂ) ∈ ambientSector normalRadius (normalRadius / 2) c} := by
      rw [← range_radialWindow normalRadius (normalRadius / 2) (by norm_num) c]
      exact ⟨b, rfl⟩
    exact h
  · rintro ⟨hz, hb⟩
    have hnormal : p.2 ∈
        range (radialWindow normalRadius (normalRadius / 2) (by norm_num) c) := by
      rw [range_radialWindow]
      exact hb
    obtain ⟨b, hb⟩ := hnormal
    exact ⟨(⟨p.1.1, hz⟩, b), Prod.ext rfl hb⟩

theorem isOpen_range_normalFaceOutside (c : ℝ) : IsOpen (range (normalFaceOutside c)) := by
  rw [range_normalFaceOutside]
  exact (isOpen_baseAnnulus.preimage (continuous_subtype_val.comp continuous_fst)).inter
    ((isOpen_ambientSector normalRadius (normalRadius / 2) (by norm_num) c).preimage
      (continuous_subtype_val.comp continuous_snd))

theorem outsidePorts_not_mem_range_normalFaceOutside (c : ℝ) (a : Ports) :
    outsidePorts a ∉ range (normalFaceOutside c) := by
  rintro ⟨p, hp⟩
  have hn := congrArg (fun q : Outside => ‖(q.1 : ℂ)‖) hp
  have hs := outsidePorts_base_norm_le a
  change ‖(p.1 : ℂ)‖ = _ at hn
  linarith [p.1.2.1]

def normalFaceMap (negative : Bool) (c : ℝ) : NormalFaceSource → Space negative :=
  outsideInclusion negative ∘ normalFaceOutside c

theorem isOpenEmbedding_normalFaceMap (negative : Bool) (c : ℝ) :
    IsOpenEmbedding (normalFaceMap negative c) := by
  refine ⟨(isClosedEmbedding_outsideInclusion negative).isEmbedding.comp
    (isEmbedding_normalFaceOutside c), ?_⟩
  rw [normalFaceMap, range_comp]
  exact GlobalPlumbingInteriorCharts.isOpen_outsideInclusion_image negative
    (isOpen_range_normalFaceOutside c) (outsidePorts_not_mem_range_normalFaceOutside c)

def normalFaceDomain : Set FaceHalfSpace4 :=
  {p | (p.1 : ℝ) < normalRadius / 2 ∧ p.2.1 ∈ Ioo (-Real.pi) Real.pi ∧
    Complex.equivRealProdCLM.symm p.2.2 ∈ baseAnnulus}

theorem isOpen_normalFaceDomain : IsOpen normalFaceDomain := by
  change IsOpen ({p : FaceHalfSpace4 | (p.1 : ℝ) < normalRadius / 2} ∩
    ({p : FaceHalfSpace4 | p.2.1 ∈ Ioo (-Real.pi) Real.pi} ∩
      {p : FaceHalfSpace4 | Complex.equivRealProdCLM.symm p.2.2 ∈ baseAnnulus}))
  exact (isOpen_lt (by fun_prop) continuous_const).inter
    ((isOpen_Ioo.preimage (by fun_prop)).inter (isOpen_baseAnnulus.preimage (by fun_prop)))

def normalFaceCoordinates : NormalFaceSource ≃ₜ normalFaceDomain where
  toFun p := ⟨(⟨(p.2.1 : ℝ), p.2.1.2.1⟩,
      ((p.2.2 : ℝ), Complex.equivRealProdCLM (p.1 : ℂ))),
    p.2.1.2.2, p.2.2.2, by
      change Complex.equivRealProdCLM.symm (Complex.equivRealProdCLM (p.1 : ℂ)) ∈ _
      rw [Complex.equivRealProdCLM.symm_apply_apply]
      exact p.1.2⟩
  invFun p := (⟨Complex.equivRealProdCLM.symm p.1.2.2, p.2.2.2⟩,
    (⟨(p.1.1 : ℝ), p.1.1.2, p.2.1⟩, ⟨p.1.2.1, p.2.2.1⟩))
  left_inv p := by
    apply Prod.ext ?_ rfl
    apply Subtype.ext
    exact Complex.equivRealProdCLM.symm_apply_apply p.1.1
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext rfl
    exact Prod.ext rfl (Complex.equivRealProdCLM.apply_symm_apply p.1.2.2)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def normalFaceChart (negative : Bool) (c : ℝ) : normalFaceDomain → Space negative :=
  normalFaceMap negative c ∘ normalFaceCoordinates.symm

theorem isOpenEmbedding_normalFaceChart (negative : Bool) (c : ℝ) :
    IsOpenEmbedding (normalFaceChart negative c) :=
  (isOpenEmbedding_normalFaceMap negative c).comp normalFaceCoordinates.symm.isOpenEmbedding

def normalFaceHomeomorph (negative : Bool) (c : ℝ) :
    normalFaceDomain ≃ₜ range (normalFaceChart negative c) :=
  (isOpenEmbedding_normalFaceChart negative c).isEmbedding.toHomeomorph

theorem isOpen_range_normalFaceChart (negative : Bool) (c : ℝ) :
    IsOpen (range (normalFaceChart negative c)) :=
  (isOpenEmbedding_normalFaceChart negative c).isOpen_range

theorem exists_normalFaceChart_at (negative : Bool) (z : outsideBase)
    (hz : ‖(z : ℂ)‖ < 3) (hz₂ : 2 ≤ ‖(z : ℂ)‖)
    (w : sphere (0 : ℂ) normalRadius) :
    ∃ (c : ℝ) (p : normalFaceDomain),
      normalFaceChart negative c p = outsideInclusion negative
        (z, ⟨w.1, mem_closedBall_zero_iff.mpr (mem_sphere_zero_iff_norm.mp w.2).le⟩) ∧
      (p.1.1 : ℝ) = 0 := by
  obtain ⟨c, hc⟩ := exists_radiusWindow_center normalRadius (by norm_num) w
  let b : baseAnnulus := ⟨z.1, by exact ⟨by linarith, hz⟩⟩
  let q : NormalFaceSource := (b, (⟨0, le_rfl, by norm_num [normalRadius]⟩, zeroAngle))
  refine ⟨c, normalFaceCoordinates q, ?_, rfl⟩
  change normalFaceMap negative c (normalFaceCoordinates.symm (normalFaceCoordinates q)) = _
  rw [Homeomorph.symm_apply_apply]
  apply congrArg (outsideInclusion negative)
  refine Prod.ext rfl ?_
  apply Subtype.ext
  have h := congrArg (fun x : sphere (0 : ℂ) normalRadius => (x : ℂ)) hc
  change (normalRadius - 0) • (phaseWindow c zeroAngle : ℂ) = (w : ℂ)
  simpa using h

theorem covers_outer_normal_face (negative : Bool) (p : Outside)
    (hbase : ‖(p.1 : ℂ)‖ < 3) (hbase₂ : 2 ≤ ‖(p.1 : ℂ)‖)
    (hnormal : ‖(p.2 : ℂ)‖ = normalRadius) :
    ∃ (c : ℝ) (q : normalFaceDomain),
      normalFaceChart negative c q = outsideInclusion negative p ∧ (q.1.1 : ℝ) = 0 := by
  exact exists_normalFaceChart_at negative p.1 hbase hbase₂
    ⟨p.2.1, mem_sphere_zero_iff_norm.mpr hnormal⟩

/-- The radius-two line is covered by a single-face chart; it is not an
excluded annulus endpoint or an assumed chart-overlap condition. -/
theorem covers_outer_normal_face_radius_two (negative : Bool) (p : Outside)
    (hbase : ‖(p.1 : ℂ)‖ = 2) (hnormal : ‖(p.2 : ℂ)‖ = normalRadius) :
    ∃ (c : ℝ) (q : normalFaceDomain),
      normalFaceChart negative c q = outsideInclusion negative p ∧ (q.1.1 : ℝ) = 0 := by
  apply covers_outer_normal_face negative p
  · rw [hbase]
    norm_num
  · exact hbase.ge
  · exact hnormal

end Poincare4D.PlumbingOuterFaces

#print axioms Poincare4D.PlumbingOuterFaces.mem_outsideBase_of_norm_bounds
#print axioms Poincare4D.PlumbingOuterFaces.outsidePorts_base_norm_le
#print axioms Poincare4D.PlumbingOuterFaces.HalfLine
#print axioms Poincare4D.PlumbingOuterFaces.FaceHalfSpace4
#print axioms Poincare4D.PlumbingOuterFaces.BaseFaceSource
#print axioms Poincare4D.PlumbingOuterFaces.baseFaceOutside
#print axioms Poincare4D.PlumbingOuterFaces.baseFaceOutside_coordinates
#print axioms Poincare4D.PlumbingOuterFaces.continuous_baseFaceOutside
#print axioms Poincare4D.PlumbingOuterFaces.isEmbedding_baseFaceOutside
#print axioms Poincare4D.PlumbingOuterFaces.range_baseFaceOutside
#print axioms Poincare4D.PlumbingOuterFaces.isOpen_range_baseFaceOutside
#print axioms Poincare4D.PlumbingOuterFaces.outsidePorts_not_mem_range_baseFaceOutside
#print axioms Poincare4D.PlumbingOuterFaces.baseFaceMap
#print axioms Poincare4D.PlumbingOuterFaces.isOpenEmbedding_baseFaceMap
#print axioms Poincare4D.PlumbingOuterFaces.baseFaceDomain
#print axioms Poincare4D.PlumbingOuterFaces.isOpen_baseFaceDomain
#print axioms Poincare4D.PlumbingOuterFaces.baseFaceCoordinates
#print axioms Poincare4D.PlumbingOuterFaces.baseFaceChart
#print axioms Poincare4D.PlumbingOuterFaces.isOpenEmbedding_baseFaceChart
#print axioms Poincare4D.PlumbingOuterFaces.baseFaceHomeomorph
#print axioms Poincare4D.PlumbingOuterFaces.isOpen_range_baseFaceChart
#print axioms Poincare4D.PlumbingOuterFaces.exists_baseFaceChart_at
#print axioms Poincare4D.PlumbingOuterFaces.covers_outer_base_face
#print axioms Poincare4D.PlumbingOuterFaces.baseAnnulus
#print axioms Poincare4D.PlumbingOuterFaces.isOpen_baseAnnulus
#print axioms Poincare4D.PlumbingOuterFaces.NormalFaceSource
#print axioms Poincare4D.PlumbingOuterFaces.normalFaceOutside
#print axioms Poincare4D.PlumbingOuterFaces.normalFaceOutside_coordinates
#print axioms Poincare4D.PlumbingOuterFaces.continuous_normalFaceOutside
#print axioms Poincare4D.PlumbingOuterFaces.isEmbedding_normalFaceOutside
#print axioms Poincare4D.PlumbingOuterFaces.range_normalFaceOutside
#print axioms Poincare4D.PlumbingOuterFaces.isOpen_range_normalFaceOutside
#print axioms Poincare4D.PlumbingOuterFaces.outsidePorts_not_mem_range_normalFaceOutside
#print axioms Poincare4D.PlumbingOuterFaces.normalFaceMap
#print axioms Poincare4D.PlumbingOuterFaces.isOpenEmbedding_normalFaceMap
#print axioms Poincare4D.PlumbingOuterFaces.normalFaceDomain
#print axioms Poincare4D.PlumbingOuterFaces.isOpen_normalFaceDomain
#print axioms Poincare4D.PlumbingOuterFaces.normalFaceCoordinates
#print axioms Poincare4D.PlumbingOuterFaces.normalFaceChart
#print axioms Poincare4D.PlumbingOuterFaces.isOpenEmbedding_normalFaceChart
#print axioms Poincare4D.PlumbingOuterFaces.normalFaceHomeomorph
#print axioms Poincare4D.PlumbingOuterFaces.isOpen_range_normalFaceChart
#print axioms Poincare4D.PlumbingOuterFaces.exists_normalFaceChart_at
#print axioms Poincare4D.PlumbingOuterFaces.covers_outer_normal_face
#print axioms Poincare4D.PlumbingOuterFaces.covers_outer_normal_face_radius_two
