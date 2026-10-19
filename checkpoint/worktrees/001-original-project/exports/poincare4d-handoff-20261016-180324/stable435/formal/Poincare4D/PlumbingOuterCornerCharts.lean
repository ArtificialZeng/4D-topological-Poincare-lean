import Poincare4D.PlumbingCornerModel
import Poincare4D.PlumbingRadialWindow
import Poincare4D.GlobalPlumbingInteriorCharts
import Mathlib.Topology.Homeomorph.Lemmas

/-! Explicit half-space coordinates on the retained outer corner of the actual
compact plumbing quotient. This is one family of charts, not a whole atlas. -/

noncomputable section

set_option autoImplicit false

open Set Metric Topology

namespace Poincare4D.PlumbingCorner

open GlobalSelfPlumbing BoundaryPhaseCoordinates

abbrev OuterCornerSource :=
  (Deficit 1 × AngleWindow) × (Deficit (normalRadius / 2) × AngleWindow)

def outerCornerOutside (c d : ℝ) : OuterCornerSource → Outside :=
  fun p =>
    (⟨(radialWindow 3 1 (by norm_num) c p.1 : ℂ), by
      refine ⟨(radialWindow 3 1 (by norm_num) c p.1).2, ?_⟩
      have hn : 2 < ‖(radialWindow 3 1 (by norm_num) c p.1 : ℂ)‖ := by
        rw [norm_radialWindow]
        linarith [p.1.1.2.2]
      have hd (b : Bool) : portRadius ≤
          dist (radialWindow 3 1 (by norm_num) c p.1 : ℂ) (center b) := by
        have ht := dist_triangle (radialWindow 3 1 (by norm_num) c p.1 : ℂ) (center b) 0
        rw [dist_zero_right, dist_zero_right, norm_center] at ht
        norm_num [portRadius] at *
        linarith
      rintro (h | h)
      · exact (not_lt_of_ge (hd false)) (by simpa [GlobalSelfPlumbing.center] using h)
      · exact (not_lt_of_ge (hd true)) (by simpa [GlobalSelfPlumbing.center] using h)⟩,
      radialWindow normalRadius (normalRadius / 2) (by norm_num) d p.2)

theorem outerCornerOutside_coordinates (c d : ℝ) (p : OuterCornerSource) :
    ((outerCornerOutside c d p).1.1, (outerCornerOutside c d p).2.1) =
      ((3 - (p.1.1 : ℝ)) • (phaseWindow c p.1.2 : ℂ),
        (normalRadius - (p.2.1 : ℝ)) • (phaseWindow d p.2.2 : ℂ)) := rfl

theorem outerCornerOutside_norm_base (c d : ℝ) (p : OuterCornerSource) :
    ‖((outerCornerOutside c d p).1 : ℂ)‖ = 3 - (p.1.1 : ℝ) :=
  norm_radialWindow 3 1 (by norm_num) c p.1

theorem outerCornerOutside_norm_normal (c d : ℝ) (p : OuterCornerSource) :
    ‖((outerCornerOutside c d p).2 : ℂ)‖ = normalRadius - (p.2.1 : ℝ) :=
  norm_radialWindow normalRadius (normalRadius / 2) (by norm_num) d p.2

theorem continuous_outerCornerOutside (c d : ℝ) : Continuous (outerCornerOutside c d) :=
  (((continuous_subtype_val.comp
    ((continuous_radialWindow 3 1 (by norm_num) c).comp continuous_fst)).subtype_mk _).prodMk
      ((continuous_radialWindow normalRadius (normalRadius / 2) (by norm_num) d).comp continuous_snd))

theorem isEmbedding_outerCornerOutside (c d : ℝ) : IsEmbedding (outerCornerOutside c d) := by
  have hraw := (IsEmbedding.subtypeVal.comp
    (isEmbedding_radialWindow 3 1 (by norm_num) c)).prodMap
    (IsEmbedding.subtypeVal.comp
      (isEmbedding_radialWindow normalRadius (normalRadius / 2) (by norm_num) d))
  exact IsEmbedding.of_comp (continuous_outerCornerOutside c d)
    GlobalPlumbingInteriorCharts.isEmbedding_outsideCoordinates.continuous hraw

theorem range_outerCornerOutside (c d : ℝ) :
    range (outerCornerOutside c d) =
      {p : Outside | (p.1 : ℂ) ∈ ambientSector 3 1 c ∧
        (p.2 : ℂ) ∈ ambientSector normalRadius (normalRadius / 2) d} := by
  ext p
  constructor
  · rintro ⟨⟨a, b⟩, rfl⟩
    constructor
    · have h : radialWindow 3 1 (by norm_num) c a ∈
          {z : closedBall (0 : ℂ) 3 | (z : ℂ) ∈ ambientSector 3 1 c} := by
        rw [← range_radialWindow 3 1 (by norm_num) c]
        exact ⟨a, rfl⟩
      exact h
    · have h : radialWindow normalRadius (normalRadius / 2) (by norm_num) d b ∈
          {z : closedBall (0 : ℂ) normalRadius |
            (z : ℂ) ∈ ambientSector normalRadius (normalRadius / 2) d} := by
        rw [← range_radialWindow normalRadius (normalRadius / 2) (by norm_num) d]
        exact ⟨b, rfl⟩
      exact h
  · rintro ⟨ha, hb⟩
    have hbase : (⟨p.1.1, p.1.2.1⟩ : closedBall (0 : ℂ) 3) ∈
        range (radialWindow 3 1 (by norm_num) c) := by
      rw [range_radialWindow]
      exact ha
    have hnormal : p.2 ∈
        range (radialWindow normalRadius (normalRadius / 2) (by norm_num) d) := by
      rw [range_radialWindow]
      exact hb
    obtain ⟨a, ha⟩ := hbase
    obtain ⟨b, hb⟩ := hnormal
    refine ⟨(a, b), ?_⟩
    refine Prod.ext ?_ hb
    apply Subtype.ext
    exact congrArg (fun z : closedBall (0 : ℂ) 3 => (z : ℂ)) ha

theorem isOpen_range_outerCornerOutside (c d : ℝ) : IsOpen (range (outerCornerOutside c d)) := by
  rw [range_outerCornerOutside]
  exact ((isOpen_ambientSector 3 1 (by norm_num) c).preimage
    (continuous_subtype_val.comp continuous_fst)).inter
    ((isOpen_ambientSector normalRadius (normalRadius / 2) (by norm_num) d).preimage
      (continuous_subtype_val.comp continuous_snd))

theorem outsidePorts_not_mem_range_outerCornerOutside (c d : ℝ) (a : Ports) :
    outsidePorts a ∉ range (outerCornerOutside c d) := by
  rintro ⟨p, hp⟩
  have hn := congrArg (fun q : Outside => ‖(q.1 : ℂ)‖) hp
  change ‖(radialWindow 3 1 (by norm_num) c p.1 : ℂ)‖ =
    ‖center a.1 + (a.2.1 : ℂ)‖ at hn
  rw [norm_radialWindow] at hn
  have hs := norm_add_le (center a.1) (a.2.1 : ℂ)
  rw [norm_center, mem_sphere_zero_iff_norm.mp a.2.1.2] at hs
  norm_num [portRadius] at hs
  linarith [p.1.1.2.2]

def outerCornerMap (negative : Bool) (c d : ℝ) : OuterCornerSource → Space negative :=
  outsideInclusion negative ∘ outerCornerOutside c d

theorem isOpenEmbedding_outerCornerMap (negative : Bool) (c d : ℝ) :
    IsOpenEmbedding (outerCornerMap negative c d) := by
  refine ⟨(isClosedEmbedding_outsideInclusion negative).isEmbedding.comp
    (isEmbedding_outerCornerOutside c d), ?_⟩
  rw [outerCornerMap, range_comp]
  exact GlobalPlumbingInteriorCharts.isOpen_outsideInclusion_image negative
    (isOpen_range_outerCornerOutside c d) (outsidePorts_not_mem_range_outerCornerOutside c d)

def quadrantCornerDomain : Set (Quadrant × (ℝ × ℝ)) :=
  {p | (p.1.1.1 < 1 ∧ p.1.1.2 < normalRadius / 2) ∧
    (p.2.1 ∈ Ioo (-Real.pi) Real.pi ∧ p.2.2 ∈ Ioo (-Real.pi) Real.pi)}

theorem isOpen_quadrantCornerDomain : IsOpen quadrantCornerDomain := by
  change IsOpen (({p : Quadrant × (ℝ × ℝ) | p.1.1.1 < 1} ∩
      {p : Quadrant × (ℝ × ℝ) | p.1.1.2 < normalRadius / 2}) ∩
    ({p : Quadrant × (ℝ × ℝ) | p.2.1 ∈ Ioo (-Real.pi) Real.pi} ∩
      {p : Quadrant × (ℝ × ℝ) | p.2.2 ∈ Ioo (-Real.pi) Real.pi}))
  exact ((isOpen_lt (by fun_prop) continuous_const).inter
    (isOpen_lt (by fun_prop) continuous_const)).inter
    ((isOpen_Ioo.preimage (by fun_prop)).inter (isOpen_Ioo.preimage (by fun_prop)))

def sourceQuadrantHomeomorph : OuterCornerSource ≃ₜ quadrantCornerDomain where
  toFun p := ⟨(⟨((p.1.1 : ℝ), (p.2.1 : ℝ)), p.1.1.2.1, p.2.1.2.1⟩,
      ((p.1.2 : ℝ), (p.2.2 : ℝ))),
    ⟨p.1.1.2.2, p.2.1.2.2⟩, p.1.2.2, p.2.2.2⟩
  invFun p := ((⟨p.1.1.1.1, p.1.1.2.1, p.2.1.1⟩, ⟨p.1.2.1, p.2.2.1⟩),
    (⟨p.1.1.1.2, p.1.1.2.2, p.2.1.2⟩, ⟨p.1.2.2, p.2.2.2⟩))
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- A closed four-dimensional half-space written as an upper half-plane times
the two real local phase coordinates. -/
abbrev HalfSpace4 := HalfPlane × (ℝ × ℝ)

def flattenCoordinates : (Quadrant × (ℝ × ℝ)) ≃ₜ HalfSpace4 :=
  quadrantHalfPlaneHomeomorph.prodCongr (Homeomorph.refl _)

def halfCornerDomain : Set HalfSpace4 := flattenCoordinates '' quadrantCornerDomain

theorem isOpen_halfCornerDomain : IsOpen halfCornerDomain :=
  flattenCoordinates.isOpenMap _ isOpen_quadrantCornerDomain

def halfSpaceToCorner : halfCornerDomain ≃ₜ OuterCornerSource :=
  (flattenCoordinates.image quadrantCornerDomain).symm.trans sourceQuadrantHomeomorph.symm

theorem halfSpaceToCorner_deficits (p : halfCornerDomain) :
    (((halfSpaceToCorner p).1.1 : ℝ), ((halfSpaceToCorner p).2.1 : ℝ)) =
      (squareRoot p.1.1).1 := rfl

theorem halfSpaceToCorner_angles (p : halfCornerDomain) :
    (((halfSpaceToCorner p).1.2 : ℝ), ((halfSpaceToCorner p).2.2 : ℝ)) = p.1.2 := rfl

/-- Actual open coordinates into the entire plumbing quotient, including both
outer faces and their corner. Both the parameter domain and range are open. -/
def halfSpaceOuterChart (negative : Bool) (c d : ℝ) : halfCornerDomain → Space negative :=
  outerCornerMap negative c d ∘ halfSpaceToCorner

theorem isOpenEmbedding_halfSpaceOuterChart (negative : Bool) (c d : ℝ) :
    IsOpenEmbedding (halfSpaceOuterChart negative c d) :=
  (isOpenEmbedding_outerCornerMap negative c d).comp halfSpaceToCorner.isOpenEmbedding

def outerCornerHomeomorph (negative : Bool) (c d : ℝ) :
    halfCornerDomain ≃ₜ range (halfSpaceOuterChart negative c d) :=
  (isOpenEmbedding_halfSpaceOuterChart negative c d).isEmbedding.toHomeomorph

theorem isOpen_range_halfSpaceOuterChart (negative : Bool) (c d : ℝ) :
    IsOpen (range (halfSpaceOuterChart negative c d)) :=
  (isOpenEmbedding_halfSpaceOuterChart negative c d).isOpen_range

def outerCornerSourceCenter : OuterCornerSource :=
  ((⟨0, le_rfl, by norm_num⟩, zeroAngle),
    (⟨0, le_rfl, by norm_num [normalRadius]⟩, zeroAngle))

def halfCornerCenter : halfCornerDomain := halfSpaceToCorner.symm outerCornerSourceCenter

theorem halfCornerCenter_coordinates : (halfCornerCenter : HalfSpace4) =
    (originHalfPlane, (0, 0)) := by
  change (squareMap originQuadrant, ((0 : ℝ), (0 : ℝ))) = _
  rw [squareMap_origin]

theorem halfSpaceOuterChart_center (negative : Bool) (c d : ℝ) :
    halfSpaceOuterChart negative c d halfCornerCenter =
      outerMark negative
        (radiusWindow 3 (by norm_num) c zeroAngle,
          ⟨normalRadius • (phaseWindow d zeroAngle : ℂ),
            mem_closedBall_zero_iff.mpr (by
              rw [norm_smul, Real.norm_eq_abs,
                abs_of_pos (by norm_num [normalRadius]),
                mem_sphere_zero_iff_norm.mp (phaseWindow d zeroAngle).2, mul_one])⟩) := by
  change outerCornerMap negative c d (halfSpaceToCorner
    (halfSpaceToCorner.symm outerCornerSourceCenter)) = _
  rw [Homeomorph.apply_symm_apply]
  apply congrArg (outsideInclusion negative)
  apply Prod.ext <;> apply Subtype.ext
  · change (3 - 0) • (phaseWindow c zeroAngle : ℂ) =
      3 • (phaseWindow c zeroAngle : ℂ)
    rw [sub_zero]
  · change (normalRadius - 0) • (phaseWindow d zeroAngle : ℂ) =
      normalRadius • (phaseWindow d zeroAngle : ℂ)
    rw [sub_zero]

/-- Every actual point where the retained outer base face meets the normal
disk boundary is the image of the origin of one of these actual charts. -/
theorem exists_halfSpaceOuterChart_at_corner (negative : Bool)
    (z : sphere (0 : ℂ) 3) (w : sphere (0 : ℂ) normalRadius) :
    ∃ c d : ℝ, halfSpaceOuterChart negative c d halfCornerCenter =
      outerMark negative
        (z, ⟨w.1, mem_closedBall_zero_iff.mpr (mem_sphere_zero_iff_norm.mp w.2).le⟩) := by
  obtain ⟨c, hc⟩ := exists_radiusWindow_center 3 (by norm_num) z
  obtain ⟨d, hd⟩ := exists_radiusWindow_center normalRadius (by norm_num) w
  refine ⟨c, d, ?_⟩
  rw [halfSpaceOuterChart_center, hc]
  apply congrArg (fun v : closedBall (0 : ℂ) normalRadius => outerMark negative (z, v))
  apply Subtype.ext
  exact congrArg (fun x : sphere (0 : ℂ) normalRadius => (x : ℂ)) hd

end Poincare4D.PlumbingCorner
