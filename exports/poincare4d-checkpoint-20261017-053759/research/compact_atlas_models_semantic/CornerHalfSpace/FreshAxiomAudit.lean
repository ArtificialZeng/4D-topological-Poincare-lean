import OuterCornerChart
import Poincare4D.GlobalPlumbingBoundaryDefs
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.ChartedSpace

/-! Transfer the actual retained-corner charts to Mathlib's four-dimensional
closed half-space. This is a model change and an actual ambient chart family;
the full compact-space cover is established separately. -/

noncomputable section

open Set Topology Metric

namespace Poincare4D.CompactAtlasModels

open GlobalSelfPlumbing PlumbingCorner

abbrev H4 := EuclideanHalfSpace 4

/-- The half-plane height becomes coordinate zero; its horizontal coordinate
and the two phase coordinates become the three tangential coordinates. -/
def cornerModel : HalfSpace4 ≃ₜ H4 where
  toFun p := ⟨WithLp.toLp 2 ![p.1.val.2, p.1.val.1, p.2.1, p.2.2], p.1.property⟩
  invFun q := (⟨(q.val 1, q.val 0), q.property⟩, (q.val 2, q.val 3))
  left_inv p := by
    apply Prod.ext
    · apply Subtype.ext
      rfl
    · rfl
  right_inv q := by
    apply Subtype.ext
    ext j
    fin_cases j <;> rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp
    apply continuous_pi
    intro j
    fin_cases j <;> fun_prop
  continuous_invFun := by
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      exact ((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.comp continuous_subtype_val).prodMk
        ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp continuous_subtype_val)
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) 2).continuous.comp continuous_subtype_val).prodMk
        ((EuclideanSpace.proj (𝕜 := ℝ) 3).continuous.comp continuous_subtype_val)

@[simp] theorem cornerModel_normal (p : HalfSpace4) :
    (cornerModel p).val 0 = p.1.val.2 := rfl

@[simp] theorem cornerModel_horizontal (p : HalfSpace4) :
    (cornerModel p).val 1 = p.1.val.1 := rfl

@[simp] theorem cornerModel_firstAngle (p : HalfSpace4) :
    (cornerModel p).val 2 = p.2.1 := rfl

@[simp] theorem cornerModel_secondAngle (p : HalfSpace4) :
    (cornerModel p).val 3 = p.2.2 := rfl

def cornerCoordinates : halfCornerDomain → H4 := cornerModel ∘ Subtype.val

theorem isOpenEmbedding_cornerCoordinates : IsOpenEmbedding cornerCoordinates :=
  cornerModel.isOpenEmbedding.comp isOpen_halfCornerDomain.isOpenEmbedding_subtypeVal

private theorem cornerDomainNonempty : Nonempty halfCornerDomain := ⟨halfCornerCenter⟩

def cornerCoordinateChart : OpenPartialHomeomorph halfCornerDomain H4 := by
  let := cornerDomainNonempty
  exact isOpenEmbedding_cornerCoordinates.toOpenPartialHomeomorph cornerCoordinates

@[simp] theorem cornerCoordinateChart_source : cornerCoordinateChart.source = univ := by
  let := cornerDomainNonempty
  exact isOpenEmbedding_cornerCoordinates.toOpenPartialHomeomorph_source cornerCoordinates

/-- Actual charts in the complete global plumbing quotient, with the concrete
Mathlib half-space model and the actual inherited quotient topology. -/
def outerCornerChart (negative : Bool) (c d : ℝ) :
    OpenPartialHomeomorph (Space negative) H4 :=
  cornerCoordinateChart.lift_openEmbedding (isOpenEmbedding_halfSpaceOuterChart negative c d)

@[simp] theorem outerCornerChart_source (negative : Bool) (c d : ℝ) :
    (outerCornerChart negative c d).source = range (halfSpaceOuterChart negative c d) := by
  rw [outerCornerChart, OpenPartialHomeomorph.lift_openEmbedding_source,
    cornerCoordinateChart_source, image_univ]

theorem outerCornerChart_apply (negative : Bool) (c d : ℝ) (p : halfCornerDomain) :
    outerCornerChart negative c d (halfSpaceOuterChart negative c d p) =
      cornerCoordinates p := by
  exact OpenPartialHomeomorph.lift_openEmbedding_apply cornerCoordinateChart
    (isOpenEmbedding_halfSpaceOuterChart negative c d)

/-- The two actual faces of this chart are exactly the two zero-deficit faces. -/
theorem corner_boundary_iff (negative : Bool) (c d : ℝ) (p : halfCornerDomain) :
    halfSpaceOuterChart negative c d p ∈ GlobalPlumbingBoundaryDefs.boundarySet negative ↔
      ((halfSpaceToCorner p).1.1 : ℝ) = 0 ∨ ((halfSpaceToCorner p).2.1 : ℝ) = 0 := by
  change outsideInclusion negative (outerCornerOutside c d (halfSpaceToCorner p)) ∈ _ ↔ _
  rw [GlobalPlumbingBoundaryDefs.outsideInclusion_mem_iff]
  change ¬ (‖((outerCornerOutside c d (halfSpaceToCorner p)).1 : ℂ)‖ < 3 ∧
      ‖((outerCornerOutside c d (halfSpaceToCorner p)).2 : ℂ)‖ < normalRadius) ↔ _
  rw [outerCornerOutside_norm_base, outerCornerOutside_norm_normal]
  have ha := (halfSpaceToCorner p).1.1.property.1
  have hb := (halfSpaceToCorner p).2.1.property.1
  constructor
  · intro h
    by_contra hn
    push Not at hn
    have hpa : 0 < ((halfSpaceToCorner p).1.1 : ℝ) := lt_of_le_of_ne ha (Ne.symm hn.1)
    have hpb : 0 < ((halfSpaceToCorner p).2.1 : ℝ) := lt_of_le_of_ne hb (Ne.symm hn.2)
    exact h ⟨by linarith, by linarith⟩
  · rintro (h | h) hp
    · rw [h] at hp
      linarith [hp.1]
    · rw [h] at hp
      linarith [hp.2]

/-- Squaring sends precisely the union of the two physical outer faces to
the boundary hyperplane of the standard half-space chart. -/
theorem outerCornerChart_normal_zero_iff (negative : Bool) (c d : ℝ)
    (p : halfCornerDomain) :
    (outerCornerChart negative c d (halfSpaceOuterChart negative c d p)).val 0 = 0 ↔
      halfSpaceOuterChart negative c d p ∈ GlobalPlumbingBoundaryDefs.boundarySet negative := by
  rw [outerCornerChart_apply, corner_boundary_iff]
  have hf := congrArg Prod.fst (halfSpaceToCorner_deficits p)
  have hs := congrArg Prod.snd (halfSpaceToCorner_deficits p)
  dsimp only [Prod.fst, Prod.snd] at hf hs
  change p.val.1.val.2 = 0 ↔ _
  rw [hf, hs]
  have h := squareMap_boundary_iff (squareRoot p.val.1)
  rwa [squareMap_squareRoot] at h

theorem exists_outerCornerChart (negative : Bool)
    (z : sphere (0 : ℂ) 3) (w : sphere (0 : ℂ) normalRadius) :
    ∃ c d : ℝ, outerMark negative
      (z, ⟨w.val, mem_closedBall_zero_iff.mpr (mem_sphere_zero_iff_norm.mp w.property).le⟩)
        ∈ (outerCornerChart negative c d).source := by
  obtain ⟨c, d, h⟩ := exists_halfSpaceOuterChart_at_corner negative z w
  exact ⟨c, d, by rw [outerCornerChart_source]; exact ⟨halfCornerCenter, h⟩⟩

end Poincare4D.CompactAtlasModels

#print axioms Poincare4D.CompactAtlasModels.H4
#print axioms Poincare4D.CompactAtlasModels.cornerModel
#print axioms Poincare4D.CompactAtlasModels.cornerModel_normal
#print axioms Poincare4D.CompactAtlasModels.cornerModel_horizontal
#print axioms Poincare4D.CompactAtlasModels.cornerModel_firstAngle
#print axioms Poincare4D.CompactAtlasModels.cornerModel_secondAngle
#print axioms Poincare4D.CompactAtlasModels.cornerCoordinates
#print axioms Poincare4D.CompactAtlasModels.isOpenEmbedding_cornerCoordinates
#print axioms Poincare4D.CompactAtlasModels.cornerCoordinateChart
#print axioms Poincare4D.CompactAtlasModels.cornerCoordinateChart_source
#print axioms Poincare4D.CompactAtlasModels.outerCornerChart
#print axioms Poincare4D.CompactAtlasModels.outerCornerChart_source
#print axioms Poincare4D.CompactAtlasModels.outerCornerChart_apply
#print axioms Poincare4D.CompactAtlasModels.corner_boundary_iff
#print axioms Poincare4D.CompactAtlasModels.outerCornerChart_normal_zero_iff
#print axioms Poincare4D.CompactAtlasModels.exists_outerCornerChart
