import OuterFaceCharts
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.ChartedSpace

/-! Transfer both actual retained single-face chart families to Mathlib's
standard four-dimensional half-space. The physical face coverage is consumed
from its actual construction, not supplied as an extra hypothesis. -/

noncomputable section

set_option autoImplicit false

open Set Metric Topology

namespace Poincare4D.OuterFaceHalfSpace

open GlobalSelfPlumbing BoundaryPhaseCoordinates PlumbingCorner PlumbingOuterFaces

abbrev H4 := EuclideanHalfSpace 4

/-- The actual nonnegative deficit becomes coordinate zero; the phase
and the two Cartesian coordinates are the three tangent coordinates. -/
def faceModel : FaceHalfSpace4 ≃ₜ H4 where
  toFun p := ⟨WithLp.toLp 2 ![(p.1 : ℝ),p.2.1,p.2.2.1,p.2.2.2],p.1.property⟩
  invFun q := (⟨q.val 0,q.property⟩,(q.val 1,(q.val 2,q.val 3)))
  left_inv _ := rfl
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
      exact (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.comp continuous_subtype_val
    · apply Continuous.prodMk
      · exact (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.comp continuous_subtype_val
      · exact ((EuclideanSpace.proj (𝕜 := ℝ) 2).continuous.comp continuous_subtype_val).prodMk
          ((EuclideanSpace.proj (𝕜 := ℝ) 3).continuous.comp continuous_subtype_val)

@[simp] theorem faceModel_normal (p : FaceHalfSpace4) :
    (faceModel p).val 0 = (p.1 : ℝ) := rfl

@[simp] theorem faceModel_angle (p : FaceHalfSpace4) : (faceModel p).val 1 = p.2.1 := rfl

@[simp] theorem faceModel_firstCartesian (p : FaceHalfSpace4) :
    (faceModel p).val 2 = p.2.2.1 := rfl

@[simp] theorem faceModel_secondCartesian (p : FaceHalfSpace4) :
    (faceModel p).val 3 = p.2.2.2 := rfl

def baseFaceCoordinateMap : baseFaceDomain → H4 := faceModel ∘ Subtype.val

theorem isOpenEmbedding_baseFaceCoordinateMap : IsOpenEmbedding baseFaceCoordinateMap :=
  faceModel.isOpenEmbedding.comp isOpen_baseFaceDomain.isOpenEmbedding_subtypeVal

private theorem baseFaceDomainNonempty : Nonempty baseFaceDomain := by
  let p : BaseFaceSource :=
    ((⟨0,le_rfl,by norm_num⟩,zeroAngle),⟨0,by norm_num [normalRadius]⟩)
  exact ⟨baseFaceCoordinates p⟩

def baseFaceCoordinateChart : OpenPartialHomeomorph baseFaceDomain H4 := by
  let := baseFaceDomainNonempty
  exact isOpenEmbedding_baseFaceCoordinateMap.toOpenPartialHomeomorph baseFaceCoordinateMap

@[simp] theorem baseFaceCoordinateChart_source : baseFaceCoordinateChart.source = univ := by
  let := baseFaceDomainNonempty
  exact isOpenEmbedding_baseFaceCoordinateMap.toOpenPartialHomeomorph_source baseFaceCoordinateMap

def normalFaceCoordinateMap : normalFaceDomain → H4 := faceModel ∘ Subtype.val

theorem isOpenEmbedding_normalFaceCoordinateMap : IsOpenEmbedding normalFaceCoordinateMap :=
  faceModel.isOpenEmbedding.comp isOpen_normalFaceDomain.isOpenEmbedding_subtypeVal

private theorem normalFaceDomainNonempty : Nonempty normalFaceDomain := by
  let p : NormalFaceSource :=
    (⟨(2 : ℂ),by norm_num [PlumbingOuterFaces.baseAnnulus]⟩,
      (⟨0,le_rfl,by norm_num [normalRadius]⟩,zeroAngle))
  exact ⟨normalFaceCoordinates p⟩

def normalFaceCoordinateChart : OpenPartialHomeomorph normalFaceDomain H4 := by
  let := normalFaceDomainNonempty
  exact isOpenEmbedding_normalFaceCoordinateMap.toOpenPartialHomeomorph normalFaceCoordinateMap

@[simp] theorem normalFaceCoordinateChart_source : normalFaceCoordinateChart.source = univ := by
  let := normalFaceDomainNonempty
  exact isOpenEmbedding_normalFaceCoordinateMap.toOpenPartialHomeomorph_source normalFaceCoordinateMap

/-- The original actual base-face chart, with the standard half-space model. -/
def baseFaceChartH4 (negative : Bool) (c : ℝ) : OpenPartialHomeomorph (Space negative) H4 :=
  baseFaceCoordinateChart.lift_openEmbedding (isOpenEmbedding_baseFaceChart negative c)

@[simp] theorem baseFaceChartH4_source (negative : Bool) (c : ℝ) :
    (baseFaceChartH4 negative c).source = range (baseFaceChart negative c) := by
  rw [baseFaceChartH4,OpenPartialHomeomorph.lift_openEmbedding_source,
    baseFaceCoordinateChart_source,image_univ]

theorem baseFaceChartH4_apply (negative : Bool) (c : ℝ) (p : baseFaceDomain) :
    baseFaceChartH4 negative c (baseFaceChart negative c p) = faceModel p :=
  OpenPartialHomeomorph.lift_openEmbedding_apply _ _

theorem baseFaceChartH4_normal (negative : Bool) (c : ℝ) (p : baseFaceDomain) :
    (baseFaceChartH4 negative c (baseFaceChart negative c p)).val 0 = (p.1.1 : ℝ) := by
  rw [baseFaceChartH4_apply]
  rfl

/-- The original actual normal-face chart, with the standard half-space model. -/
def normalFaceChartH4 (negative : Bool) (c : ℝ) : OpenPartialHomeomorph (Space negative) H4 :=
  normalFaceCoordinateChart.lift_openEmbedding (isOpenEmbedding_normalFaceChart negative c)

@[simp] theorem normalFaceChartH4_source (negative : Bool) (c : ℝ) :
    (normalFaceChartH4 negative c).source = range (normalFaceChart negative c) := by
  rw [normalFaceChartH4,OpenPartialHomeomorph.lift_openEmbedding_source,
    normalFaceCoordinateChart_source,image_univ]

theorem normalFaceChartH4_apply (negative : Bool) (c : ℝ) (p : normalFaceDomain) :
    normalFaceChartH4 negative c (normalFaceChart negative c p) = faceModel p :=
  OpenPartialHomeomorph.lift_openEmbedding_apply _ _

theorem normalFaceChartH4_normal (negative : Bool) (c : ℝ) (p : normalFaceDomain) :
    (normalFaceChartH4 negative c (normalFaceChart negative c p)).val 0 = (p.1.1 : ℝ) := by
  rw [normalFaceChartH4_apply]
  rfl

theorem exists_baseFaceChartH4 (negative : Bool) (p : Outside)
    (hbase : ‖(p.1 : ℂ)‖ = 3) (hnormal : ‖(p.2 : ℂ)‖ < normalRadius) :
    ∃ c : ℝ,outsideInclusion negative p ∈ (baseFaceChartH4 negative c).source := by
  obtain ⟨c,q,hq,_⟩ := covers_outer_base_face negative p hbase hnormal
  exact ⟨c,by rw [baseFaceChartH4_source]; exact ⟨q,hq⟩⟩

theorem exists_normalFaceChartH4 (negative : Bool) (p : Outside)
    (hbase : ‖(p.1 : ℂ)‖ < 3) (hbase2 : 2 ≤ ‖(p.1 : ℂ)‖)
    (hnormal : ‖(p.2 : ℂ)‖ = normalRadius) :
    ∃ c : ℝ,outsideInclusion negative p ∈ (normalFaceChartH4 negative c).source := by
  obtain ⟨c,q,hq,_⟩ := covers_outer_normal_face negative p hbase hbase2 hnormal
  exact ⟨c,by rw [normalFaceChartH4_source]; exact ⟨q,hq⟩⟩

/-- The interface includes the previously excluded radius-two line. -/
theorem exists_normalFaceChartH4_radius_two (negative : Bool) (p : Outside)
    (hbase : ‖(p.1 : ℂ)‖ = 2) (hnormal : ‖(p.2 : ℂ)‖ = normalRadius) :
    ∃ c : ℝ,outsideInclusion negative p ∈ (normalFaceChartH4 negative c).source := by
  apply exists_normalFaceChartH4 negative p
  · rw [hbase]
    norm_num
  · exact hbase.ge
  · exact hnormal

end Poincare4D.OuterFaceHalfSpace

#print axioms Poincare4D.OuterFaceHalfSpace.H4
#print axioms Poincare4D.OuterFaceHalfSpace.faceModel
#print axioms Poincare4D.OuterFaceHalfSpace.faceModel_normal
#print axioms Poincare4D.OuterFaceHalfSpace.faceModel_angle
#print axioms Poincare4D.OuterFaceHalfSpace.faceModel_firstCartesian
#print axioms Poincare4D.OuterFaceHalfSpace.faceModel_secondCartesian
#print axioms Poincare4D.OuterFaceHalfSpace.baseFaceCoordinateMap
#print axioms Poincare4D.OuterFaceHalfSpace.isOpenEmbedding_baseFaceCoordinateMap
#print axioms Poincare4D.OuterFaceHalfSpace.baseFaceCoordinateChart
#print axioms Poincare4D.OuterFaceHalfSpace.baseFaceCoordinateChart_source
#print axioms Poincare4D.OuterFaceHalfSpace.normalFaceCoordinateMap
#print axioms Poincare4D.OuterFaceHalfSpace.isOpenEmbedding_normalFaceCoordinateMap
#print axioms Poincare4D.OuterFaceHalfSpace.normalFaceCoordinateChart
#print axioms Poincare4D.OuterFaceHalfSpace.normalFaceCoordinateChart_source
#print axioms Poincare4D.OuterFaceHalfSpace.baseFaceChartH4
#print axioms Poincare4D.OuterFaceHalfSpace.baseFaceChartH4_source
#print axioms Poincare4D.OuterFaceHalfSpace.baseFaceChartH4_apply
#print axioms Poincare4D.OuterFaceHalfSpace.baseFaceChartH4_normal
#print axioms Poincare4D.OuterFaceHalfSpace.normalFaceChartH4
#print axioms Poincare4D.OuterFaceHalfSpace.normalFaceChartH4_source
#print axioms Poincare4D.OuterFaceHalfSpace.normalFaceChartH4_apply
#print axioms Poincare4D.OuterFaceHalfSpace.normalFaceChartH4_normal
#print axioms Poincare4D.OuterFaceHalfSpace.exists_baseFaceChartH4
#print axioms Poincare4D.OuterFaceHalfSpace.exists_normalFaceChartH4
#print axioms Poincare4D.OuterFaceHalfSpace.exists_normalFaceChartH4_radius_two
