import OuterFaceBoundary
import HalfSpaceBoundaryRestriction

/-! Actual three-dimensional boundary charts obtained by restricting the
two already constructed outer-face half-space charts. No existing atlas
on the whole physical boundary is assumed. -/

noncomputable section

set_option autoImplicit false

open Set Metric Topology

namespace Poincare4D.OuterBoundaryIdentification

open GlobalSelfPlumbing GlobalPlumbingBoundaryDefs PlumbingOuterFaces OuterFaceHalfSpace
open HalfSpaceBoundaryRestriction

abbrev E3 := EuclideanSpace ℝ (Fin 3)

theorem baseFaceCompatible (negative : Bool) (c : ℝ) :
    Compatible (baseFaceChartH4 negative c) (boundarySet negative) :=
  baseFaceChartH4_normal_zero_iff negative c

theorem normalFaceCompatible (negative : Bool) (c : ℝ) :
    Compatible (normalFaceChartH4 negative c) (boundarySet negative) :=
  normalFaceChartH4_normal_zero_iff negative c

def baseFaceE3Chart (negative : Bool) (c : ℝ) :
    OpenPartialHomeomorph (BoundarySpace negative) E3 :=
  boundaryChart (baseFaceChartH4 negative c) (boundarySet negative)
    (baseFaceCompatible negative c) (baseFace_boundarySource_nonempty negative c)

def normalFaceE3Chart (negative : Bool) (c : ℝ) :
    OpenPartialHomeomorph (BoundarySpace negative) E3 :=
  boundaryChart (normalFaceChartH4 negative c) (boundarySet negative)
    (normalFaceCompatible negative c) (normalFace_boundarySource_nonempty negative c)

@[simp] theorem baseFaceE3Chart_source (negative : Bool) (c : ℝ) :
    (baseFaceE3Chart negative c).source = Subtype.val ⁻¹' (baseFaceChartH4 negative c).source :=
  boundaryChart_source _ _ _ _

@[simp] theorem normalFaceE3Chart_source (negative : Bool) (c : ℝ) :
    (normalFaceE3Chart negative c).source = Subtype.val ⁻¹' (normalFaceChartH4 negative c).source :=
  boundaryChart_source _ _ _ _

theorem baseFaceE3Chart_apply (negative : Bool) (c : ℝ) (x : BoundarySpace negative)
    (hx : x.val ∈ (baseFaceChartH4 negative c).source) :
    baseFaceE3Chart negative c x = zeroProject (baseFaceChartH4 negative c x.val) :=
  boundaryChart_apply _ _ _ _ x hx

theorem normalFaceE3Chart_apply (negative : Bool) (c : ℝ) (x : BoundarySpace negative)
    (hx : x.val ∈ (normalFaceChartH4 negative c).source) :
    normalFaceE3Chart negative c x = zeroProject (normalFaceChartH4 negative c x.val) :=
  boundaryChart_apply _ _ _ _ x hx

theorem baseFaceE3Chart_target (negative : Bool) (c : ℝ) :
    (baseFaceE3Chart negative c).target = targetBoundary (baseFaceChartH4 negative c) :=
  boundaryChart_target _ _ _ _

theorem normalFaceE3Chart_target (negative : Bool) (c : ℝ) :
    (normalFaceE3Chart negative c).target = targetBoundary (normalFaceChartH4 negative c) :=
  boundaryChart_target _ _ _ _

/-- Exact phase and Cartesian coordinates on every zero-deficit point of
the actual base-face chart, including Cartesian normal zero. -/
theorem baseFaceE3Chart_at_parameter (negative : Bool) (c : ℝ) (p : baseFaceDomain)
    (hp : (p.1.1 : ℝ) = 0) :
    baseFaceE3Chart negative c
      ⟨baseFaceChart negative c p,(baseFace_boundary_iff negative c p).mpr hp⟩ =
        WithLp.toLp 2 ![p.1.2.1,p.1.2.2.1,p.1.2.2.2] := by
  rw [baseFaceE3Chart_apply negative c _ (by rw [baseFaceChartH4_source]; exact ⟨p,rfl⟩),
    baseFaceChartH4_apply]
  ext j
  fin_cases j <;> rfl

/-- Exact normal phase and Cartesian base coordinates on the entire
zero-deficit slice of the actual normal-face chart. -/
theorem normalFaceE3Chart_at_parameter (negative : Bool) (c : ℝ) (p : normalFaceDomain)
    (hp : (p.1.1 : ℝ) = 0) :
    normalFaceE3Chart negative c
      ⟨normalFaceChart negative c p,(normalFace_boundary_iff negative c p).mpr hp⟩ =
        WithLp.toLp 2 ![p.1.2.1,p.1.2.2.1,p.1.2.2.2] := by
  rw [normalFaceE3Chart_apply negative c _ (by rw [normalFaceChartH4_source]; exact ⟨p,rfl⟩),
    normalFaceChartH4_apply]
  ext j
  fin_cases j <;> rfl

theorem exists_baseFaceE3Chart (negative : Bool) (x : BoundarySpace negative) (p : Outside)
    (hx : x.val = outsideInclusion negative p)
    (hbase : ‖(p.1 : ℂ)‖ = 3) (hnormal : ‖(p.2 : ℂ)‖ < normalRadius) :
    ∃ c : ℝ,x ∈ (baseFaceE3Chart negative c).source := by
  obtain ⟨c,hc⟩ := exists_baseFaceChartH4 negative p hbase hnormal
  refine ⟨c,?_⟩
  rw [baseFaceE3Chart_source]
  change x.val ∈ (baseFaceChartH4 negative c).source
  rw [hx]
  exact hc

theorem exists_normalFaceE3Chart (negative : Bool) (x : BoundarySpace negative) (p : Outside)
    (hx : x.val = outsideInclusion negative p)
    (hbase : ‖(p.1 : ℂ)‖ < 3) (hbase2 : 2 ≤ ‖(p.1 : ℂ)‖)
    (hnormal : ‖(p.2 : ℂ)‖ = normalRadius) :
    ∃ c : ℝ,x ∈ (normalFaceE3Chart negative c).source := by
  obtain ⟨c,hc⟩ := exists_normalFaceChartH4 negative p hbase hbase2 hnormal
  refine ⟨c,?_⟩
  rw [normalFaceE3Chart_source]
  change x.val ∈ (normalFaceChartH4 negative c).source
  rw [hx]
  exact hc

end Poincare4D.OuterBoundaryIdentification

#print axioms Poincare4D.OuterBoundaryIdentification.E3
#print axioms Poincare4D.OuterBoundaryIdentification.baseFaceCompatible
#print axioms Poincare4D.OuterBoundaryIdentification.normalFaceCompatible
#print axioms Poincare4D.OuterBoundaryIdentification.baseFaceE3Chart
#print axioms Poincare4D.OuterBoundaryIdentification.normalFaceE3Chart
#print axioms Poincare4D.OuterBoundaryIdentification.baseFaceE3Chart_source
#print axioms Poincare4D.OuterBoundaryIdentification.normalFaceE3Chart_source
#print axioms Poincare4D.OuterBoundaryIdentification.baseFaceE3Chart_apply
#print axioms Poincare4D.OuterBoundaryIdentification.normalFaceE3Chart_apply
#print axioms Poincare4D.OuterBoundaryIdentification.baseFaceE3Chart_target
#print axioms Poincare4D.OuterBoundaryIdentification.normalFaceE3Chart_target
#print axioms Poincare4D.OuterBoundaryIdentification.baseFaceE3Chart_at_parameter
#print axioms Poincare4D.OuterBoundaryIdentification.normalFaceE3Chart_at_parameter
#print axioms Poincare4D.OuterBoundaryIdentification.exists_baseFaceE3Chart
#print axioms Poincare4D.OuterBoundaryIdentification.exists_normalFaceE3Chart
