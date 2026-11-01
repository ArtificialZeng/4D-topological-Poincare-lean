import UnitNormalMatchingTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualUnitCapRelativeNormalMatching
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff Classical
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualUnitBoundaryPolarRoom ActualUnitCapIntegerInsertion
open ActualUnitSourceComplementRetraction
open ActualSmoothNormalTrivialization ActualNormalQuotientBundle ActualImmersionNormalFrame
open ActualWhitneyBoundaryFraming ActualIntegerFramingObstruction ActualWhitneyCircle

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {cap : ℂ → X} {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞}
  {theta0 : Circle} {beta : ℂ} {a : ℝ} {U : Set X}
  {E : PolarRoom cap c theta0 beta a U} {m : ℤ} {caller : ℝ}

/-- Restrict the ACTUAL partial source inverse to its SAME actual V; there is
no replacement or global polar inverse. -/
def restrictedSource (L : UnitCapIntegerInsertionData E m caller) :
    OpenPartialHomeomorph (ℝ×ℝ) ℂ := L.sourceChart.toOpenPartialHomeomorph.restr L.V
lemma restrictedSource_source (L : UnitCapIntegerInsertionData E m caller) :
    (restrictedSource L).source=L.V := by
  change L.sourceChart.source ∩ interior L.V=L.V
  rw [L.open_V.interior_eq]
  exact inter_eq_right.mpr L.V_source
lemma restrictedSource_formula (L : UnitCapIntegerInsertionData E m caller) (q : ℝ×ℝ) :
    restrictedSource L q=L.sourceChart q := rfl
lemma restrictedSource_rectangle (L : UnitCapIntegerInsertionData E m caller) :
    ActualUnitSourceComplementRetraction.rectangle⊆(restrictedSource L).source := by
  rw [restrictedSource_source]
  exact L.rectangle_in
lemma restrictedSource_side (L : UnitCapIntegerInsertionData E m caller) :
    ∀ q∈(restrictedSource L).source,restrictedSource L q∈UnitDisk ↔ 0≤q.2 := by
  intro q hq
  rw [restrictedSource_source] at hq
  exact L.source_disk_iff q hq
lemma restrictedSource_patch (L : UnitCapIntegerInsertionData E m caller) :
    restrictedSource L '' patchInterior=L.sourceChart '' patchInterior := rfl

/-- Every ACTUAL compact-support representative in the old disk lies in the
literal source patch. Thus the entire unchanged disk has old equality germs. -/
lemma unchanged_outside_footprint (L : UnitCapIntegerInsertionData E m caller)
    {z : ℂ} (hz : z∈unchanged (restrictedSource L)) :
    z∉L.sourceChart '' ActualGlobalBoundaryTwistInsertion.sourceSupport L.eta := by
  rintro ⟨q,hq,hqz⟩
  have hqV := L.support_in hq
  have hqD : L.sourceChart q∈UnitDisk := by rw [hqz];exact hz.1
  have hv : 0≤q.2 := (L.source_disk_iff q hqV).mp hqD
  apply hz.2
  refine ⟨q,?_,hqz⟩
  exact ⟨by linarith [hq.1.1],by linarith [hq.1.2],hv,by linarith [hq.2.2]⟩
lemma unchanged_actual_germ (L : UnitCapIntegerInsertionData E m caller)
    {z : ℂ} (hz : z∈unchanged (restrictedSource L)) : L.capNew=ᶠ[𝓝 z] cap :=
  L.outside_germ z (unchanged_outside_footprint L hz)

/-- This is a primitive INTERIOR room condition, visibly retained; it is not
an unproved new-normal-coordinate or matching assumption. -/
lemma capNew_interior (L : UnitCapIntegerInsertionData E m caller)
    (oldHint : ∀ z∈UnitDisk,JFour.IsInteriorPoint (cap z))
    (hU : ∀ x∈U,JFour.IsInteriorPoint x) :
    ∀ z∈UnitDisk,JFour.IsInteriorPoint (L.capNew z) := by
  intro z hz
  by_cases he : L.capNew z=cap z
  · rw [he]
    exact oldHint z hz
  · exact hU _ (L.changed_in_U z he)

omit [T2Space X] [IsManifold JFour ∞ X] in
lemma genuine_transport_eq_cast {x y : X} (he : x=y) (v : TangentSpace JFour x) :
    tangentTransport he v=tangentSpaceCast JFour x y v := by
  cases he
  rfl
end Poincare4D.ActualUnitCapRelativeNormalMatching
#print axioms Poincare4D.ActualUnitCapRelativeNormalMatching.unchanged_actual_germ
#print axioms Poincare4D.ActualUnitCapRelativeNormalMatching.capNew_interior
