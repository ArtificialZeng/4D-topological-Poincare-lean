import UnitRatioSides
import UnitRatioOldBottom
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualUnitCapNativeRectangleRatio
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs ActualImmersionNormalFrame
open ActualUnitBoundaryPolarRoom ActualUnitCapIntegerInsertion ActualUnitPolarTwistPatch
open ActualOriginalSameCapBoundaryFrame ActualUnitCapNativeBottomCoordinates ActualUnitCapNativeRectangleCoordinates
open ActualNormalQuotientBundle ActualSmoothNormalTrivialization ActualIntegerFramingObstruction
open ActualUnitCapPrescribedSection ActualUnitCapRelativeNormalMatching

lemma frontRect_continuous : Continuous frontRect := continuous_subtype_val.subtype_mk _

lemma frontier_bottom_or_sides (p : RectFront) : p.val.2=0 ∨ threeSides (frontRect p) := by
  have hp := (frontRect p).property
  by_cases h0 : p.val.2=0
  · exact Or.inl h0
  right
  by_cases hl : p.val.1=0
  · exact Or.inl hl
  by_cases hr : p.val.1=1
  · exact Or.inr (Or.inl hr)
  by_cases ht : p.val.2=2
  · exact Or.inr (Or.inr ht)
  exfalso
  apply p.property.2
  change p.val∈interior (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 2)
  rw [interior_prod_eq,interior_Icc,interior_Icc]
  exact ⟨⟨lt_of_le_of_ne hp.1.1 (Ne.symm hl),lt_of_le_of_ne hp.1.2 hr⟩,
    ⟨lt_of_le_of_ne hp.2.1 (Ne.symm h0),lt_of_le_of_ne hp.2.2 ht⟩⟩

lemma frontRect_bottom (u : Arc) : frontRect (bottomFront u)=bottomRect u := rfl

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {cap : ℂ → X} {hc : ContMDiff IPlane JFour ∞ cap}
  {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞}
  {theta0 : Circle} {beta : ℂ} {a : ℝ} {U : Set X}
  {E : PolarRoom cap c theta0 beta a U} {m : ℤ} {caller : ℝ}
  (M : MarkedBoundaryFrame cap c beta)
  (Dold : ActualIntegerFramingData cap hc disk (Homeomorph.refl _) M.sigma)
  (L : UnitCapIntegerInsertionData E m caller) (Sec : UnitCapPrescribedSectionData L)
  (Mat : UnitCapRelativeNormalMatchingData Dold.coordinates L Sec.sigma)
  (R : UnitCapRectangleCoordinatesData L Sec)

lemma frontier_new_nonzero (p : RectFront) : newReading L Sec Mat R (frontRect p)≠0 := by
  rcases frontier_bottom_or_sides p with hb|hs
  · let u : Arc := ⟨p.val.1,(frontRect p).property.1⟩
    have hq : frontRect p=bottomRect u := by
      apply Subtype.ext
      exact Prod.ext rfl hb
    rw [hq,newReading_bottom]
    exact (Mat.integer.loop (bottomTheta L u)).property
  · rw [newReading_sides M Dold L Sec Mat R (frontRect p) hs]
    exact oldReading_nonzero M Dold L (frontRect p)

def frontierRatio : C(RectFront,Punctured) :=
  ⟨fun p=>⟨newReading L Sec Mat R (frontRect p)/oldReading M Dold L (frontRect p),
      div_ne_zero (frontier_new_nonzero M Dold L Sec Mat R p) (oldReading_nonzero M Dold L (frontRect p))⟩,
    (((newReading_continuous L Sec Mat R).comp frontRect_continuous).div
      ((oldReading_continuous M Dold L).comp frontRect_continuous)
      (fun p=>oldReading_nonzero M Dold L (frontRect p))).subtype_mk _⟩

lemma frontierRatio_value (p : RectFront) :
    (frontierRatio M Dold L Sec Mat R p).val=
      newReading L Sec Mat R (frontRect p)/oldReading M Dold L (frontRect p) := rfl

lemma frontierRatio_three_sides (p : RectFront) (hs : threeSides (frontRect p)) :
    frontierRatio M Dold L Sec Mat R p=⟨1,one_ne_zero⟩ := by
  apply Subtype.ext
  change newReading L Sec Mat R (frontRect p)/oldReading M Dold L (frontRect p)=1
  rw [newReading_sides M Dold L Sec Mat R (frontRect p) hs,
    div_self (oldReading_nonzero M Dold L (frontRect p))]

lemma frontierRatio_bottom (u : Arc) :
    frontierRatio M Dold L Sec Mat R (bottomFront u)=
      ActualLoopRatioWinding.loopQuotient Mat.integer.loop Dold.loop (bottomTheta L u) := by
  apply Subtype.ext
  change newReading L Sec Mat R (frontRect (bottomFront u))/oldReading M Dold L (frontRect (bottomFront u))=_
  rw [frontRect_bottom,newReading_bottom,oldReading_bottom]
  rfl
end Poincare4D.ActualUnitCapNativeRectangleRatio
#print axioms Poincare4D.ActualUnitCapNativeRectangleRatio.frontierRatio_bottom
#print axioms Poincare4D.ActualUnitCapNativeRectangleRatio.frontierRatio_three_sides
