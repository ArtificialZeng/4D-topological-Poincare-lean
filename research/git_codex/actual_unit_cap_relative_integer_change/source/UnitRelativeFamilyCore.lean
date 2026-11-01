import UnitRelativeWinding

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualUnitCapRelativeIntegerChange
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs ActualImmersionNormalFrame
open ActualUnitBoundaryPolarRoom ActualUnitCapIntegerInsertion ActualUnitCapPrescribedSection
open ActualOriginalSameCapBoundaryFrame ActualUnitCapRelativeNormalMatching
open ActualIntegerFramingObstruction ActualWhitneyBoundaryFraming ActualNormalQuotientBundle
open ActualUnitSourceComplementRetraction ActualUnitCapNativeBottomCoordinates
open ActualUnitCapCommonOrientation ActualUnitCapNativeRectangleCoordinates
open ActualUnitCapNativeRectangleIndex ActualUnitCapNativeRectangleRatio ActualLoopRatioWinding

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {cap : ℂ → X} {hc : ContMDiff IPlane JFour ∞ cap}
  {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞}
  {theta0 : Circle} {beta : ℂ} {a : ℝ} {U : Set X}
  {E : PolarRoom cap c theta0 beta a U} {caller : ℝ}
  (M : MarkedBoundaryFrame cap c beta)
  (Dold : ActualIntegerFramingData cap hc disk (Homeomorph.refl _) M.sigma)
  (F : UnitCommonOrientationFamilyData Dold.coordinates E caller)

theorem actual_family_winding : ∀ m : ℤ,
    integerWinding ((F.Match m).integer.loop)=integerWinding Dold.loop-F.common.s*m := by
  obtain ⟨J⟩ := actual_unit_rectangle_family_index X cap hc Dold.coordinates c theta0 beta a U E caller
    F (1/2) (by norm_num) (by norm_num)
  intro m
  obtain ⟨D⟩ := actual_chosen_unit_rectangle_ratio X cap hc c theta0 beta a U E m caller
    M Dold (F.L m) (F.Sec m) (F.Match m) (J.R m)
  have h := actual_relative_winding M Dold (F.L m) (F.Sec m) (F.Match m) (J.R m) (J.I m) D
    (by norm_num) (by norm_num)
  rw [loopRatioWindingTarget_holds.2.1,J.winding_common m] at h
  calc
    _ = -(F.common.s)*m+integerWinding Dold.loop := sub_eq_iff_eq_add.mp h
    _ = _ := by ring

theorem actual_family_integer_change : ∀ m : ℤ,
    (F.Match m).integer.winding.value=Dold.winding.value-F.common.s*m := by
  intro m
  rw [integerLoopData_value,integerLoopData_value]
  exact actual_family_winding M Dold F m

theorem unitRelativeIntegerFamilyTarget_holds : unitRelativeIntegerFamilyTarget := by
  intro X _ _ _ _ cap hc c theta0 beta a U E caller M Dold F
  have hc := actual_family_integer_change M Dold F
  have hz : (F.Match (F.common.s*Dold.winding.value)).integer.winding.value=0 := by
    rw [hc]
    rcases F.common.sign_cases with hs | hs
    · rw [hs]
      ring
    · rw [hs]
      ring
  refine ⟨{
    winding_change := actual_family_winding M Dold F
    actual_integer_change := hc
    all_integer_values := ?_
    repair_integer_zero := hz
    repaired_section := ((F.Match (F.common.s*Dold.winding.value)).integer.extension_iff).mpr hz }⟩
  intro n
  rcases F.common.sign_cases with hs | hs
  · refine ⟨Dold.winding.value-n,?_⟩
    rw [hc,hs]
    ring
  · refine ⟨n-Dold.winding.value,?_⟩
    rw [hc,hs]
    ring

end Poincare4D.ActualUnitCapRelativeIntegerChange
#print axioms Poincare4D.ActualUnitCapRelativeIntegerChange.unitRelativeIntegerFamilyTarget_holds
