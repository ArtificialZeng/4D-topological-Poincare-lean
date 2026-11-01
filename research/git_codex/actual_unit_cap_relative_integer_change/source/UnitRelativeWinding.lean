import UnitRelativeDenominator
import UnitRatioExcisionMain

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
open ActualUnitCapNativeRectangleIndex ActualUnitCapNativeRectangleRatio
open ActualNativePatchBoundaryIndex ActualLoopRatioWinding

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {cap : ℂ → X} {hc : ContMDiff IPlane JFour ∞ cap}
  {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞}
  {theta0 : Circle} {beta : ℂ} {a : ℝ} {U : Set X}
  {E : PolarRoom cap c theta0 beta a U} {caller : ℝ} {m : ℤ}
  (M : MarkedBoundaryFrame cap c beta)
  (Dold : ActualIntegerFramingData cap hc disk (Homeomorph.refl _) M.sigma)
  (L : UnitCapIntegerInsertionData E m caller) (Sec : UnitCapPrescribedSectionData L)
  (Mat : UnitCapRelativeNormalMatchingData Dold.coordinates L Sec.sigma)
  (R : UnitCapRectangleCoordinatesData L Sec)
  {tau : ℝ} (I : UnitRectangleIndexData L Sec R Mat tau)
  (D : UnitRectangleRatioData M Dold L Sec Mat R)

theorem actual_rectangle_ratio_loop :
    (scalarRho M Dold L Sec Mat R D).comp ⟨I.b,I.b.continuous⟩=
      loopQuotient I.loop (D.gOld.comp (ActualNativePatchBoundaryIndex.boundaryBase I.b)) := by
  apply ContinuousMap.ext
  intro z
  apply Subtype.ext
  change (D.rho (scalarFront (I.b z))).val=
    (I.loop z).val/(D.gOld (ActualNativePatchBoundaryIndex.boundaryBase I.b z)).val
  have hq : frontRect (scalarFront (I.b z))=ActualNativePatchBoundaryIndex.boundaryBase I.b z := by
    apply Subtype.ext
    rfl
  rw [D.rho_value,D.new_value,I.loop_value,hq]

include D in
/-- Actual global old/new obstruction difference equals the actual native
new numerator boundary index. Denominator winding0 is proved, not assumed. -/
theorem actual_relative_winding (h0 : 0<tau) (h1 : tau<1) :
    integerWinding (loopQuotient Mat.integer.loop Dold.loop)=integerWinding I.loop := by
  have he := ActualUnitCircleRatioExcision.actual_unit_circle_ratio_excision
    X cap hc c theta0 beta a U E m caller M Dold L Sec Mat tau h0 h1
    I.b I.boundary_formula (scalarRho M Dold L Sec Mat R D)
    (scalarRho_bottom M Dold L Sec Mat R D)
    (scalarRho_sides M Dold L Sec Mat R D)
  calc
    _ = integerWinding ((scalarRho M Dold L Sec Mat R D).comp ⟨I.b,I.b.continuous⟩) := he
    _ = integerWinding (loopQuotient I.loop (D.gOld.comp (ActualNativePatchBoundaryIndex.boundaryBase I.b))) :=
      congrArg integerWinding (actual_rectangle_ratio_loop M Dold L Sec Mat R I D)
    _ = integerWinding I.loop-integerWinding (D.gOld.comp (ActualNativePatchBoundaryIndex.boundaryBase I.b)) :=
      loopRatioWindingTarget_holds.2.1 _ _
    _ = integerWinding I.loop := by rw [rectangle_value_winding_zero,sub_zero]

end Poincare4D.ActualUnitCapRelativeIntegerChange
#print axioms Poincare4D.ActualUnitCapRelativeIntegerChange.actual_relative_winding
