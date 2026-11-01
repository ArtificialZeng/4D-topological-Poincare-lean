import UnitCircleRatioTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualUnitCapCircleRatioTrace
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs ActualImmersionNormalFrame
open ActualUnitBoundaryPolarRoom ActualUnitCapIntegerInsertion ActualUnitCapPrescribedSection
open ActualOriginalSameCapBoundaryFrame ActualUnitCapRelativeNormalMatching
open ActualIntegerFramingObstruction ActualWhitneyBoundaryFraming ActualNormalQuotientBundle
open ActualUnitSourceComplementRetraction ActualUnitCapNativeBottomCoordinates

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {cap : ℂ → X} {hc : ContMDiff IPlane JFour ∞ cap}
  {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞}
  {theta0 : Circle} {beta : ℂ} {a : ℝ} {U : Set X}
  {E : PolarRoom cap c theta0 beta a U} {m : ℤ} {caller : ℝ}

omit [T2Space X] [IsManifold JFour ∞ X] in
theorem native_transport_comp {x y z : X} (hxy : x=y) (hyz : y=z)
    (v : TangentSpace JFour x) :
    tangentTransport hyz (tangentTransport hxy v)=tangentTransport (hxy.trans hyz) v := by
  cases hxy
  cases hyz
  rfl

theorem circle_outside_loops (M : MarkedBoundaryFrame cap c beta)
    (Dold : ActualIntegerFramingData cap hc disk (Homeomorph.refl _) M.sigma)
    (L : UnitCapIntegerInsertionData E m caller) (Sec : UnitCapPrescribedSectionData L)
    (Match : UnitCapRelativeNormalMatchingData Dold.coordinates L Sec.sigma)
    (theta : Circle) (ht : (theta : ℂ)∉L.sourceChart '' patchInterior) :
    Match.integer.loop theta=Dold.loop theta := by
  let z : disk := boundaryBase (Homeomorph.refl _) theta
  obtain ⟨he,hm⟩ := Match.unchanged_matching z ht
  have hcol : tangentTransport he (markedColumn cap c beta M.boundary_eq theta 0)=
      markedColumn L.capNew c beta Sec.boundary_eq theta 0 := by
    dsimp only [markedColumn]
    exact native_transport_comp (M.boundary_eq theta).symm he _
  apply Subtype.ext
  rw [Match.integer.loop_value,Dold.loop_value]
  change (Match.integer.diskCoordinates ⟨z,Sec.sigma.value theta⟩).2=
    (Dold.diskCoordinates ⟨z,M.sigma.value theta⟩).2
  rw [M.sigma_value,Sec.sigma_value,Dold.coordinate_restrict]
  rw [←hcol]
  exact (hm (markedColumn cap c beta M.boundary_eq theta 0)).symm

theorem circle_outside_ratio (M : MarkedBoundaryFrame cap c beta)
    (Dold : ActualIntegerFramingData cap hc disk (Homeomorph.refl _) M.sigma)
    (L : UnitCapIntegerInsertionData E m caller) (Sec : UnitCapPrescribedSectionData L)
    (Match : UnitCapRelativeNormalMatchingData Dold.coordinates L Sec.sigma)
    (theta : Circle) (ht : (theta : ℂ)∉L.sourceChart '' patchInterior) :
    actualRatio M Dold L Sec Match theta=⟨1,one_ne_zero⟩ := by
  apply Subtype.ext
  change ((Match.integer.loop theta).val/(Dold.loop theta).val)=(1 : ℂ)
  rw [circle_outside_loops M Dold L Sec Match theta ht]
  exact div_self (Dold.loop theta).property

end Poincare4D.ActualUnitCapCircleRatioTrace
#print axioms Poincare4D.ActualUnitCapCircleRatioTrace.circle_outside_loops
#print axioms Poincare4D.ActualUnitCapCircleRatioTrace.circle_outside_ratio
