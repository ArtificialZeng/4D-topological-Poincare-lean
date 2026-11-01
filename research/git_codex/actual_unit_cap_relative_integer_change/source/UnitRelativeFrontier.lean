import UnitRelativeIntegerTarget
import UnitRectangleRatioMain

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
open ActualTwistWholeBoundaryIndex ActualNativePatchBoundaryIndex

/-- The genuine complex/real-plane homeomorphism carries the same rectangle
frontier. The types are related explicitly, not silently identified. -/
def scalarFront (p : frontier RectangleRadialExcision.rectangle) : RectFront := by
  refine ⟨planeOf p.val,?_⟩
  let H : ℂ ≃ₜ (ℝ × ℝ) := Complex.equivRealProdCLM.toHomeomorph
  have hpre : H ⁻¹' ClosedBoundaryTwistPatch.rectangle=RectangleRadialExcision.rectangle := by
    ext z
    exact planeOf_mem z
  change p.val∈H ⁻¹' frontier ClosedBoundaryTwistPatch.rectangle
  rw [H.preimage_frontier,hpre]
  exact p.property

theorem scalarFront_continuous : Continuous scalarFront :=
  ((Complex.continuous_re.prodMk Complex.continuous_im).comp continuous_subtype_val).subtype_mk _

theorem scalarFront_bottom (p : frontier RectangleRadialExcision.rectangle)
    (hp : p.val.re∈Icc (0 : ℝ) 1) (hv : p.val.im=0) :
    scalarFront p=bottomFront ⟨p.val.re,hp⟩ := by
  apply Subtype.ext
  exact Prod.ext rfl hv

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
  (D : UnitRectangleRatioData M Dold L Sec Mat R)

def scalarRho : C(frontier RectangleRadialExcision.rectangle,Punctured) :=
  D.rho.comp ⟨scalarFront,scalarFront_continuous⟩

theorem scalarRho_bottom (p : frontier RectangleRadialExcision.rectangle)
    (hp : p.val.re∈Icc (0 : ℝ) 1) (hv : p.val.im=0) :
    scalarRho M Dold L Sec Mat R D p=
      ActualUnitCapCircleRatioTrace.actualRatio M Dold L Sec Mat
        (bottomTheta L ⟨p.val.re,hp⟩) := by
  change D.rho (scalarFront p)=_
  rw [scalarFront_bottom p hp hv,D.bottom_ratio]
  rfl

theorem scalarRho_sides (p : frontier RectangleRadialExcision.rectangle)
    (hp : p.val.re=0 ∨ p.val.re=1 ∨ p.val.im=2) :
    scalarRho M Dold L Sec Mat R D p=⟨1,one_ne_zero⟩ := by
  apply D.three_sides_one
  exact hp

end Poincare4D.ActualUnitCapRelativeIntegerChange
#print axioms Poincare4D.ActualUnitCapRelativeIntegerChange.scalarFront
#print axioms Poincare4D.ActualUnitCapRelativeIntegerChange.scalarRho_bottom
