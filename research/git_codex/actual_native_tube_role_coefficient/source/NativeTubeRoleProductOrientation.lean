import NativeTubeFixedNormalTarget
import NativeTubeRoleSphereOrientation
import NativeTubeRoleNormalDictionary
import NativeProductOrientationReuse
import DifferentialGeometry.Topology.Manifold.SmoothOrientationCompatible
import DifferentialGeometry.Topology.Manifold.SmoothOrientationComparison
import DifferentialGeometry.Topology.Manifold.SmoothOrientationOpen

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualNativeTubeRoleCoefficient
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Manifold
open ActualSmoothMorseNormalProducts ManifoldRelativeImmersion
open NormalTubeParallelTransversality ActualTransverseSphereCornerChart
open ActualWhitneyMeetingEndpointSignComparison ActualIntersectionSign
open ActualSphereHomologyOutwardComparison ActualNativeOrientationNextSpec ActualNativeEndpointOrientation
open ActualOrientedPlumbingSigns TransverseSphereIntersections ActualMorseSphereNormalFraming
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2+1) := ⟨by simp⟩

def actualNormalBallSmoothOrientation (s : ℝ) :
    SmoothOrientation 𝓘(ℝ,NativeTwo) (NormalBall s) :=
  restrictSmoothOrientation 𝓘(ℝ,NativeTwo) (normalBallOpen s)
    (euclideanSmoothOrientation NativeTwo (by simpa [NativeTwo] using
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation))

def actualNormalBallManifoldOrientation (s : ℝ) :
    DifferentialGeometry.ManifoldOrientation 𝓘(ℝ,NativeTwo) (NormalBall s)
      (Module.finrank ℝ NativeTwo) :=
  Classical.choose (exists_manifoldOrientation_eq_of_smoothOrientation
    𝓘(ℝ,NativeTwo) (actualNormalBallSmoothOrientation s))

theorem actual_normalBall_manifold_orientation_spec (s : ℝ) :
    (actualNormalBallManifoldOrientation s).orientation = (actualNormalBallSmoothOrientation s).val :=
  Classical.choose_spec (exists_manifoldOrientation_eq_of_smoothOrientation
    𝓘(ℝ,NativeTwo) (actualNormalBallSmoothOrientation s))

def actualCellSphereManifoldOrientation :
    DifferentialGeometry.ManifoldOrientation 𝓘(ℝ,NativeTwo) (CellBoundary 3)
      (Module.finrank ℝ NativeTwo) :=
  Classical.choose (exists_manifoldOrientation_eq_of_smoothOrientation
    𝓘(ℝ,NativeTwo) actualCellSphereSmoothOutwardOrientation)

theorem actual_cellSphere_manifold_orientation_spec :
    actualCellSphereManifoldOrientation.orientation = actualCellSphereSmoothOutwardOrientation.val :=
  Classical.choose_spec (exists_manifoldOrientation_eq_of_smoothOrientation
    𝓘(ℝ,NativeTwo) actualCellSphereSmoothOutwardOrientation)

def actualNormalSphereProductManifoldOrientation (s : ℝ) :
    DifferentialGeometry.ManifoldOrientation NormalProductModel (NormalSphereProduct s)
      (Module.finrank ℝ NativeTwo + Module.finrank ℝ NativeTwo) :=
  DifferentialGeometry.productOrientation 𝓘(ℝ,NativeTwo) 𝓘(ℝ,NativeTwo)
    (by simp [NativeTwo]) (by simp [NativeTwo])
    (actualNormalBallManifoldOrientation s) actualCellSphereManifoldOrientation

/-- Genuine standard-normal times actual-outward-source product orientation,
constructed through the already-selected real product orientation theorem. -/
def actualNormalSphereProductSmoothOrientation (s : ℝ) :
    SmoothOrientation NormalProductModel (NormalSphereProduct s) := by
  have op : DifferentialGeometry.ManifoldOrientation NormalProductModel (NormalSphereProduct s)
      (Module.finrank ℝ (NativeTwo × NativeTwo)) := by
    simpa [NativeTwo,Module.finrank_prod] using actualNormalSphereProductManifoldOrientation s
  exact smoothOrientationOfManifoldOrientation NormalProductModel op

/-- The original real product-basis characterization is retained explicitly. -/
theorem actual_normal_product_orientation_characterization (s : ℝ)
    (b : NormalBall s) (u : CellBoundary 3)
    (BN : Module.Basis (Fin (Module.finrank ℝ NativeTwo)) ℝ (TangentSpace 𝓘(ℝ,NativeTwo) b))
    (BC : Module.Basis (Fin (Module.finrank ℝ NativeTwo)) ℝ (TangentSpace 𝓘(ℝ,NativeTwo) u))
    (hN : BN.orientation = (actualNormalBallManifoldOrientation s).orientation b)
    (hC : BC.orientation = actualCellSphereManifoldOrientation.orientation u) :
    (DifferentialGeometry.productTangentBasis 𝓘(ℝ,NativeTwo) 𝓘(ℝ,NativeTwo) BN BC).orientation =
      (actualNormalSphereProductManifoldOrientation s).orientation (b,u) :=
  DifferentialGeometry.productOrientation_characterization 𝓘(ℝ,NativeTwo) 𝓘(ℝ,NativeTwo)
    (by simp [NativeTwo]) (by simp [NativeTwo])
    (actualNormalBallManifoldOrientation s) actualCellSphereManifoldOrientation b u BN BC hN hC

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {s : ℝ} (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
  (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)

omit [T2Space X] [IsManifold JFour ∞ X] in
/-- Actual whole-tube differential bijectivity; no successful frame is input. -/
theorem actual_wholeTube_derivative_bijective (w : NormalSphereProduct s) :
    Bijective (mfderiv NormalProductModel JFour (NormalTubeParallelTransversality.wholeTube Q S) w) := by
  rw [←wholeTubeDerivativeAt_eq Q S w]
  exact (wholeTubeDerivativeAt Q S w).bijective

def actualWholeTubePullbackSmoothOrientation :
    SmoothOrientation NormalProductModel (NormalSphereProduct s) :=
  pullbackSmoothOrientation NormalProductModel JFour (NormalTubeParallelTransversality.wholeTube Q S)
    (NormalTubeParallelTransversality.wholeTube_smooth Q S) (actual_wholeTube_derivative_bijective Q S)
    (ambientSmoothOrientation oX)

omit [T2Space X] in
/-- The two REAL smooth orientations have a locally constant agreement
predicate. Identifying this with the computed native correction remains the
explicit chart/determinant step; this is not yet the frozen constancy supplier. -/
theorem actual_product_orientation_agreement_locallyConstant :
    IsLocallyConstant (fun w : NormalSphereProduct s =>
      (actualWholeTubePullbackSmoothOrientation oX Q S).val w =
        (actualNormalSphereProductSmoothOrientation s).val w) :=
  smoothOrientation_agreement_locallyConstant NormalProductModel
    (actualWholeTubePullbackSmoothOrientation oX Q S)
    (actualNormalSphereProductSmoothOrientation s)

#print axioms actualNormalSphereProductSmoothOrientation
#print axioms actualWholeTubePullbackSmoothOrientation
#print axioms actual_product_orientation_agreement_locallyConstant
end Poincare4D.ActualNativeTubeRoleCoefficient
