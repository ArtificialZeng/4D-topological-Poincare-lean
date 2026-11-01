import EndpointSignBridgeCore
import FreePullbackOrientation

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical unitInterval
namespace Poincare4D.ActualNativeOrientationNextSpec
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar NormalTubeParallelTransversality
open OpenEqOnWhitneyCollar ActualEndpointWhitneyDeterminants
open ActualEndpointIntersectionCoefficients ActualSphereCoorientationIndex
open ActualOrientedPlumbingSigns ActualIntersectionSign ManifoldRelativeImmersion
open CleanSphereArcs ActualWhitneyCircle
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

abbrev NativeFour := EuclideanSpace ℝ (Fin 4)

/-- Literal coordinate basis used by the existing sheetMatrix/jointMatrix:
map the ordered standard coordinate basis back through euclideanCoordinates4.
This is not an asserted globally smooth orientation of X. -/
def standardNativeOrientation :
    Orientation ℝ NativeFour (Fin (Module.finrank ℝ NativeFour)) := by
  simpa [NativeFour] using
    (((Pi.basisFun ℝ (Fin 4)).map euclideanCoordinates4.symm.toLinearEquiv).orientation)

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Computed comparison of genuine ambient orientation with the literal native
coordinate basis at this point. Native values alone need not be continuous. -/
def nativeOrientationCorrection (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    (x : X) : ℤ :=
  if (ambientSmoothOrientation oX).val x = standardNativeOrientation then 1 else -1

variable {r s : ℝ} {O : Opens X}
  {T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O}
  {Q : Opens X} {S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q}
  {a : NormalBall r} {b : NormalBall s}
  {A : TubeArcData O T Q S a b} {γL γR : ℝ → CellBoundary 3}

def correctedEndpointFactor (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR) (t : ℝ) : ℤ :=
  nativeOrientationCorrection oX (A.arcs.leftExtension t) * endpointOrientationFactor E t

def orientedEndpointCoefficient (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR) (t : ℝ) : ℤ :=
  nativeOrientationCorrection oX (A.arcs.leftExtension t) * originalLocalCoefficient E t

/-- Downstream ORIGINAL first-sheet identification, deliberately not inferred
from one-dimensional matched arcs or from freely assigned integer labels. It
retains literal original sphere parameterization and full two-dimensional germ.
This predicate is NOT a premise of the constancy target below. -/
def originalFirstSheetGerms
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR) (f : C(CleanSphereArcs.SphereTwo,X)) : Prop :=
  ∀ t : ℝ, t=0 ∨ t=1 →
    (fun z : CellBoundary 3 => f (cellBoundary3Sphere z)) =ᶠ[𝓝 (γL t)] normalSlice O T a

def originalSecondSheetGerms
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR) (g : C(CleanSphereArcs.SphereTwo,X)) : Prop :=
  ∀ t : ℝ, t=0 ∨ t=1 →
    (fun z : CellBoundary 3 => g (cellBoundary3Sphere z)) =ᶠ[𝓝 (γR t)] normalSlice Q S b

/-- GENUINE missing orientation constancy producer. The ambient orientation,
original tubes and actual selected E are the only geometric inputs. Neither
uncorrected kappa constancy, desired endpoint signs nor successful frames are
premises. In particular this target does not assert that arbitrary family labels
are geometric or prove a vanishing group-ring incidence coefficient. -/
def nativeEndpointOrientationConstancyTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (oX : DifferentialGeometry.ManifoldOrientation JFour X 4)
    (r s : ℝ) (O : Opens X)
    (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O)
    (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
    (a : NormalBall r) (b : NormalBall s)
    (A : TubeArcData O T Q S a b) (γL γR : ℝ → CellBoundary 3)
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR),
    correctedEndpointFactor oX E 0 = correctedEndpointFactor oX E 1 ∧
    (correctedEndpointFactor oX E 0 = 1 ∨ correctedEndpointFactor oX E 0 = -1) ∧
    ∀ t : ℝ, t=0 ∨ t=1 →
      correctedEndpointFactor oX E 0 * orientedEndpointCoefficient oX E t =
        integerSign (endpointDelta E t)

#print axioms standardNativeOrientation
#print axioms nativeEndpointOrientationConstancyTarget
end Poincare4D.ActualNativeOrientationNextSpec
