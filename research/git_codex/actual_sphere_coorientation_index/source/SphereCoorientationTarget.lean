import EndpointIntersectionConsumer
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
open Set Function TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace InnerProductSpace
namespace Poincare4D.ActualSphereCoorientationIndex
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open CanonicalSphereArcNormal ActualEndpointIntersectionCoefficients
open ActualEndpointWhitneyDeterminants ActualLowerWhitneyRepresentative
open ActualTransverseSphereCornerChart NormalTubeParallelTransversality
open WholeWhitneyCollar TransverseSphereIntersections

def changeA (v w : E3) : ℝ := ⟪v,w⟫_ℝ / ‖v‖^2
def changeB (x v w : E3) : ℝ := ⟪radialCross x v,w⟫_ℝ / ‖v‖^2
def changeFactor (x v w : E3) : ℝ := changeA v w ^ 2 + changeB x v w ^ 2

/-- Frozen actual outward sphere change-of-basis statement. -/
def spherePositiveChangeTarget : Prop :=
  ∀ (x v w : E3), ‖x‖=1 → ⟪x,v⟫_ℝ=0 → ⟪x,w⟫_ℝ=0 → v≠0 → w≠0 →
  w = changeA v w • v + changeB x v w • radialCross x v ∧
  radialCross x w = (-changeB x v w) • v + changeA v w • radialCross x v ∧
  Matrix.det !![changeA v w, -changeB x v w; changeB x v w, changeA v w] = changeFactor x v w ∧
  0 < changeFactor x v w

/-- Literal ordered reading of the actual native velocity and sphere-cross lift. -/
def arcReadingDet (F : E2 →L[ℝ] E2) (γ : ℝ → CellBoundary 3) (t : ℝ) : ℝ :=
  normalDet (F (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) γ t 1)) (F (canonicalNativeNormal γ t))

/-- At the same sphere point, the native tangent inclusion fixes outward
orientation. Injectivity is the transverse normal reading, never a desired sign. -/
def nativeArcCoorientationTarget : Prop :=
  ∀ (γ η : ℝ → CellBoundary 3) (s t : ℝ) (F : E2 →L[ℝ] E2),
  ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) ∞ γ → ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) ∞ η →
  γ s = η t → Injective (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) γ s) →
  Injective (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) η t) → Injective F →
  let k := changeFactor (γ s).val (ambientVelocity γ s) (ambientVelocity η t)
  0 < k ∧ arcReadingDet F γ s ≠ 0 ∧ arcReadingDet F η t ≠ 0 ∧
  arcReadingDet F η t = k * arcReadingDet F γ s ∧
  integerSign (arcReadingDet F η t) = integerSign (arcReadingDet F γ s)

attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
variable {r q : ℝ} (O : Opens X)
  (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)
  (Q : Opens X) (S : NormalSphereProduct q ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q)
  (a : NormalBall r) (b : NormalBall q)

def actualNormalReading (u : CellBoundary 3) : E2 →L[ℝ] E2 :=
  (mfderiv (𝓡∂ 4) 𝓘(ℝ,E2) (ambientNormal Q S) (normalSlice O T a u)).comp
    (mfderiv 𝓘(ℝ,E2) (𝓡∂ 4) (normalSlice O T a) u)

/-- Actual SAME first sphere, second normal tube, and transverse intersection.
There is no global ambient orientation or prescribed successful index input. -/
def actualSphereCoorientationTarget : Prop :=
  ∀ (γ η : ℝ → CellBoundary 3) (s t : ℝ) (v : CellBoundary 3)
  (h : normalSlice O T a (γ s) = normalSlice Q S b v),
  MeetTransverseAt (normalSlice O T a) (normalSlice Q S b) (γ s) v h →
  ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) ∞ γ → ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) ∞ η →
  γ s = η t → Injective (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) γ s) →
  Injective (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) η t) →
  let F := actualNormalReading O T Q S a (γ s)
  let k := changeFactor (γ s).val (ambientVelocity γ s) (ambientVelocity η t)
  0 < k ∧ arcReadingDet F γ s ≠ 0 ∧ arcReadingDet F η t ≠ 0 ∧
  arcReadingDet F η t = k * arcReadingDet F γ s ∧
  integerSign (arcReadingDet F η t) = integerSign (arcReadingDet F γ s)
end Poincare4D.ActualSphereCoorientationIndex
