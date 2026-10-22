import OriginalOpenEdgeFinal

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualLowerWhitneyRepresentative
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts
open WholeWhitneyCollar ActualMatchedWhitneyCollar NormalTubeParallelTransversality
open OpenEqOnWhitneyCollar ActualOpenEdgeWhitney
attribute [local instance] TopologicalSpace.Opens.instChartedSpace
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
variable {r s : ℝ} (O : Opens X)
  (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ O)
  (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,𝓡∂ 4⟯ Q)
  (a : NormalBall r) (b : NormalBall s)

/-- Actual native tangent vector on the SAME original parallel sphere. -/
def lowerNativeLift (γ : ℝ → CellBoundary 3)
    (ν : (t : ℝ) → TangentSpace 𝓘(ℝ,E2) (γ t)) (t : ℝ) :
    TangentSpace (𝓡∂ 4) (normalSlice O T a (γ t)) :=
  (mfderiv 𝓘(ℝ,E2) (𝓡∂ 4) (normalSlice O T a) (γ t)) (ν t)

/-- The standard positively oriented three-dimensional cross product,
with its literal coordinate formula. No extra dependency build is needed. -/
def canonicalSphereCross (x v : E3) : E3 :=
  WithLp.toLp 2 ![x 1 * v 2 - x 2 * v 1,
    x 2 * v 0 - x 0 * v 2,x 0 * v 1 - x 1 * v 0]

/-- Canonical sphere-orientation prescription, expressed in the actual
ambient E3 inclusion. This is an OUTPUT condition, not a successful frame
or arbitrary coordinate-quarter-turn input. -/
def CanonicalSourceNormal (γ : ℝ → CellBoundary 3)
    (ν : (t : ℝ) → TangentSpace 𝓘(ℝ,E2) (γ t)) : Prop :=
  ∀ t, (mfderiv 𝓘(ℝ,E2) 𝓘(ℝ,E3) (Subtype.val : CellBoundary 3 → E3) (γ t)) (ν t) =
    canonicalSphereCross (γ t).val
      (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E3) (fun q : ℝ => (γ q).val) t 1)

/-- RAW original geometry, preserving the SAME γ selected by E.F and SAME
actual whole collar W. The canonical nonzero lower representative and its
true native total-space continuity are outputs. No desired normal vector,
transverse field, free frame or corner/sign/gluing success is assumed. -/
def actualLowerWhitneyRepresentativeTarget : Prop :=
  ∀ (A : TubeArcData O T Q S a b) (γL γR : ℝ → CellBoundary 3)
    (E : OpenTwoMatchedEdges O T Q S a b A γL γR)
    (W : OpenWholeCollar O T Q S a b E),
    ∃ ν : (t : ℝ) → TangentSpace 𝓘(ℝ,E2) (γL t),
      Continuous (fun t : ℝ => (⟨γL t,ν t⟩ : TangentBundle 𝓘(ℝ,E2) (CellBoundary 3))) ∧
      CanonicalSourceNormal γL ν ∧
      (∀ t ∈ Icc (0:ℝ) 1,
        ν t ∉ ℝ ∙ (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) γL t 1)) ∧
      Continuous (fun t : ℝ =>
        (⟨normalSlice O T a (γL t),lowerNativeLift O T a γL ν t⟩ : TangentBundle (𝓡∂ 4) X)) ∧
      ∀ t ∈ Ioo (0:ℝ) 1,
        (Submodule.Quotient.mk
          (tangentSpaceCast (𝓡∂ 4) (normalSlice O T a (γL t)) (W.collar.map (diam t))
            (lowerNativeLift O T a γL ν t)) :
          TangentSpace (𝓡∂ 4) (W.collar.map (diam t)) ⧸
            (mfderiv planeModel (𝓡∂ 4) W.collar.map (diam t)).range) ≠ 0

end Poincare4D.ActualLowerWhitneyRepresentative
#print axioms Poincare4D.ActualLowerWhitneyRepresentative.actualLowerWhitneyRepresentativeTarget
