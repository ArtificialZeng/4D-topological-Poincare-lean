import IncomingJunctionParentTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalIncomingOrientation
open Set
open scoped ContDiff
open ThreeStageSmoothAtlas
open GlobalSelfPlumbing (Ambient)

/-- A physical chart transition with its actual source equation and positive real determinant. -/
def positiveCompatOn {S₁ S₂ : Set Ambient} {X : Type*} (f : S₁ → X) (g : S₂ → X) : Prop :=
  ∃ τ : Ambient → Ambient,
    ContDiffOn ℝ ∞ τ {p | ∃ hp : p ∈ S₁, f ⟨p,hp⟩ ∈ range g} ∧
    (∀ (p : S₁) (q : S₂), f p = g q → (q : Ambient) = τ p) ∧
    ∀ p ∈ {p | ∃ hp : p ∈ S₁, f ⟨p,hp⟩ ∈ range g},
      0 < LinearMap.det (fderiv ℝ τ p).toLinearMap

/-- Both actual incoming junction/outside-seam physical transitions, including the depth-zero overlap. -/
def incomingJunctionSeamPositiveCompatibilityTarget : Prop :=
  ∀ (T : FiniteBranchingPlumbingTower.LevelTree)
    (v : FiniteBranchingPlumbingTower.Vertex T 1) (j : Bool),
    positiveCompatOn (Incoming.jChart T v j) (Incoming.seamChart T v) ∧
    positiveCompatOn (Incoming.seamChart T v) (Incoming.jChart T v j)

end Poincare4D.ActualOriginalIncomingOrientation
#print axioms Poincare4D.ActualOriginalIncomingOrientation.positiveCompatOn
#print axioms Poincare4D.ActualOriginalIncomingOrientation.incomingJunctionSeamPositiveCompatibilityTarget
