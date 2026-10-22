import SeamNullity

/-! Next original SAME-space producer, specification only. The original marked
cut is a different slope and is deliberately NOT claimed null here. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualCassonMarkedNullityNextSpec
open Set Metric Topology unitInterval Function
open DifferentialGeometry.Topology (loopCircle)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open FiniteOuterTorusTwist (phaseCoordinate)
open ThreeStageMeridian ThreeStageSmoothAtlas

/-- The ACTUAL original marked cut starts in the working footprint.
This is an interface preflight, not its null-homotopy. -/
def originalCutStartsInSeamTarget : Prop :=
  ∀ (T : LevelTree), CoreCassonTarget.NoTerminalVertices T →
    ∀ (v : Vertex T 1) (j : Fin (T.kinkCount 1 v)) (β : Circle),
      ∃ c : C(Circle, saSet T v),
        ∀ z, saVal T v (c z) = TorusNeighborhood.innerTorPoint T v j (z, β)

/-- The complete next geometric module: original INNER torus, original signed
child relation, SAME W and all angular markings. No successful homotopy input.
This is slope ±(-eps,1), not the original marked-cut slope (1,0). -/
def interiorChildLineNullityTarget : Prop :=
  ∀ (T : LevelTree), CoreCassonTarget.NoTerminalVertices T →
    ∀ (v : Vertex T 1) (j : Fin (T.kinkCount 1 v)) (α β : Circle) (k : ℤ),
      (k=1 ∨ k= -1) →
      ∃ H : C(I × loopCircle, saSet T v),
        (∀ θ, saVal T v (H (0, θ)) = TorusNeighborhood.innerTorPoint T v j
          (α * phaseCoordinate θ ^ (-epsZ (T.sign 1 v j) * k),
           β * phaseCoordinate θ ^ k)) ∧
        ∀ θ, H (1, θ) = H (1, 0)

#print axioms originalCutStartsInSeamTarget
#print axioms interiorChildLineNullityTarget
end Poincare4D.ActualCassonMarkedNullityNextSpec
