import InteriorLine

/-! Exact remaining SAME-footprint geometric obligations only. Neither
nullity nor detector existence is asserted by this file. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualSameSeamMeridianNextSpec
open Set Metric Topology unitInterval Function
open DifferentialGeometry.Topology (loopCircle)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open FiniteOuterTorusTwist (phaseCoordinate)
open ThreeStageMeridian ThreeStageSmoothAtlas
open ActualCassonMarkedNullityNextSpec

/-- The actual missing second coordinate meridian contraction in the SAME
original W. No depth-zero route, successful homotopy or simple connectivity premise. -/
def sameSeamWMeridianNullityTarget : Prop :=
  ∀ (T : LevelTree), CoreCassonTarget.NoTerminalVertices T →
    ∀ (v : Vertex T 1) (j : Fin (T.kinkCount 1 v)) (α : Circle),
      ∃ H : C(I × Circle,saSet T v),
        (∀ z,saVal T v (H (0,z))=TorusNeighborhood.innerTorPoint T v j (α,z)) ∧
        ∀ z,H (1,z)=H (1,1)

/-- Potential concrete NONTRIVIALITY producer. A genuine map from the SAME
footprint, with literal torus values. If proved it detects the residual meridian
and rules out the target above; existence itself is currently UNPROVED. -/
def sameSeamMeridianDetectorTarget : Prop :=
  ∀ (T : LevelTree), CoreCassonTarget.NoTerminalVertices T →
    ∀ (v : Vertex T 1) (j : Fin (T.kinkCount 1 v)),
      ∃ f : C(saSet T v,Circle),∀ α β : Circle,
        f (torAt T v j 1 (α,β))=α ^ epsZ (T.sign 1 v j)*β

/-- Elementary slope compatibility of the proposed detector. This is only a
coefficient identity, not existence of the global detector or a null-homotopy. -/
theorem detector_child_slope_exponent (negative : Bool) (k : ℤ) :
    epsZ negative * (-epsZ negative*k)+k=0 := by
  cases negative <;> simp [epsZ]

#print axioms sameSeamWMeridianNullityTarget
#print axioms sameSeamMeridianDetectorTarget
#print axioms detector_child_slope_exponent
end Poincare4D.ActualSameSeamMeridianNextSpec
