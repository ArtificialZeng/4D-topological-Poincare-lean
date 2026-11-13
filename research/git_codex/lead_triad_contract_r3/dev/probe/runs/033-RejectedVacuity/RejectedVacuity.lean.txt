import Instances
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.TriadContractR3.RejectedVacuity
open DifferentialGeometry.Topology CompactTriadInterface
variable {A B X L U : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace X]
  [TopologicalSpace L] [TopologicalSpace U] [ChartedSpace H X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) L]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U]

-- The derived coefficient map is absent from the constructor's fields.
def eraseBoundary (T : OneTriad A B X L U) : OneTriad A B X L U :=
  { T with boundary := 0 }

-- The derived characteristic trace cannot be erased independently.
def eraseTrace (T : OneTriad A B X L U) : OneTriad A B X L U :=
  { T with threeTrace := fun _ => ∅ }

-- An unrelated homology comparison changes the actual kernel and square.
def replaceHomology {F : Faces X} {D : Filtration (A := A) (B := B) F}
    (G K : Homology D) (C : Classes G) : Classes K := C

-- The predecessor equality is a new obligation, with a corner obstruction.
def identifyRegularAndCharacteristic {F : Faces X} {D : Filtration (A := A) (B := B) F}
    (R : Regular D) (j : Fin D.three) (q : Handle 3)
    (hf : q ∈ Foot 3) (hg : q ∈ FreeFace 3) :
    (R.middle (D.threeLayer.attach (j,⟨q,hf⟩))).val = D.threeLayer.cells (j,q) := by
  rfl
end Poincare4D.TriadContractR3.RejectedVacuity
