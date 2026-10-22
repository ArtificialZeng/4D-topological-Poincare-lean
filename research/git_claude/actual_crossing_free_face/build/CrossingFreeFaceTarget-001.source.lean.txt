import RelativeMarkedFaceTarget

/-!
# CL-ACTUAL-CROSSING-FREE-FACE frozen target

Contract `1286bddc9`. This attacks L2c-i, `CrossingFreeFaceLevel`, frozen at `8db01e054` in
`actual_relative_marked_trace` and unchanged here. It is to be proved for the ACTUAL crossing
`e = e0 ∘ controlledAllStrataPastingHomeomorph A`, with `(e0 y).val = E y.val` and `E = S.endpointHomeomorph`, as
produced from ORIGINAL data by `exists_actual_joint_upper_transport_fixing_deep`. The suspension `S` is retained, and
all the old producer laws of `exists_actual_relative_all_cell_attachment` are restated. `η` is the SAME choice as in
the preceding raw producer, `(handleRadius D₂)²`.

The target claims two facts for every interior critical point `p` and every `q` in the cut free face `‖q.2‖ = 1`,
rim and corners included:
- the actual `P` value lies on the rounded initial level, `normalizedFamily A (P (cellMap q), 0) = 0`;
- the outgoing level holds: `g (e (cellMap q)) = c + b/4`, and likewise `g (a (cellCopy q)) = c + b/4`.

No invariance of domain, desired face equality, trace or normal-correction certificate is an input. This is NOT the
normal-coordinate correction L2c-ii, M3, Whitney/DET or the original theorem.
-/

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.CrossingFreeFace
open ProperCobordism NativeComparisonTransport CountableMorseSupplier
open ProperJointHandles AllStrataCommonCut ActualJointRoundingContract HCAllStrataCriticalValueContract
open ControlledAllStrataAttachment ActualJointGlobalRegularFamily NativeJointSuspension
open ProperMorseHandleAttachment ProperMorseHandleCharts DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ActualSmoothMorseNormalProducts RelativeMarkedTrace

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ} {u v : ℝ}
  {N : Set (CappedCylinder (U:Set P))}

/-- L2c-i for the ACTUAL crossing. From ORIGINAL data, with the SAME `η = r(D₂)²` as the preceding raw producer
(`relativeMarkedTraceTarget`, `855cd1050`), the actual original-data producer gives `ρ, A`, the suspension `S`, `E`,
`e = e0 ∘ P` and `a`, with all of their old laws. Then:
* `P` sends EVERY point of every interior cut free face `‖q.2‖ = 1` into the actual rounded initial level
  `normalizedFamily A (·, 0) = 0`;
* `e` sends it into the outgoing level `g = c + b/4`, i.e. `CrossingFreeFaceLevel` holds. -/
def crossingFreeFaceTarget : Prop :=
  ∀ (A₀ : OriginalMorseData U g f₀ f₁) (F : JointFamily U g f₀ f₁ u v N)
    (_ : RegularEndpoints (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) (u:=u) (v:=v))
    (c : ℝ) (_ : c ∈ allCriticalValues F) {c' : ℝ} (D₂ : MorseChart 5 2 two_le_five c' fiveModel g),
  ∃ (ρ : ℝ) (A : JointRoundings F c ρ) (S : GeneralComparisonSuspension U (normalizedFamily A) (A.b/200))
    (E : CappedCylinder (U:Set P) ≃ₜ CappedCylinder (U:Set P))
    (e : (A.cut.lowerSet ∪ range A.cut.allCellMap : Set (CappedCylinder (U:Set P))) ≃ₜ
      ({x : CappedCylinder (U:Set P) | g x ≤ c+A.b/4} : Set _))
    (a : A.cut.adjunction ≃ₜ ({x : CappedCylinder (U:Set P) | g x ≤ c+A.b/4} : Set _)),
    0 < ρ ∧ ρ ≤ (handleRadius D₂)^2 ∧ E = S.endpointHomeomorph ∧
    (∀ x, (e x).val = E (controlledAllStrataPastingHomeomorph A x).val) ∧
    (∀ x, g x.val ≤ c - A.b → (e x).val = x.val) ∧
    (∀ y, g y.val ≤ c - A.b → (e.symm y).val = y.val) ∧
    (∀ x, ((e x).val ∈ range (bottom (U:Set P)) ↔ x.val ∈ range (bottom (U:Set P))) ∧
      ((e x).val ∈ range (top (U:Set P)) ↔ x.val ∈ range (top (U:Set P)))) ∧
    (∀ y, ((e.symm y).val ∈ range (bottom (U:Set P)) ↔ y.val ∈ range (bottom (U:Set P))) ∧
      ((e.symm y).val ∈ range (top (U:Set P)) ↔ y.val ∈ range (top (U:Set P)))) ∧
    (∀ x, g x ≤ c - A.b → E x = x ∧ E.symm x = x) ∧
    (∀ z, (a z).val = (e (A.cut.unionHomeomorph A₀.smooth.continuous z)).val) ∧
    (∀ x : A.cut.lowerSet, (a (A.cut.lowerCopy x)).val = (e ⟨x.val, Or.inl x.property⟩).val) ∧
    (∀ x : A.cut.lowerSet, g x.val ≤ c - A.b → (a (A.cut.lowerCopy x)).val = x.val) ∧
    (∀ q : A.cut.cells, (a (A.cut.cellCopy q)).val = (e ⟨A.cut.allCellMap q, Or.inr ⟨q, rfl⟩⟩).val) ∧
    (∀ (p : InteriorAt (g:=g) (u:=u) (v:=v) c), ∀ q ∈ cutFreeFace F c p,
      normalizedFamily A ((controlledAllStrataPastingHomeomorph A
        ⟨A.cut.allCellMap ⟨.inl p, q⟩, Or.inr ⟨⟨.inl p, q⟩, rfl⟩⟩).val, 0) = 0) ∧
    (∀ p : InteriorAt (g:=g) (u:=u) (v:=v) c, CrossingFreeFaceLevel F c ρ A e p) ∧
    (∀ (p : InteriorAt (g:=g) (u:=u) (v:=v) c), ∀ q ∈ cutFreeFace F c p,
      g (a (A.cut.cellCopy ⟨.inl p, q⟩)).val = c + A.b/4)

end Poincare4D.CrossingFreeFace

#print Poincare4D.CrossingFreeFace.crossingFreeFaceTarget
