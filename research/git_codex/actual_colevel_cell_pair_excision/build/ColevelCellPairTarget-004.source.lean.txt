import OriginalNativeReadZeroMain

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualColevelCellPairExcision
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism ProperJointHandles AllStrataCommonCut
attribute [local instance] CappedBoundary.cappedChartedSpace
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {u v c ε : ℝ}
  {N : Set (CappedCylinder (U:Set P))} {F : JointFamily U g f₀ f₁ u v N}

/-- The actual negative attaching face of any interior, bottom or top cell. -/
def cellFace (F : JointFamily U g f₀ f₁ u v N) (c : ℝ) (j : Index F c) :
    Set (cellSpace F c j) := {q | onFace F c j q}

/-- Literal cell summand inclusion into the SAME finite adjunction. -/
def cellIntoAdjunction (T : CutFamily F c ε) (j : Index F c) :
    C(cellSpace F c j,T.adjunction) :=
  ⟨fun q => T.cellCopy ⟨j,q⟩,
    (continuous_adjunctionCell T.inclusion T.attaching).comp continuous_sigmaMk⟩

/-- The complete actual attaching face lands in the original lower copy. -/
theorem cellIntoAdjunction_maps (T : CutFamily F c ε) (j : Index F c) :
    MapsTo (cellIntoAdjunction T j) (cellFace F c j) (range T.lowerCopy) := by
  intro q hq
  refine ⟨T.attaching ⟨⟨j,q⟩,hq⟩,?_⟩
  exact (adjunction_coherence T.inclusion T.attaching ⟨⟨j,q⟩,hq⟩).symm

/-- Genuine finite sum of actual pair maps over ALL three strata.
The empty index family is permitted. No isomorphism is selected by its output. -/
def colevelCellSum (T : CutFamily F c ε) :
    (∀j : Index F c,integralRelativeHomology 2 (cellFace F c j)) →ₗ[ℤ]
      integralRelativeHomology 2 (range T.lowerCopy) := by
  letI := indexFintype F c
  let f : (∀j : Index F c,integralRelativeHomology 2 (cellFace F c j)) →+
      integralRelativeHomology 2 (range T.lowerCopy) := {
    toFun := fun x => ∑j, integralRelativeHomologyMap 2
      (cellIntoAdjunction T j) (cellIntoAdjunction_maps T j) (x j)
    map_zero' := by simp
    map_add' := by
      intro x y
      simp only [Pi.add_apply,map_add,Finset.sum_add_distrib] }
  exact { f with map_smul' := fun n x => map_intCast_smul f ℤ ℤ n x }

/-- Actual finite relative cell inclusion-sum isomorphism. No collar, excision,
open-lower, successful basis or local-degree conclusion is an input. -/
def colevelCellSumTarget : Prop :=
  ∀ (P : Type) [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    (U : Opens P) (g : CappedCylinder (U:Set P) → ℝ)
    (f₀ : P → ℝ) (f₁ : U → ℝ) (u v c ε : ℝ)
    (N : Set (CappedCylinder (U:Set P)))
    (F : JointFamily U g f₀ f₁ u v N)
    (T : CutFamily F c ε) (_hg : Continuous g),
      Function.Bijective (colevelCellSum T)

#print axioms cellIntoAdjunction
#print axioms cellIntoAdjunction_maps
#print axioms colevelCellSum
#print axioms colevelCellSumTarget
end Poincare4D.ActualColevelCellPairExcision
