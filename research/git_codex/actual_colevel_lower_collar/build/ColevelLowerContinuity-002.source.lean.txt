import ColevelCollarParameters

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualColevelLowerCollar
open DifferentialGeometry.Topology
open ProperCobordism ProperJointHandles AllStrataCommonCut CommonEndCutProducer
open ActualAllStrataCellFaceCollar
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {u v c ε : ℝ} {N : Set (CappedCylinder (U:Set P))}
  {F : JointFamily U g f₀ f₁ u v N}

def cellParameterStep (T : CutFamily F c ε) :
    unitInterval × ((j : Index F c) × cellCollar F c j) → lowerNeighborhood T :=
  fun p => cellNeighborhoodPoint T p.2.1 (actualCellCollarHomotopy F c p.2.1 (p.1,p.2.2))

theorem continuous_cellParameterStep (T : CutFamily F c ε) : Continuous (cellParameterStep T) := by
  let E : unitInterval × ((j : Index F c) × cellCollar F c j) ≃ₜ
      ((j : Index F c) × (cellCollar F c j × unitInterval)) :=
    (Homeomorph.prodComm _ _).trans Homeomorph.sigmaProdDistrib
  have hc : Continuous (fun p : (j : Index F c) × (cellCollar F c j × unitInterval) =>
      cellNeighborhoodPoint T p.1 (actualCellCollarHomotopy F c p.1 (p.2.2,p.2.1))) :=
    continuous_sigma (fun j => (continuous_cellNeighborhoodPoint T j).comp
      ((actualCellCollarHomotopy F c j).continuous.comp continuous_swap))
  exact hc.comp E.continuous

def parameterStep (T : CutFamily F c ε) : unitInterval × CollarParameters T → lowerNeighborhood T :=
  fun p => match p.2 with
    | .inl q => cellParameterStep T (p.1,q)
    | .inr x => lowerNeighborhoodPoint T x

theorem continuous_parameterStep (T : CutFamily F c ε) : Continuous (parameterStep T) := by
  have hl : Continuous (fun p : unitInterval × T.lowerSet => lowerNeighborhoodPoint T p.2) :=
    (continuous_lowerNeighborhoodPoint T).comp continuous_snd
  have hc := (continuous_cellParameterStep T).sumElim hl
  have hh := hc.comp (Homeomorph.prodSumDistrib (X := unitInterval)
    (Y := ((j : Index F c) × cellCollar F c j)) (Z := T.lowerSet)).continuous
  convert hh using 1
  funext p
  rcases p with ⟨t,(q|x)⟩ <;> rfl

/-- True PARAMETER quotient descent on the OPEN restriction. Locally compact
unitInterval is used by the actual continuous_lift_prod_right theorem. -/
theorem continuous_lowerHomotopyFunction (T : CutFamily F c ε) :
    Continuous (lowerHomotopyFunction T) := by
  apply (parameterProjection_isQuotientMap T).continuous_lift_prod_right
  have he : (fun p : unitInterval × CollarParameters T =>
      lowerHomotopyFunction T (p.1,parameterProjection T p.2))=parameterStep T := by
    funext p
    rcases p with ⟨t,(⟨j,q⟩|x)⟩
    · apply Subtype.ext
      exact adjunctionStep_cell T t j q
    · apply Subtype.ext
      exact adjunctionStep_lower T t x
  rw [he]
  exact continuous_parameterStep T

/-- Actual global continuous homotopy on the SAME full lower+collars set. -/
def actualLowerCollarHomotopy (T : CutFamily F c ε) :
    C(unitInterval × lowerNeighborhood T,lowerNeighborhood T) :=
  ⟨lowerHomotopyFunction T,continuous_lowerHomotopyFunction T⟩

#print axioms continuous_cellParameterStep
#print axioms continuous_lowerHomotopyFunction
#print axioms actualLowerCollarHomotopy
end Poincare4D.ActualColevelLowerCollar
