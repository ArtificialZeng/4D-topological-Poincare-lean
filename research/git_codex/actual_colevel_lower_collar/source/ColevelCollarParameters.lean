import ColevelLowerStep
import Mathlib.Topology.CompactOpen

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

abbrev CollarParameters (T : CutFamily F c ε) :=
  ((j : Index F c) × cellCollar F c j) ⊕ T.lowerSet

abbrev collarPreimage (T : CutFamily F c ε) :=
  (adjunctionMk T.inclusion T.attaching) ⁻¹' lowerNeighborhood T

def parameterToSum (T : CutFamily F c ε) : CollarParameters T → T.cells ⊕ T.lowerSet :=
  Sum.elim (fun q => .inl ⟨q.1,q.2.val⟩) Sum.inr

theorem parameterToSum_mem (T : CutFamily F c ε) (p : CollarParameters T) :
    parameterToSum T p∈collarPreimage T := by
  rcases p with ⟨j,q⟩|x
  · exact q.property
  · change (1:ℝ)/2<1
    norm_num

theorem continuous_parameterToSum (T : CutFamily F c ε) : Continuous (parameterToSum T) := by
  apply continuous_sum_dom.2
  constructor
  · change Continuous (fun q : (j : Index F c) × cellCollar F c j =>
      (Sum.inl (⟨q.1,q.2.val⟩ : T.cells) : T.cells ⊕ T.lowerSet))
    apply continuous_sigma
    intro j
    have hc : Continuous (fun q : cellCollar F c j => (⟨j,q.val⟩ : T.cells)) :=
      (continuous_sigmaMk : Continuous (fun q : cellSpace F c j => (⟨j,q⟩ : T.cells))).comp
        continuous_subtype_val
    exact continuous_inl.comp hc
  · exact continuous_inr

/-- Open subtype inclusions and actual sigma/sum topology, not a supplied
homeomorphism or a false claim that the closed cells are open. -/
theorem isOpenMap_parameterToSum (T : CutFamily F c ε) : IsOpenMap (parameterToSum T) := by
  apply isOpenMap_sum.2
  constructor
  · apply isOpenMap_sigma.2
    intro j
    exact isOpenMap_inl.comp (isOpenMap_sigmaMk.comp
      (isOpen_lt continuous_const (continuous_cellRadius F c j)).isOpenMap_subtype_val)
  · exact isOpenMap_inr

def collarParameterEquiv (T : CutFamily F c ε) : CollarParameters T ≃ collarPreimage T where
  toFun p := ⟨parameterToSum T p,parameterToSum_mem T p⟩
  invFun := by
    rintro ⟨q|x,h⟩
    · exact .inl ⟨q.1,⟨q.2,h⟩⟩
    · exact .inr x
  left_inv := by rintro (⟨j,q⟩|x) <;> rfl
  right_inv := by rintro ⟨q|x,h⟩ <;> rfl

def collarParameterHomeomorph (T : CutFamily F c ε) : CollarParameters T ≃ₜ collarPreimage T :=
  (collarParameterEquiv T).toHomeomorphOfContinuousOpen
    ((continuous_parameterToSum T).subtype_mk (parameterToSum_mem T))
    ((isOpenMap_parameterToSum T).subtype_mk (parameterToSum_mem T))

def restrictedAdjunctionQuotient (T : CutFamily F c ε) : collarPreimage T → lowerNeighborhood T :=
  (lowerNeighborhood T).restrictPreimage (adjunctionMk T.inclusion T.attaching)

theorem restrictedAdjunctionQuotient_isQuotientMap (T : CutFamily F c ε) :
    IsQuotientMap (restrictedAdjunctionQuotient T) := by
  have hq : IsQuotientMap (adjunctionMk T.inclusion T.attaching) := isQuotientMap_quot_mk
  exact hq.restrictPreimage_isOpen (lowerNeighborhood_isOpen T)

/-- The actual restricted quotient presented by ALL local open collars and
the complete original lower; empty index families need no exception. -/
def parameterProjection (T : CutFamily F c ε) : CollarParameters T → lowerNeighborhood T :=
  restrictedAdjunctionQuotient T ∘ collarParameterHomeomorph T

theorem parameterProjection_isQuotientMap (T : CutFamily F c ε) :
    IsQuotientMap (parameterProjection T) :=
  (restrictedAdjunctionQuotient_isQuotientMap T).comp (collarParameterHomeomorph T).isQuotientMap

theorem parameterProjection_cell (T : CutFamily F c ε) (j : Index F c) (q : cellCollar F c j) :
    parameterProjection T (.inl ⟨j,q⟩)=cellNeighborhoodPoint T j q := rfl

theorem parameterProjection_lower (T : CutFamily F c ε) (x : T.lowerSet) :
    parameterProjection T (.inr x)=lowerNeighborhoodPoint T x := rfl

#print axioms collarParameterHomeomorph
#print axioms parameterProjection_isQuotientMap
end Poincare4D.ActualColevelLowerCollar
