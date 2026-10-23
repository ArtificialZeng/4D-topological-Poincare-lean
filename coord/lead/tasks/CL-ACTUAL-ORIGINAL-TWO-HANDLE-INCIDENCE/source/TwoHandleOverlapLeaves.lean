import OriginalTwoHandleOverlapTarget
import CrossingFreeFace

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.ActualOriginalTwoHandleOverlapNext
open ProperCobordism NativeComparisonTransport NativeSuspensionFlow NativeJointSuspension
open ProperJointHandles AllStrataCommonCut ActualJointRoundingContract ActualJointGlobalRegularFamily
open ControlledAllStrataAttachment RelativeMarkedTrace
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- UNPROVED precise inverse direction at the actual suspension endpoint.
This is not a requested success premise of the final original target. -/
def suspensionEndpointLevelIffTarget : Prop :=
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
    {U : Opens P} {H : CappedCylinder (U:Set P) × ℝ → ℝ} {ε : ℝ}
    (S : GeneralComparisonSuspension U H ε) (x : CappedCylinder (U:Set P)),
    H (S.endpointHomeomorph x,1) = 0 ↔ H (x,0) = 0

/-- UNPROVED exact level test for the actual original cut cell through the
already defined all-strata pasting map. Reverse the explicit comparison-cell,
cone-rounding, and native-coordinate computations; do not assume this test. -/
def cutCellInitialLevelIffTarget : Prop :=
  ∀ {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ} {f₀ : P → ℝ} {f₁ : U → ℝ}
    {u v c η : ℝ} {N : Set (CappedCylinder (U:Set P))}
    {F : JointFamily U g f₀ f₁ u v N} (A : JointRoundings F c η)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (q : cellSpace F c (.inl p)),
    normalizedFamily A ((controlledAllStrataPastingHomeomorph A
      ⟨A.cut.allCellMap ⟨.inl p,q⟩,Or.inr ⟨⟨.inl p,q⟩,rfl⟩⟩).val,0) = 0 ↔
        q ∈ cutFreeFace F c p

end Poincare4D.ActualOriginalTwoHandleOverlapNext
