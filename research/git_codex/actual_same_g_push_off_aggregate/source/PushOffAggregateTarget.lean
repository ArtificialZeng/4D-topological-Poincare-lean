import SameGPushOffMain

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualSameGPushOffAggregate
open Set Function Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling ActualSameGPushOffCells

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {cap : ℂ → X} {S : Set ℂ} {P : IsolatedDoublePointPacket cap S}

def physicalUnion (G : CompatiblePlumbingData cap S P) (delta : ℂ) : Set X :=
  ⋃ i : P.representatives,physicalPoints G i delta

def physicalIndex (G : CompatiblePlumbingData cap S P) (delta : ℂ)
    (p : P.representatives × Bool) : X :=
  if p.2 then rightPoint G p.1 delta else leftPoint G p.1 delta

/-- Literal physical X points, indexed by the SAME representative and side.
The count comes from geometric injectivity, not from two source orders. -/
structure PhysicalPushAggregate (G : CompatiblePlumbingData cap S P) (delta : ℂ) where
  index_injective : Injective (physicalIndex G delta)
  range_eq_union : range (physicalIndex G delta)=physicalUnion G delta
  finite : (physicalUnion G delta).Finite
  count : (physicalUnion G delta).ncard=2*Nat.card P.representatives

def pushOffAggregateFromCellsTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap : ℂ → X) (S : Set ℂ) (P : IsolatedDoublePointPacket cap S)
    (G : CompatiblePlumbingData cap S P) (D : SameGPushOffCellsData G) (delta : ℂ),
    delta∈ball (0:ℂ) D.epsilon → delta≠0 → Nonempty (PhysicalPushAggregate G delta)

/-- The actual cells producer supplies D once for the SAME G. No successful
injection, count, nonempty index or cells premise remains in this target. -/
def pushOffAggregateActualTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap : ℂ → X) (S : Set ℂ) (P : IsolatedDoublePointPacket cap S)
    (G : CompatiblePlumbingData cap S P),
    ∃ D : SameGPushOffCellsData G,∀ (delta : ℂ),delta∈ball (0:ℂ) D.epsilon →
      delta≠0 → Nonempty (PhysicalPushAggregate G delta)

end Poincare4D.ActualSameGPushOffAggregate
#print axioms Poincare4D.ActualSameGPushOffAggregate.pushOffAggregateFromCellsTarget
#print axioms Poincare4D.ActualSameGPushOffAggregate.pushOffAggregateActualTarget
