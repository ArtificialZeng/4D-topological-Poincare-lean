import SameGPushOffMain
import PlumbingCollisionMain

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualSameGGlobalPushOff
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs ActualDoublePointPlumbing
open ActualGlobalPlumbingCompatibility ActualFinitePlumbingRooms OriginalRawGenericWhitneyFilling
open ActualSameGPushOffCells ActualPlumbingCollisionClassification

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {cap : ℂ → X} {S : Set ℂ} {P : IsolatedDoublePointPacket cap S}

/-- Actual ordered original-source pairs (unperturbed source, pushed source). -/
def indexedSourcePair (G : CompatiblePlumbingData cap S P) (delta : ℂ)
    (a : P.representatives × Bool) : ℂ × ℂ :=
  if a.2 then (rightSource G a.1 delta,a.1.val.val.2+rightOffset G a.1 delta)
  else (leftSource G a.1 delta,a.1.val.val.1+leftOffset G a.1 delta)

def globalSourceHits (G : CompatiblePlumbingData cap S P) (delta : ℂ) : Set (ℂ × ℂ) :=
  {p | p.1∈S ∧ p.2∈S ∧ cap p.1=G.H (p.2,delta)}

def globalPhysicalHits (G : CompatiblePlumbingData cap S P) (delta : ℂ) : Set X :=
  cap '' (Prod.fst '' globalSourceHits G delta)

/-- ALL entire-source intersections, not merely a union of selected local
intersections. No successful exclusion, injection or count is an input. -/
structure SameGGlobalPushOffData (G : CompatiblePlumbingData cap S P) where
  cells : SameGPushOffCellsData G
  epsilon : ℝ
  epsilon_pos : 0 < epsilon
  epsilon_lt_cells : epsilon < cells.epsilon
  epsilon_lt_rho : epsilon < G.rho
  global_collision : ∀ delta,delta∈ball (0:ℂ) epsilon → delta≠0 →
    ∀ u∈S,∀ z∈S,cap z=G.H (u,delta) ↔
      ∃ i : P.representatives,
        (u=i.val.val.1+leftOffset G i delta ∧ z=leftSource G i delta) ∨
        (u=i.val.val.2+rightOffset G i delta ∧ z=rightSource G i delta)
  source_pairs : ∀ delta,delta∈ball (0:ℂ) epsilon → delta≠0 →
    globalSourceHits G delta=range (indexedSourcePair G delta)
  source_pairs_injective : ∀ delta,delta∈ball (0:ℂ) epsilon → delta≠0 →
    Injective (indexedSourcePair G delta)
  physical_exact : ∀ delta,delta∈ball (0:ℂ) epsilon → delta≠0 →
    globalPhysicalHits G delta=⋃ i : P.representatives,physicalPoints G i delta
  source_finite : ∀ delta,delta∈ball (0:ℂ) epsilon → delta≠0 → (globalSourceHits G delta).Finite
  physical_finite : ∀ delta,delta∈ball (0:ℂ) epsilon → delta≠0 → (globalPhysicalHits G delta).Finite
  source_count : ∀ delta,delta∈ball (0:ℂ) epsilon → delta≠0 →
    (globalSourceHits G delta).ncard=2*Nat.card P.representatives
  physical_count : ∀ delta,delta∈ball (0:ℂ) epsilon → delta≠0 →
    (globalPhysicalHits G delta).ncard=2*Nat.card P.representatives

def sameGGlobalPushOffTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap : ℂ → X) (S : Set ℂ),IsCompact S →
    ∀ (P : IsolatedDoublePointPacket cap S) (G : CompatiblePlumbingData cap S P),
      Nonempty (SameGGlobalPushOffData G)

end Poincare4D.ActualSameGGlobalPushOff
#print axioms Poincare4D.ActualSameGGlobalPushOff.sameGGlobalPushOffTarget
