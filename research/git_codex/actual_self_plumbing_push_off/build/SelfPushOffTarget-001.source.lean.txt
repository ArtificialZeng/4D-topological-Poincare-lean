import OriginalSelfPhysicalMain

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualSelfPlumbingPushOff
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs ActualDoublePointPlumbing
open ActualOriginalIsolatedMixedPlumbing ActualOriginalClosedMixedPairs
open ActualOriginalInteriorSelfPlumbing ActualOriginalFiniteSelfPlumbing

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {f : ℂ → X} {S : Set ℂ} {x y : ℂ} {q : X}

def leftPush (P : IsolatedSelfPlumbing f S x y q) (delta u : ℂ) : X :=
  H0 P.localData.plumbing.normalForm (u,delta)

def rightPush (P : IsolatedSelfPlumbing f S x y q) (delta v : ℂ) : X :=
  H1 P.localData.plumbing.normalForm (v,delta)

def leftHits (P : IsolatedSelfPlumbing f S x y q) (delta : ℂ) : Set (ℂ × ℂ) :=
  {p | p.1∈closedBall (0:ℂ) P.localData.plumbing.radius ∧ p.2∈S ∧ f p.2=leftPush P delta p.1}

def rightHits (P : IsolatedSelfPlumbing f S x y q) (delta : ℂ) : Set (ℂ × ℂ) :=
  {p | p.1∈closedBall (0:ℂ) P.localData.plumbing.radius ∧ p.2∈S ∧ f p.2=rightPush P delta p.1}

/-- Real physical intersections against the ENTIRE original source.
No signed count, prescribed-boundary push-off or zero obstruction is claimed. -/
structure SelfPushOffCellData (P : IsolatedSelfPlumbing f S x y q) (delta : ℂ) where
  left_in : ∀ u∈closedBall (0:ℂ) P.localData.plumbing.radius,leftPush P delta u∈P.localData.neighborhood
  right_in : ∀ v∈closedBall (0:ℂ) P.localData.plumbing.radius,rightPush P delta v∈P.localData.neighborhood
  left_collision : ∀ u∈closedBall (0:ℂ) P.localData.plumbing.radius,∀ z∈S,
    f z=leftPush P delta u ↔ u=0 ∧ z=y+delta
  right_collision : ∀ v∈closedBall (0:ℂ) P.localData.plumbing.radius,∀ z∈S,
    f z=rightPush P delta v ↔ v=0 ∧ z=x+delta
  left_source : y+delta∈S
  right_source : x+delta∈S
  left_actual : leftPush P delta 0=f (y+delta)
  right_actual : rightPush P delta 0=f (x+delta)
  physical_distinct : leftPush P delta 0≠rightPush P delta 0
  left_source_pairs : leftHits P delta={(0,y+delta)}
  right_source_pairs : rightHits P delta={(0,x+delta)}
  left_count : (leftHits P delta).ncard=1
  right_count : (rightHits P delta).ncard=1

def selfPushOffCellTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (f : ℂ → X) (S : Set ℂ) (x y : ℂ) (q : X)
    (P : IsolatedSelfPlumbing f S x y q) (delta : ℂ),
    delta∈ball (0:ℂ) P.localData.plumbing.radius → delta≠0 → Nonempty (SelfPushOffCellData P delta)

end Poincare4D.ActualSelfPlumbingPushOff
#print axioms Poincare4D.ActualSelfPlumbingPushOff.selfPushOffCellTarget
