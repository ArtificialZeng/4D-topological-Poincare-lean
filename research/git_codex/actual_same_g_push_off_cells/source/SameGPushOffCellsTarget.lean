import GlobalPlumbingTarget
import FiniteRoomRadius

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualSameGPushOffCells
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs ActualDoublePointPlumbing
open ActualGlobalPlumbingCompatibility ActualFinitePlumbingRooms OriginalRawGenericWhitneyFilling

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {cap : ℂ → X} {S : Set ℂ} {P : IsolatedDoublePointPacket cap S}

def leftPush (G : CompatiblePlumbingData cap S P) (i : P.representatives) (delta u : ℂ) : X :=
  G.H (i.val.val.1+u,delta)
def rightPush (G : CompatiblePlumbingData cap S P) (i : P.representatives) (delta v : ℂ) : X :=
  G.H (i.val.val.2+v,delta)
def leftOffset (G : CompatiblePlumbingData cap S P) (i : P.representatives) (delta : ℂ) : ℂ :=
  -(G.jets.left i).change.A delta
def rightOffset (G : CompatiblePlumbingData cap S P) (i : P.representatives) (delta : ℂ) : ℂ :=
  -(G.jets.right i).change.A delta
def leftSource (G : CompatiblePlumbingData cap S P) (i : P.representatives) (delta : ℂ) : ℂ :=
  i.val.val.2+(G.jets.left i).change.B delta
def rightSource (G : CompatiblePlumbingData cap S P) (i : P.representatives) (delta : ℂ) : ℂ :=
  i.val.val.1+(G.jets.right i).change.B delta
def leftPoint (G : CompatiblePlumbingData cap S P) (i : P.representatives) (delta : ℂ) : X :=
  leftPush G i delta (leftOffset G i delta)
def rightPoint (G : CompatiblePlumbingData cap S P) (i : P.representatives) (delta : ℂ) : X :=
  rightPush G i delta (rightOffset G i delta)
def leftHits (G : CompatiblePlumbingData cap S P) (s : ℝ) (i : P.representatives)
    (delta : ℂ) : Set (ℂ × ℂ) :=
  {p | p.1∈S ∧ p.2∈closedBall (0:ℂ) s ∧ cap p.1=leftPush G i delta p.2}
def rightHits (G : CompatiblePlumbingData cap S P) (s : ℝ) (i : P.representatives)
    (delta : ℂ) : Set (ℂ × ℂ) :=
  {p | p.1∈S ∧ p.2∈closedBall (0:ℂ) s ∧ cap p.1=rightPush G i delta p.2}
def physicalPoints (G : CompatiblePlumbingData cap S P) (i : P.representatives)
    (delta : ℂ) : Set X := {leftPoint G i delta,rightPoint G i delta}

/-- Actual current G push-off geometry against the ENTIRE original S. All
radii and collision formulae are outputs; the SAME P rooms and labels remain. -/
structure SameGPushOffCellsData (G : CompatiblePlumbingData cap S P) where
  s : ℝ
  epsilon : ℝ
  s_pos : 0<s
  s_lt_delta : s<G.delta
  s_lt_room : s<G.jets.rooms.radius
  epsilon_pos : 0<epsilon
  epsilon_lt_rho : epsilon<G.rho
  left_offset_small : ∀ i delta,delta∈ball (0:ℂ) epsilon → leftOffset G i delta∈ball (0:ℂ) s
  right_offset_small : ∀ i delta,delta∈ball (0:ℂ) epsilon → rightOffset G i delta∈ball (0:ℂ) s
  left_opposite_small : ∀ i delta,delta∈ball (0:ℂ) epsilon →
    (G.jets.left i).change.B delta∈ball (0:ℂ) G.delta
  right_opposite_small : ∀ i delta,delta∈ball (0:ℂ) epsilon →
    (G.jets.right i).change.B delta∈ball (0:ℂ) G.delta
  left_source_interior : ∀ i delta,delta∈ball (0:ℂ) epsilon → leftSource G i delta∈interior S
  right_source_interior : ∀ i delta,delta∈ball (0:ℂ) epsilon → rightSource G i delta∈interior S
  left_in_room : ∀ i delta,delta∈ball (0:ℂ) epsilon →
    ∀ u∈closedBall (0:ℂ) s,leftPush G i delta u∈closedRoom P i G.jets.rooms.radius
  right_in_room : ∀ i delta,delta∈ball (0:ℂ) epsilon →
    ∀ v∈closedBall (0:ℂ) s,rightPush G i delta v∈closedRoom P i G.jets.rooms.radius
  left_collision : ∀ i delta,delta∈ball (0:ℂ) epsilon → delta≠0 →
    ∀ u∈closedBall (0:ℂ) s,∀ z∈S,
      cap z=leftPush G i delta u ↔ u=leftOffset G i delta ∧ z=leftSource G i delta
  right_collision : ∀ i delta,delta∈ball (0:ℂ) epsilon → delta≠0 →
    ∀ v∈closedBall (0:ℂ) s,∀ z∈S,
      cap z=rightPush G i delta v ↔ v=rightOffset G i delta ∧ z=rightSource G i delta
  left_actual : ∀ i delta,delta∈ball (0:ℂ) epsilon → leftPoint G i delta=cap (leftSource G i delta)
  right_actual : ∀ i delta,delta∈ball (0:ℂ) epsilon → rightPoint G i delta=cap (rightSource G i delta)
  left_chart : ∀ i delta,delta∈ball (0:ℂ) epsilon →
    (P.normal_form i).chart (leftPoint G i delta)=(0,(G.jets.left i).change.B delta)
  right_chart : ∀ i delta,delta∈ball (0:ℂ) epsilon →
    (P.normal_form i).chart (rightPoint G i delta)=((G.jets.right i).change.B delta,0)
  physical_distinct : ∀ i delta,delta∈ball (0:ℂ) epsilon → delta≠0 →
    leftPoint G i delta≠rightPoint G i delta
  left_source_pairs : ∀ i delta,delta∈ball (0:ℂ) epsilon → delta≠0 →
    leftHits G s i delta={(leftSource G i delta,leftOffset G i delta)}
  right_source_pairs : ∀ i delta,delta∈ball (0:ℂ) epsilon → delta≠0 →
    rightHits G s i delta={(rightSource G i delta,rightOffset G i delta)}
  left_count : ∀ i delta,delta∈ball (0:ℂ) epsilon → delta≠0 → (leftHits G s i delta).ncard=1
  right_count : ∀ i delta,delta∈ball (0:ℂ) epsilon → delta≠0 → (rightHits G s i delta).ncard=1
  points_in_room : ∀ i delta,delta∈ball (0:ℂ) epsilon →
    physicalPoints G i delta⊆closedRoom P i G.jets.rooms.radius
  cross_disjoint : ∀ (i j : P.representatives),i≠j → ∀ delta eta,
    delta∈ball (0:ℂ) epsilon → eta∈ball (0:ℂ) epsilon →
    Disjoint (physicalPoints G i delta) (physicalPoints G j eta)

def sameGPushOffCellsTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap : ℂ → X) (S : Set ℂ) (P : IsolatedDoublePointPacket cap S)
    (G : CompatiblePlumbingData cap S P),Nonempty (SameGPushOffCellsData G)

end Poincare4D.ActualSameGPushOffCells
#print axioms Poincare4D.ActualSameGPushOffCells.sameGPushOffCellsTarget
