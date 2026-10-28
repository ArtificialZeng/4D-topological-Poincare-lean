import OriginalCutMixedSourceForget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalJointPlumbing
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion
open ActualOriginalIsolatedMixedPlumbing ActualOriginalFiniteMixedPlumbing
open ActualOriginalClosedMixedPairs ActualOriginalFiniteSelfPlumbing
open ActualOriginalCutOpposingSelfPlumbing
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- ALL actual physical center kinds; self-source swap does not duplicate indices. -/
abbrev JointIndex (cap g : ℂ → X) (S C : Set ℂ) :=
  MixedPairs cap g S C ⊕ (SelfCenters cap S ⊕ SelfCenters g C)

def jointCenter (cap g : ℂ → X) (S C : Set ℂ) : JointIndex cap g S C → X :=
  Sum.elim (fun p => cap p.val.1) (Sum.elim (fun q => q.val) (fun q => q.val))

def jointNeighborhoods {cap g : ℂ → X} {S C : Set ℂ} {Mc Mg : Set X}
    (Q : FiniteMixedPlumbingFamily cap g S C)
    (Ac : FiniteSelfAvoidingAtlas cap S Mc) (Ag : FiniteSelfAvoidingAtlas g C Mg) :
    JointIndex cap g S C → Set X :=
  Sum.elim (fun p => (Q.localData p).neighborhood)
    (Sum.elim (fun q => (Ac.localData q).localData.neighborhood)
      (fun q => (Ag.localData q).localData.neighborhood))

def jointCells {cap g : ℂ → X} {S C : Set ℂ} {Mc Mg : Set X}
    (Q : FiniteMixedPlumbingFamily cap g S C)
    (Ac : FiniteSelfAvoidingAtlas cap S Mc) (Ag : FiniteSelfAvoidingAtlas g C Mg) :
    JointIndex cap g S C → Set X :=
  Sum.elim (fun p => mixedCell (Q.localData p))
    (Sum.elim (fun q => selfCell (Ac.localData q)) (fun q => selfCell (Ag.localData q)))

def capFootprints {cap g : ℂ → X} {S C : Set ℂ} {M : Set X}
    (Q : FiniteMixedPlumbingFamily cap g S C) (Ac : FiniteSelfAvoidingAtlas cap S M) :
    (MixedPairs cap g S C ⊕ SelfCenters cap S) → Set ℂ :=
  Sum.elim (fun p => closedBall p.val.1 (Q.localData p).plumbing.radius)
    (fun q => selfFootprints (Ac.localData q))

def opposingFootprints {cap g : ℂ → X} {S C : Set ℂ} {M : Set X}
    (Q : FiniteMixedPlumbingFamily cap g S C) (Ag : FiniteSelfAvoidingAtlas g C M) :
    (MixedPairs cap g S C ⊕ SelfCenters g C) → Set ℂ :=
  Sum.elim (fun p => closedBall p.val.2 (Q.localData p).plumbing.radius)
    (fun q => selfFootprints (Ag.localData q))

/-- Actual joint NORMAL-CROSSING CHART DATA, not a global regular-neighborhood
recognition or prescribed orientation/frame. Global OPEN separation across all
three kinds, whole closed cells and both source-foot sets are explicit. -/
structure JointFinitePlumbing (cap g : ℂ → X) (S C : Set ℂ) where
  mixed : FiniteMixedPlumbingFamily cap g S C
  mixed_recognized : ∀ p, Nonempty (ClosedMixedPairRecognition (mixed.localData p))
  capSelf : FiniteSelfAvoidingAtlas cap S ∅
  opposingSelf : FiniteSelfAvoidingAtlas g C (cap '' S)
  neighborhoods_disjoint : Pairwise (fun i j =>
    Disjoint (jointNeighborhoods mixed capSelf opposingSelf i)
      (jointNeighborhoods mixed capSelf opposingSelf j))
  cells_disjoint : Pairwise (fun i j =>
    Disjoint (jointCells mixed capSelf opposingSelf i) (jointCells mixed capSelf opposingSelf j))
  cap_source_disjoint : Pairwise (fun i j =>
    Disjoint (capFootprints mixed capSelf i) (capFootprints mixed capSelf j))
  opposing_source_disjoint : Pairwise (fun i j =>
    Disjoint (opposingFootprints mixed opposingSelf i) (opposingFootprints mixed opposingSelf j))
  cap_feet_interior : ∀ i, capFootprints mixed capSelf i⊆interior S
  opposing_feet_interior : ∀ i, opposingFootprints mixed opposingSelf i⊆interior C
  compact_support : IsCompact (⋃ i : JointIndex cap g S C, jointCells mixed capSelf opposingSelf i)

/-- Global physical-center injection must be SUPPLIED from actual models/whole
cap avoidance, not assumed in the original or generic joint-model producer. -/
def jointCentersInjectiveTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap g : ℂ → X) (S C : Set ℂ) (_Q : FiniteMixedPlumbingFamily cap g S C)
    (_Ac : FiniteSelfAvoidingAtlas cap S ∅) (_Ag : FiniteSelfAvoidingAtlas g C (cap '' S)),
    Injective (jointCenter cap g S C)

def jointFinitePlumbingTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap g : ℂ → X), ContMDiff IPlane JFour ∞ cap → ContMDiff IPlane JFour ∞ g →
    ∀ (S C : Set ℂ) (_Q : FiniteMixedPlumbingFamily cap g S C)
      (_Ac : FiniteSelfAvoidingAtlas cap S ∅) (_Ag : FiniteSelfAvoidingAtlas g C (cap '' S)),
      Nonempty (JointFinitePlumbing cap g S C)

end Poincare4D.ActualOriginalJointPlumbing
#print axioms Poincare4D.ActualOriginalJointPlumbing.jointCentersInjectiveTarget
#print axioms Poincare4D.ActualOriginalJointPlumbing.jointFinitePlumbingTarget
