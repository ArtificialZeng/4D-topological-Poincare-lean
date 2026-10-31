import SameGNormalInverseMain

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalNormalGermFootInputs
open Set Function Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling
open ActualOriginalSameCapBoundaryFrame ActualMarkedComparisonPhysicalRoom
open ActualOriginalMarkedBoundaryIsolation ActualOriginalMarkedBoundaryPlacement
open ActualOriginalMarkedBoundaryNonlinearOverlap ActualAnnularNormalJetIsotopy
open ActualSameGAnnularJetRoom ActualSameGNormalInverseComparison

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {cap g : ℂ → X} {C : Set ℂ}
  {P : IsolatedDoublePointPacket cap disk} {G : CompatiblePlumbingData cap disk P}
  {c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞} {beta : ℂ} {a : ℝ}
  {S : MarkedBoundarySolidTorus cap c beta a}
  {R : MarkedBoundaryRefinement cap g C c beta a S} {U : Set X}

def normalGerm (Dov : SameGMarkedOverlap cap g C P G c beta a S R U) (z : ℂ) : ℂ :=
  normalBlock Dov.coordinates z 1

def germAnnulus (Dov : SameGMarkedOverlap cap g C P G c beta a S R U) : Set ℂ :=
  markedBoundaryAnnulus Dov.placed.placed.child.delta

/-- UNION of BOTH literal original translated CLOSED G.delta source feet.
No replacement radius, reduced feet or selected nonempty representative. -/
def wholeSourceFeet (G : CompatiblePlumbingData cap disk P) : Set ℂ :=
  ⋃ i : P.representatives,
    ((fun v : ℂ => i.val.val.1+v) '' closedBall (0:ℂ) G.delta) ∪
    ((fun v : ℂ => i.val.val.2+v) '' closedBall (0:ℂ) G.delta)

/-- Primitive original overlap/marking data only. Successful smooth/nonzero
germ and compact/interior/disjoint feet are genuine conclusions. -/
def normalGermFootInputsTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap g : ℂ → X) (C : Set ℂ)
    (P : IsolatedDoublePointPacket cap disk) (G : CompatiblePlumbingData cap disk P)
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (beta : ℂ) (a : ℝ)
    (S : MarkedBoundarySolidTorus cap c beta a)
    (R : MarkedBoundaryRefinement cap g C c beta a S) (U : Set X)
    (Dov : SameGMarkedOverlap cap g C P G c beta a S R U)
    (M : MarkedBoundaryFrame cap c beta)
    (D : NormalizedMarkedComparison cap P G c beta M),
    ContDiffOn ℝ ∞ (normalGerm Dov) (germAnnulus Dov) ∧
    (∀ z∈germAnnulus Dov,normalGerm Dov z≠0) ∧
    (∀ theta : Circle,normalGerm Dov (theta:ℂ)=(D.reading theta).val) ∧
    IsCompact (wholeSourceFeet G) ∧
    wholeSourceFeet G ⊆ interior disk ∧
    Disjoint (wholeSourceFeet G) (sphere (0:ℂ) 1)

end Poincare4D.ActualOriginalNormalGermFootInputs
#print axioms Poincare4D.ActualOriginalNormalGermFootInputs.normalGermFootInputsTarget
