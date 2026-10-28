import OriginalBoundaryCleanTarget

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualOriginalBoundarySelfCleaning
open ActualOriginalInteriorSelfPlumbing
open ActualOriginalClosedMixedPairs
open ActualOriginalFiniteMixedPlumbing
open ActualOriginalIsolatedMixedPlumbing (IsolatedMixedPlumbing)
open Set Metric Function Filter Topology
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ActualOriginalC3TransverseAssembly
open ActualTruncatedThirdCoreIncidence (truncC3Map t₁)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualThirdCoreTrack ActualPhaseLiftCompression
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ActualOriginalTorusCompactIncidence (unitTorus)
open ManifoldRelativeImmersion (IPlane JFour)


open ManifoldRelativeImmersion (RelativeReplacement)
open ActualImmersionSelfPairs ActualFiniteTripleExclusion ActualIncomingImmersedCap
open ActualTruncatedThirdCoreIncidence (betaPt)

open ActualOriginalImmersionCapPair (OriginalImmersionWitness)


open ActualOriginalMixedTransversality (PlaneMixedSurjectiveOn)

/-- Flat base fields at EXPLICIT fixed original cap witnesses. This intermediate
predicate contains no successful new plumbing or boundary-cleanliness input. -/
def FixedCapBase (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T)
    (w : Vertex T 2) (g d0 cap : ℂ → ieSet T (T.children 1 w).1) (a : ℝ) : Prop :=
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  letI := lIsManifold (ieFamily T (T.children 1 w).1)
  let v := (T.children 1 w).1
  let j := (T.children 1 w).2
  let β := betaPt (T.sign 1 v j)
  0 < a ∧ a < TorusNeighborhood.collarWidth/2 ∧ a < 1 ∧
    ContMDiff IPlane JFour ∞ d0 ∧
    (∀ z∈closedBall (0:ℂ) 1, Injective (mfderiv IPlane JFour d0 z)) ∧
    ContMDiff IPlane JFour ∞ cap ∧
    (∀ z∈closedBall (0:ℂ) 1, Injective (mfderiv IPlane JFour cap z)) ∧
    (∀ z:ℂ, JFour.IsInteriorPoint (cap z)) ∧
    NativeSelfTransverse cap (closedBall (0:ℂ) 1) ∧
    selfTriples cap (closedBall (0:ℂ) 1)=∅ ∧
    (selfPairs cap (closedBall (0:ℂ) 1)).Finite ∧
    ActualPairInvolution cap (closedBall (0:ℂ) 1) ∧
    (doublePointImages cap (closedBall (0:ℂ) 1)).Finite ∧
    RelativeReplacement d0 cap (ball (0:ℂ) (1-a/2)) ∧
    (∀ z:ℂ, |‖z‖-1|<a/2 →
      d0 z=(ieMarkedChart T v hT j).toPartialEquiv (z,(β:ℂ)) ∧
      cap z=(ieMarkedChart T v hT j).toPartialEquiv (z,(β:ℂ))) ∧
    InjOn cap (compactSourceCollar (a/4)) ∧
    (∀ z:Circle, fVal T v (cap (z:ℂ)) =
      TorusNeighborhood.innerTorPoint T v j (z,β)) ∧
    (∀ z:ℂ, |‖z‖-1|<a/2 → ∀ y : OriginalExpandedDisk T w, cap z≠g (y:ℂ)) ∧
    (∀ z:ℂ, 1-a≤‖z‖ → ‖z‖≤1 → ∀ y : OriginalExpandedDisk T w, cap z≠g (y:ℂ)) ∧
    Disjoint (cap '' closedBall (0:ℂ) 1)
      (g '' sphere (0:ℂ) ((1+t₁)*FiniteKinkPorts.outerRadius (T.kinkCount 2 w))) ∧
    {z:ℂ | z∈closedBall (0:ℂ) 1 ∧ cap z∈g '' (OriginalExpandedDisk T w : Set ℂ)}.Finite ∧
    {p : ℂ × ℂ | p.1∈closedBall (0:ℂ) 1 ∧ p.2∈(OriginalExpandedDisk T w : Set ℂ) ∧
      cap p.1 = g p.2}.Finite ∧
    PlaneMixedSurjectiveOn cap g (closedBall (0:ℂ) 1 ×ˢ (OriginalExpandedDisk T w : Set ℂ)) ∧
    (∀ x∈closedBall (0:ℂ) 1, ∀ y∈(OriginalExpandedDisk T w : Set ℂ), ∀ h : g y=cap x,
      IsCompl (mfderiv IPlane JFour cap x).range
        (((tangentTransport h).toContinuousLinearMap.comp (mfderiv IPlane JFour g y)).range)) ∧
    ActualFixedSheetTransverseStep.NativeMixedSurjectiveOn cap
      (g ∘ (fun p : DifferentialGeometry.Topology.CellBoundary 3 =>
        ((1+t₁)*FiniteKinkPorts.outerRadius (T.kinkCount 2 w)) • CompressionSphere.sxy p))
      (closedBall (0:ℂ) 1 ×ˢ univ) ∧
    (∀ x∈closedBall (0:ℂ) 1, ∀ x'∈closedBall (0:ℂ) 1,
      ∀ y∈(OriginalExpandedDisk T w : Set ℂ),
        x≠x' → cap x=cap x' → cap x=g y → False)
 ∧
    Disjoint (cap '' closedBall (0:ℂ) 1) (doublePointImages g (OriginalExpandedDisk T w : Set ℂ)) ∧
    (∀ x∈closedBall (0:ℂ) 1, ∀ y∈(OriginalExpandedDisk T w : Set ℂ),
      ∀ y'∈(OriginalExpandedDisk T w : Set ℂ), y≠y' → g y=g y' → cap x=g y → False)

/-- Full raw output body at EXPLICIT fixed witnesses. This exposes the beta
identity needed to retain boundary cleanliness through generic enrichment. -/
def FixedBoundaryCap (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T)
    (w : Vertex T 2) (g d0 cap : ℂ → ieSet T (T.children 1 w).1) (a : ℝ) : Prop :=
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  letI := lIsManifold (ieFamily T (T.children 1 w).1)
  let v := (T.children 1 w).1
  let j := (T.children 1 w).2
  let β := betaPt (T.sign 1 v j)
  0 < a ∧ a < TorusNeighborhood.collarWidth/2 ∧ a < 1 ∧
    ContMDiff IPlane JFour ∞ d0 ∧
    (∀ z∈closedBall (0:ℂ) 1, Injective (mfderiv IPlane JFour d0 z)) ∧
    ContMDiff IPlane JFour ∞ cap ∧
    (∀ z∈closedBall (0:ℂ) 1, Injective (mfderiv IPlane JFour cap z)) ∧
    (∀ z:ℂ, JFour.IsInteriorPoint (cap z)) ∧
    NativeSelfTransverse cap (closedBall (0:ℂ) 1) ∧
    selfTriples cap (closedBall (0:ℂ) 1)=∅ ∧
    (selfPairs cap (closedBall (0:ℂ) 1)).Finite ∧
    ActualPairInvolution cap (closedBall (0:ℂ) 1) ∧
    (doublePointImages cap (closedBall (0:ℂ) 1)).Finite ∧
    RelativeReplacement d0 cap (ball (0:ℂ) (1-a/2)) ∧
    (∀ z:ℂ, |‖z‖-1|<a/2 →
      d0 z=(ieMarkedChart T v hT j).toPartialEquiv (z,(β:ℂ)) ∧
      cap z=(ieMarkedChart T v hT j).toPartialEquiv (z,(β:ℂ))) ∧
    InjOn cap (compactSourceCollar (a/4)) ∧
    (∀ z:Circle, fVal T v (cap (z:ℂ)) =
      TorusNeighborhood.innerTorPoint T v j (z,β)) ∧
    (∀ z:ℂ, |‖z‖-1|<a/2 → ∀ y : OriginalExpandedDisk T w, cap z≠g (y:ℂ)) ∧
    (∀ z:ℂ, 1-a≤‖z‖ → ‖z‖≤1 → ∀ y : OriginalExpandedDisk T w, cap z≠g (y:ℂ)) ∧
    Disjoint (cap '' closedBall (0:ℂ) 1)
      (g '' sphere (0:ℂ) ((1+t₁)*FiniteKinkPorts.outerRadius (T.kinkCount 2 w))) ∧
    {z:ℂ | z∈closedBall (0:ℂ) 1 ∧ cap z∈g '' (OriginalExpandedDisk T w : Set ℂ)}.Finite ∧
    {p : ℂ × ℂ | p.1∈closedBall (0:ℂ) 1 ∧ p.2∈(OriginalExpandedDisk T w : Set ℂ) ∧
      cap p.1 = g p.2}.Finite ∧
    PlaneMixedSurjectiveOn cap g (closedBall (0:ℂ) 1 ×ˢ (OriginalExpandedDisk T w : Set ℂ)) ∧
    (∀ x∈closedBall (0:ℂ) 1, ∀ y∈(OriginalExpandedDisk T w : Set ℂ), ∀ h : g y=cap x,
      IsCompl (mfderiv IPlane JFour cap x).range
        (((tangentTransport h).toContinuousLinearMap.comp (mfderiv IPlane JFour g y)).range)) ∧
    ActualFixedSheetTransverseStep.NativeMixedSurjectiveOn cap
      (g ∘ (fun p : DifferentialGeometry.Topology.CellBoundary 3 =>
        ((1+t₁)*FiniteKinkPorts.outerRadius (T.kinkCount 2 w)) • CompressionSphere.sxy p))
      (closedBall (0:ℂ) 1 ×ˢ univ) ∧
    (∀ x∈closedBall (0:ℂ) 1, ∀ x'∈closedBall (0:ℂ) 1,
      ∀ y∈(OriginalExpandedDisk T w : Set ℂ),
        x≠x' → cap x=cap x' → cap x=g y → False)
 ∧
    Disjoint (cap '' closedBall (0:ℂ) 1) (doublePointImages g (OriginalExpandedDisk T w : Set ℂ)) ∧
    (∀ x∈closedBall (0:ℂ) 1, ∀ y∈(OriginalExpandedDisk T w : Set ℂ),
      ∀ y'∈(OriginalExpandedDisk T w : Set ℂ), y≠y' → g y=g y' → cap x=g y → False)
 ∧
    (∀ x∈closedBall (0:ℂ) 1, ∀ y∈(OriginalExpandedDisk T w : Set ℂ),
      ∀ _h : cap x=g y, Nonempty (IsolatedMixedPlumbing cap g (closedBall (0:ℂ) 1)
        (OriginalExpandedDisk T w : Set ℂ) x y (cap x))) ∧
    Injective (fun z : {z : ℂ × ℂ // z.1∈closedBall (0:ℂ) 1 ∧
      z.2∈(OriginalExpandedDisk T w : Set ℂ) ∧ cap z.1=g z.2} => cap z.val.1)
 ∧
    ∃ Q : FiniteMixedPlumbingFamily cap g (closedBall (0:ℂ) 1)
      (OriginalExpandedDisk T w : Set ℂ),
      (∀ p : MixedPairs cap g (closedBall (0:ℂ) 1) (OriginalExpandedDisk T w : Set ℂ),
        Nonempty (ClosedMixedPairRecognition (Q.localData p))) ∧
      InteriorSelfPlumbingOn cap (closedBall (0:ℂ) 1) ∧
      BoundarySelfClean cap ∧ FullSelfPlumbingOn cap (closedBall (0:ℂ) 1)

/-- Exact raw consumer, with the SAME explicitly supplied witnesses. -/
theorem fixed_boundary_cap_exists (T : LevelTree)
    (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2)
    (g d0 cap : ℂ → ieSet T (T.children 1 w).1) (a : ℝ)
    (h : FixedBoundaryCap T hT w g d0 cap a) : OriginalBoundaryCleanCapReady T hT w g :=
  ⟨d0,cap,a,h⟩

end Poincare4D.ActualOriginalBoundarySelfCleaning
#print axioms Poincare4D.ActualOriginalBoundarySelfCleaning.fixed_boundary_cap_exists
