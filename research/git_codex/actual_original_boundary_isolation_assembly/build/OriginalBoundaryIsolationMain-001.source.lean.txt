import OriginalBoundaryIsolationCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalBoundaryIsolationAssembly
open Set Function Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs
open ActualOriginalSameCapBoundaryFrame ActualMarkedComparisonPhysicalRoom
open ActualOriginalMarkedBoundarySolidTorus ActualOriginalMarkedBoundaryIsolation
open ActualOriginalImmersionCapPair (OriginalImmersionWitness)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ActualOriginalC3TransverseAssembly ActualTruncatedThirdCoreIncidence

/-- Only the generic geometric producer is conditional. Continuity, cleanliness,
avoidance and the SAME opposing cut are supplied by the retained original data. -/
theorem originalBoundaryIsolationFromReady_of_refinement
    (hRefine : markedBoundaryRefinementTarget) : originalBoundaryIsolationFromReadyTarget := by
  intro T hT w
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  intro F g hFull hReady
  have hg : Continuous g := by
    unfold OriginalImmersionWitness at hFull
    exact hFull.2.2.2.2.2.2.1
  unfold OriginalMarkedBoundarySolidTorusReady at hReady
  unfold OriginalBoundaryIsolationReady
  rcases hReady with ⟨d0,cap,a,ha,haR,ha1,hd0,hr0,hcap,hcapRank,hcapInt,
    hcapT,hcapN,hself,hinv,hdouble,hrel,hmark,hRest⟩
  let v := (T.children 1 w).1
  let j := (T.children 1 w).2
  let β := betaPt (T.sign 1 v j)
  refine ⟨d0,cap,a,ha,haR,ha1,hd0,hr0,hcap,hcapRank,hcapInt,
    hcapT,hcapN,hself,hinv,hdouble,hrel,hmark,?_⟩
  revert hRest
  repeat' first
    | apply Exists.imp; intro x
    | apply andMapKeepingLeft; intro hKeep
  intro hOldS
  refine ⟨hOldS,?_⟩
  intro S
  exact refinementAtCut hRefine cap g
    ((1+t₁)*FiniteKinkPorts.outerRadius (T.kinkCount 2 w))
    hcap.continuous.continuousOn hg (a/2) (half_pos ha)
    (by assumption) (by assumption) (by assumption)
    (ieMarkedChart T v hT j) (β:ℂ) S

/-- ONLY original tree inputs; the SAME F/g/full witness and entire old Ready
are selected once. Each caller's marker S uses the SAME original cut radius. -/
theorem originalBoundaryIsolationPair_of_refinement
    (hRefine : markedBoundaryRefinementTarget) : originalBoundaryIsolationPairTarget := by
  intro T hT w
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  obtain ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,hReady⟩ :=
    originalMarkedBoundarySolidTorusPairTarget_holds T hT w
  exact ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,
    originalBoundaryIsolationFromReady_of_refinement hRefine T hT w F g hFull hReady⟩

theorem originalBoundaryIsolationForget : originalBoundaryIsolationForgetTarget := by
  intro T hT w g
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  unfold OriginalBoundaryIsolationReady OriginalMarkedBoundarySolidTorusReady
  repeat' first
    | apply Exists.imp; intro x
    | apply And.imp_right
  exact And.left

theorem originalBoundaryIsolationPairForget : originalBoundaryIsolationPairForgetTarget := by
  intro h T hT w
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  obtain ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,hReady⟩ := h T hT w
  exact ⟨F,g,hFull,ht,hNo,hpairs,hinv,himages,
    originalBoundaryIsolationForget T hT w g hReady⟩

end Poincare4D.ActualOriginalBoundaryIsolationAssembly
#print axioms Poincare4D.ActualOriginalBoundaryIsolationAssembly.originalBoundaryIsolationFromReady_of_refinement
#print axioms Poincare4D.ActualOriginalBoundaryIsolationAssembly.originalBoundaryIsolationPair_of_refinement
#print axioms Poincare4D.ActualOriginalBoundaryIsolationAssembly.originalBoundaryIsolationForget
#print axioms Poincare4D.ActualOriginalBoundaryIsolationAssembly.originalBoundaryIsolationPairForget
