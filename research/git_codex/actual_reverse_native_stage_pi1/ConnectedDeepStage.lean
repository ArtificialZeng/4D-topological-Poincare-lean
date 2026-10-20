import ReverseRegularBuffer

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical ContinuousMap
namespace Poincare4D.ActualReverseNativeStagePi1
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open ProperCobordism ProperJointHandles AllStrataCommonCut ActualJointRoundingContract
open NativeComparisonTransport ActualNativeHighHandlePi1 ActualNativeStageInclusionPi1

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g:CappedCylinder (U:Set P)→ℝ}
  {f₀:P→ℝ} {f₁:U→ℝ} {u v c η:ℝ}
  {N:Set (CappedCylinder (U:Set P))} {F:JointFamily U g f₀ f₁ u v N}

/-- A genuine deep retraction and actual whole native-handle comparison give
both outgoing path connectivity and the LITERAL incoming-to-outgoing pi1 map.
This intermediate lemma carries no fake negative Morse-data or compactness. -/
theorem connected_stage_pi1_of_deep_retraction (hg:Continuous g)
    (A:JointRoundings F c η)
    (p:InteriorAt (g:=g) (u:=u) (v:=v) c) (hk:3≤F.interior.k p.val)
    (S:StrongSublevelRetraction g (c-A.b) (c-A.cut.δ)
      (by rw [A.cut_eq];linarith [A.positive]))
    (e:nativeCellUnion A.cut p≃ₜSublevelSpace g (c+A.b/4))
    (hefix:∀z,g z.val≤c-A.b→(e z).val=z.val)
    [PathConnectedSpace A.cut.lowerSet] :
    PathConnectedSpace (SublevelSpace g (c+A.b/4)) ∧
      ∀x:A.cut.lowerSet,Bijective (FundamentalGroup.map (actualStageInclusion A) x) := by
  constructor
  · let φ:=nativeAttaching A.cut p
    let _ : PathConnectedSpace (Handle.AdjunctionSpace (F.interior.k p.val)
        (5-F.interior.k p.val) φ):=
      ThickHighHandlePi1.pathConnected_handleAdjunction (F.interior.k p.val)
        (5-F.interior.k p.val) hk φ (continuous_nativeAttaching A.cut p)
    exact ((nativeHandleUnionHomeomorph A.cut p hg).trans e).pathConnectedSpace
  · exact stage_inclusion_pi1_of_deep_retraction hg A p hk S e hefix

end Poincare4D.ActualReverseNativeStagePi1
