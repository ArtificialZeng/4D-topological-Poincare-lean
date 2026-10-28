import OriginalCutOpposingSelfTarget
import CutOpposingSelfCore
import FiniteSelfAvoidingCore
import CutSelfObstacleLaws

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
namespace Poincare4D.ActualOriginalCutOpposingSelfPlumbing
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ActualOriginalC3TransverseAssembly ActualTruncatedThirdCoreIncidence
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ManifoldRelativeImmersion (IPlane JFour)
open ActualOriginalFiniteSelfPlumbing ActualOriginalFiniteMixedPlumbing
open ActualOriginalClosedMixedPairs ActualOriginalInteriorSelfPlumbing
open ActualOriginalBoundarySelfCleaning ActualImmersionSelfPairs ActualFiniteTripleExclusion
open ActualOriginalOpposingCleanRadius

/-- SAME original g/cap/d0/a/Q/r; all native, finite and obstacle inputs are
SUPPLIED from actual prior fields. Add a genuine cut opposing self atlas whose
whole neighborhoods avoid ENTIRE cap image plus the old mixed compact support. -/
theorem originalCutOpposingSelfCapFromReadyTarget_holds :
    originalCutOpposingSelfCapFromReadyTarget := by
  intro T hT w
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  letI := lIsManifold (ieFamily T (T.children 1 w).1)
  intro g hg hInt hTrans hNo hDouble hReady
  rcases hReady with ⟨d0,cap,a,hBase⟩
  have hShape := hBase
  rcases hShape with ⟨ha,haR,ha1,hd0,hr0,hcap,hcapRank,hcapInt,
    hcapT,hcapN,hself,hinv,hdouble,hrel,hmark,hcolinj,hunit,
    hAvoid,hband,hBoundary,hhits,hpairs,hplane,hCompl,hsphere,
    hNoLeft,hDoubleAvoid,hNoRight,hIso,hInjective,Q,hRec,hSelf,hClean,hFull,hFamily,
    r,hrLo,hrHi,hMixed,hCutClean⟩
  let S := closedBall (0:ℂ) 1
  let K : Set ℂ := OriginalExpandedDisk T w
  let C := closedBall (0:ℂ) r
  let M := (cap '' S)∪⋃ p : MixedPairs cap g S K, mixedCell (Q.localData p)
  have hr : 0<r := (FiniteKinkPorts.outerRadius_pos _).trans hrLo
  have hSub : C⊆K := closedBall_subset_closedBall hrHi.le
  have hPointwise := cutFullSelfPlumbingTarget_holds (ieSet T (T.children 1 w).1)
    g hg r hr K hSub hInt hTrans hNo hCutClean
  have hFinite : (doublePointImages g C).Finite :=
    hDouble.subset (double_images_source_mono g hSub)
  have hNoC : selfTriples g C=∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro p hp
    have hOld : p∈selfTriples g K :=
      ⟨hSub hp.1,hSub hp.2.1,hSub hp.2.2.1,hp.2.2.2⟩
    rw [hNo] at hOld
    exact hOld
  have hCompact : IsCompact M :=
    ((isCompact_closedBall (0:ℂ) 1).image hcap.continuous).union Q.compact_support
  have hDisjoint : Disjoint (doublePointImages g C) M :=
    cut_self_obstacle_disjoint C hSub Q hDoubleAvoid
  have hAtlas := finiteSelfAvoidingAtlasTarget_holds (ieSet T (T.children 1 w).1)
    g hg C M hCompact hFinite hNoC hPointwise hDisjoint
  have hNew : ∃ Q : FiniteMixedPlumbingFamily cap g S K,
      (∀ p : MixedPairs cap g S K, Nonempty (ClosedMixedPairRecognition (Q.localData p))) ∧
      InteriorSelfPlumbingOn cap S ∧ BoundarySelfClean cap ∧ FullSelfPlumbingOn cap S ∧
      Nonempty (FiniteSelfPlumbingFamily cap g S K Q) ∧
      ∃ r : ℝ, FiniteKinkPorts.outerRadius (T.kinkCount 2 w)<r ∧
        r<(1+t₁)*FiniteKinkPorts.outerRadius (T.kinkCount 2 w) ∧
        (∀ p : MixedPairs cap g S K, ‖p.val.2‖<r) ∧ CutBoundaryClean g r K ∧
        Nonempty (FiniteSelfAvoidingAtlas g (closedBall (0:ℂ) r)
          ((cap '' S)∪⋃ p : MixedPairs cap g S K, mixedCell (Q.localData p))) :=
    ⟨Q,hRec,hSelf,hClean,hFull,hFamily,r,hrLo,hrHi,hMixed,hCutClean,hAtlas⟩
  dsimp only [S,K] at hNew
  refine ⟨d0,cap,a,?_⟩
  exact ⟨ha,haR,ha1,hd0,hr0,hcap,hcapRank,hcapInt,
    hcapT,hcapN,hself,hinv,hdouble,hrel,hmark,hcolinj,hunit,
    hAvoid,hband,hBoundary,hhits,hpairs,hplane,hCompl,hsphere,
    hNoLeft,hDoubleAvoid,hNoRight,hIso,hInjective,hNew⟩

end Poincare4D.ActualOriginalCutOpposingSelfPlumbing
#print axioms Poincare4D.ActualOriginalCutOpposingSelfPlumbing.originalCutOpposingSelfCapFromReadyTarget_holds
