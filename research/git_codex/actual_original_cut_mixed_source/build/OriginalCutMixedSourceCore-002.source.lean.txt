import OriginalCutMixedSourceTarget
import CutMixedRightCore
import FiniteMixedConfinementCore

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
namespace Poincare4D.ActualOriginalCutMixedSource
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ActualOriginalC3TransverseAssembly ActualTruncatedThirdCoreIncidence
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ManifoldRelativeImmersion (IPlane JFour)
open ActualOriginalIsolatedMixedPlumbing ActualOriginalFiniteMixedPlumbing
open ActualOriginalClosedMixedPairs ActualOriginalInteriorSelfPlumbing
open ActualOriginalFiniteSelfPlumbing ActualOriginalBoundarySelfCleaning
open ActualOriginalCutOpposingSelfPlumbing ActualOriginalOpposingCleanRadius

/-- Derive the true cut-source finite family from actual original models and
source bounds, retaining every old witness and adding a NEW coherent Qc. -/
theorem originalCutMixedCapFromReadyTarget_holds : originalCutMixedCapFromReadyTarget := by
  intro T hT w
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  letI := lIsManifold (ieFamily T (T.children 1 w).1)
  intro g hg hReady
  rcases hReady with ⟨d0,cap,a,hBase⟩
  have hShape := hBase
  rcases hShape with ⟨ha,haR,ha1,hd0,hr0,hcap,hcapRank,hcapInt,
    hcapT,hcapN,hself,hinv,hdouble,hrel,hmark,hcolinj,hunit,
    hAvoid,hband,hBoundary,hhits,hpairs,hplane,hCompl,hsphere,
    hNoLeft,hDoubleAvoid,hNoRight,hIso,hInjective,Q,hRec,hSelf,hClean,hFull,hFamily,
    r,hrLo,hrHi,hMixed,hCutClean,hOpposingAtlas⟩
  let S := closedBall (0:ℂ) 1
  let K : Set ℂ := OriginalExpandedDisk T w
  let C := closedBall (0:ℂ) r
  let A := (g '' (K\interior C))ᶜ
  have hK : IsCompact K := isCompact_closedBall _ _
  have hSub : C⊆K := closedBall_subset_closedBall hrHi.le
  have hA : IsOpen A := ((hK.diff isOpen_interior).image hg.continuous).isClosed.isOpen_compl
  let lift : MixedPairs cap g S C → MixedPairs cap g S K :=
    fun p => ⟨p.val,⟨p.property.1,hSub p.property.2.1,p.property.2.2⟩⟩
  have hFinite : {p : ℂ × ℂ | p.1∈S ∧ p.2∈C ∧ cap p.1=g p.2}.Finite :=
    hpairs.subset (fun p hp => ⟨hp.1,hSub hp.2.1,hp.2.2⟩)
  have hPhys : Injective (fun p : MixedPairs cap g S C => cap p.val.1) := by
    intro p p' heq
    have hold : lift p=lift p' := hInjective heq
    have hval : p.val=p'.val := congrArg (fun z : MixedPairs cap g S K => z.val) hold
    exact Subtype.ext hval
  have hPoint (p : MixedPairs cap g S C) :
      ∃ Pc : IsolatedMixedPlumbing cap g S C p.val.1 p.val.2 (cap p.val.1),
        Nonempty (ClosedMixedPairRecognition Pc) ∧ cap p.val.1∈A := by
    have hy : p.val.2∈interior C := by
      rw [interior_closedBall _ (ne_of_gt ((FiniteKinkPorts.outerRadius_pos _).trans hrLo))]
      exact mem_ball_zero_iff.mpr (hMixed (lift p))
    obtain ⟨Pc,_hChart,_hRadius,hNeighborhood,_hCell,_hFoot,hRecognition⟩ :=
      cutMixedRightTarget_holds (ieSet T (T.children 1 w).1) cap g hcap hg S K C
        hK hSub p.val.1 p.val.2 (cap p.val.1) (Q.localData (lift p))
        p.property.2.2.symm hy
    exact ⟨Pc,hRecognition,(hNeighborhood Pc.center_mem).2⟩
  choose P _hPointRec hCenter using hPoint
  obtain ⟨Q0⟩ := finiteMixedPlumbingTarget_holds (ieSet T (T.children 1 w).1)
    cap g hcap hg S C hFinite hPhys (fun p => ⟨P p⟩)
  obtain ⟨Qc,hConfinement⟩ := finiteMixedConfinementTarget_holds
    (ieSet T (T.children 1 w).1) cap g hcap hg S C Q0 A hA hCenter
  have hCutRec := finiteMixedPairRecognitionTarget_holds
    (ieSet T (T.children 1 w).1) cap g S C Qc
  have hFeet : ∀ p : MixedPairs cap g S C,
      closedBall p.val.2 (Qc.localData p).plumbing.radius⊆interior C := by
    intro p z hz
    obtain ⟨Rec⟩ := hCutRec p
    have hzC : z∈C := by
      have hpre : z∈C∩g ⁻¹' mixedCell (Qc.localData p) := by
        rw [Rec.right_source_preimage]
        exact hz
      exact hpre.1
    have hzN := right_source_mapsTo (Qc.localData p) hz
    have hzA := ((hConfinement p).2.2.1 hzN).2
    by_contra hn
    exact hzA ⟨z,⟨hSub hzC,hn⟩,rfl⟩
  have hPairEq : {p : ℂ × ℂ | p.1∈S ∧ p.2∈K ∧ cap p.1=g p.2}=
      {p : ℂ × ℂ | p.1∈S ∧ p.2∈C ∧ cap p.1=g p.2} := by
    ext p
    constructor
    · intro hp
      exact ⟨hp.1,mem_closedBall_zero_iff.mpr (hMixed ⟨p,hp⟩).le,hp.2.2⟩
    · intro hp
      exact ⟨hp.1,hSub hp.2.1,hp.2.2⟩
  have hNew : ∃ Q : FiniteMixedPlumbingFamily cap g S K,
      (∀ p : MixedPairs cap g S K, Nonempty (ClosedMixedPairRecognition (Q.localData p))) ∧
      InteriorSelfPlumbingOn cap S ∧ BoundarySelfClean cap ∧ FullSelfPlumbingOn cap S ∧
      Nonempty (FiniteSelfPlumbingFamily cap g S K Q) ∧
      ∃ r : ℝ, FiniteKinkPorts.outerRadius (T.kinkCount 2 w)<r ∧
        r<(1+t₁)*FiniteKinkPorts.outerRadius (T.kinkCount 2 w) ∧
        (∀ p : MixedPairs cap g S K, ‖p.val.2‖<r) ∧ CutBoundaryClean g r K ∧
        Nonempty (FiniteSelfAvoidingAtlas g (closedBall (0:ℂ) r)
          ((cap '' S)∪⋃ p : MixedPairs cap g S K, mixedCell (Q.localData p))) ∧
        ∃ Qc : FiniteMixedPlumbingFamily cap g S (closedBall (0:ℂ) r),
          (∀ p : MixedPairs cap g S (closedBall (0:ℂ) r),
            Nonempty (ClosedMixedPairRecognition (Qc.localData p))) ∧
          (∀ p : MixedPairs cap g S (closedBall (0:ℂ) r),
            closedBall p.val.2 (Qc.localData p).plumbing.radius⊆interior (closedBall (0:ℂ) r)) ∧
          {p : ℂ × ℂ | p.1∈S ∧ p.2∈K ∧ cap p.1=g p.2}=
          {p : ℂ × ℂ | p.1∈S ∧ p.2∈closedBall (0:ℂ) r ∧ cap p.1=g p.2} :=
    ⟨Q,hRec,hSelf,hClean,hFull,hFamily,r,hrLo,hrHi,hMixed,hCutClean,hOpposingAtlas,
      Qc,hCutRec,hFeet,hPairEq⟩
  dsimp only [S,K] at hNew
  refine ⟨d0,cap,a,?_⟩
  exact ⟨ha,haR,ha1,hd0,hr0,hcap,hcapRank,hcapInt,
    hcapT,hcapN,hself,hinv,hdouble,hrel,hmark,hcolinj,hunit,
    hAvoid,hband,hBoundary,hhits,hpairs,hplane,hCompl,hsphere,
    hNoLeft,hDoubleAvoid,hNoRight,hIso,hInjective,hNew⟩

end Poincare4D.ActualOriginalCutMixedSource
#print axioms Poincare4D.ActualOriginalCutMixedSource.originalCutMixedCapFromReadyTarget_holds
