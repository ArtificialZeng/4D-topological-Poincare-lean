import OriginalRadiusCutTarget
import FiniteRadiusCutCore

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
namespace Poincare4D.ActualOriginalOpposingCleanRadius
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ActualOriginalC3TransverseAssembly ActualTruncatedThirdCoreIncidence
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ManifoldRelativeImmersion (IPlane JFour)
open ActualOriginalFiniteSelfPlumbing ActualOriginalFiniteMixedPlumbing
open ActualOriginalClosedMixedPairs ActualOriginalInteriorSelfPlumbing
open ActualOriginalBoundarySelfCleaning ActualImmersionSelfPairs

/-- Actual finite original source ledger supplies the cut radius. Old K and
all original maps/fields/Q stay unchanged; no good radius is assumed. -/
theorem originalRadiusCutCapFromReadyTarget_holds : originalRadiusCutCapFromReadyTarget := by
  intro T hT w
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  letI := lIsManifold (ieFamily T (T.children 1 w).1)
  intro g hGPairs hReady
  rcases hReady with ⟨d0,cap,a,hBase⟩
  have hShape := hBase
  rcases hShape with ⟨_ha,_haR,_ha1,_hd0,_hr0,_hcap,_hcapRank,_hcapInt,
    _hcapT,_hcapN,_hself,_hinv,_hdouble,_hrel,_hmark,_hcolinj,_hunit,
    _hAvoid,_hband,_hBoundary,_hhits,hPairs,_hplane,_hCompl,_hsphere,
    _hNoLeft,_hDoubleAvoid,_hNoRight,_hIso,_hInjective,Q,hRec,hSelf,hClean,hFull,hFamily⟩
  let S := closedBall (0:ℂ) 1
  let K : Set ℂ := OriginalExpandedDisk T w
  let b := FiniteKinkPorts.outerRadius (T.kinkCount 2 w)
  let R := (1+t₁)*b
  have hb : 0<b := FiniteKinkPorts.outerRadius_pos _
  have ht : 0<t₁ := by norm_num [t₁]
  have hbR : b<R := by dsimp [R]; nlinarith
  have hR : 0<R := hb.trans hbR
  let A : Set ℝ := (fun p : ℂ × ℂ => ‖p.2‖) ''
    {p : ℂ × ℂ | p.1∈S ∧ p.2∈K ∧ cap p.1=g p.2}
  let B : Set ℝ := (fun p : ℂ × ℂ => ‖p.1‖) '' selfPairs g K
  have hA : A.Finite := hPairs.image _
  have hB : B.Finite := hGPairs.image _
  have hBelow : ∀ u∈A,u<R := by
    rintro u ⟨p,hp,rfl⟩
    have hy := (isolated_source_interiors (Q.localData ⟨p,hp⟩)).2
    change p.2∈interior (closedBall (0:ℂ) R) at hy
    rw [interior_closedBall _ (ne_of_gt hR)] at hy
    exact mem_ball_zero_iff.mp hy
  obtain ⟨r,hr,hKeep,hBad⟩ := finiteRadiusSelectionTarget_holds b R A B hbR hA hB hBelow
  have hMixed : ∀ p : MixedPairs cap g S K, ‖p.val.2‖<r :=
    fun p => hKeep _ ⟨p.val,p.property,rfl⟩
  have hCleanCut : CutBoundaryClean g r K := by
    intro x hx y hy heq
    by_contra hne
    have hxN : ‖x‖=r := mem_sphere_zero_iff_norm.mp hx
    have hxK : x∈K := mem_closedBall_zero_iff.mpr (hxN.le.trans hr.2.le)
    have hp : (x,y)∈selfPairs g K := ⟨hxK,hy,hne,heq⟩
    exact hBad ⟨(x,y),hp,hxN⟩
  have hNew : ∃ Q : FiniteMixedPlumbingFamily cap g S K,
      (∀ p : MixedPairs cap g S K, Nonempty (ClosedMixedPairRecognition (Q.localData p))) ∧
      InteriorSelfPlumbingOn cap S ∧ BoundarySelfClean cap ∧ FullSelfPlumbingOn cap S ∧
      Nonempty (FiniteSelfPlumbingFamily cap g S K Q) ∧
      ∃ r : ℝ, b<r ∧ r<R ∧ (∀ p : MixedPairs cap g S K, ‖p.val.2‖<r) ∧
        CutBoundaryClean g r K := ⟨Q,hRec,hSelf,hClean,hFull,hFamily,r,hr.1,hr.2,hMixed,hCleanCut⟩
  dsimp only [S,K,b,R] at hNew
  refine ⟨d0,cap,a,?_⟩
  exact ⟨_ha,_haR,_ha1,_hd0,_hr0,_hcap,_hcapRank,_hcapInt,
    _hcapT,_hcapN,_hself,_hinv,_hdouble,_hrel,_hmark,_hcolinj,_hunit,
    _hAvoid,_hband,_hBoundary,_hhits,hPairs,_hplane,_hCompl,_hsphere,
    _hNoLeft,_hDoubleAvoid,_hNoRight,_hIso,_hInjective,hNew⟩

end Poincare4D.ActualOriginalOpposingCleanRadius
#print axioms Poincare4D.ActualOriginalOpposingCleanRadius.originalRadiusCutCapFromReadyTarget_holds
