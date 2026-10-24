import LocalCompactTarget
import CompactChartPieceTarget
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option linter.style.haveILetI false
namespace Poincare4D.ActualLocalTrackCompactCover
open Set Metric Function Topology unitInterval
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ActualThirdCoreTrack (radialSource)
open ActualTruncatedThirdCoreIncidence (truncC3Map t₁)
open ActualLocalTrackBranchReadout
open ThreeStageSmoothAtlas (lChartedSpace lIsManifold lChartDiffeo)
open ThreeStageSmoothAtlas.Incoming (ieSet ieFamily)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualCompactChartPieceCover

/-- Exact geometric adapter. The generic cover producer is isolated here;
Main discharges it with Claude's actual proven theorem. -/
theorem localTrackCompactCover_of_chartCover
    (hcover:chartCompactPieceCoverTarget) : localTrackCompactCoverTarget := by
  intro T w b K hK hsub
  letI:=lChartedSpace (ieFamily T (T.children 1 w).1)
  letI:=lIsManifold (ieFamily T (T.children 1 w).1)
  let φ:=lChartDiffeo (ieFamily T (T.children 1 w).1) (branchIndex T w b)
  have hsrc : ∀z∈K,branchPlaneCoord T w b z∈φ.source := by
    intro z hz
    obtain ⟨ht0,ht1,hr0,hr1,hr⟩:=hsub hz
    have ht2:z.re<1:=by norm_num [t₁] at ht1; linarith
    have ht:z.re∈I:=⟨ht0.le,ht2.le⟩
    rw [ThreeStageSmoothAtlas.lChartDiffeo_source]
    exact branch_mem_wSrc T w b ⟨z.re,ht⟩ z.im ht0 ht2 hr0 hr1 hr
  obtain ⟨n,e,L,he,hL,hloc⟩:=hcover (ieSet T (T.children 1 w).1) φ
    (branchPlaneCoord T w b) (branchPlaneCoord_contDiff T w b) K hK hsrc
  have hactual:∀z∈K,∀ht:z.re∈I,∀hc:z.re≤t₁,
      ∃i,z∈L i ∧ e i z=truncC3Map T w (Sum.inr ⟨(⟨z.re,ht⟩,
        radialSource (T.kinkCount 2 w) (T.sign 1 (T.children 1 w).1 (T.children 1 w).2) z.im),hc⟩) := by
    intro z hz ht hc
    obtain ⟨ht0,_,hr0,hr1,hr⟩:=hsub hz
    obtain ⟨i,hi,hie⟩:=hloc z hz
    refine ⟨i,hi,hie.trans ?_⟩
    exact branch_trunc_readout T w b ⟨z.re,ht⟩ z.im ht0 hc hr0 hr1 hr
  refine ⟨n,e,L,he,hL,hactual,?_⟩
  rintro y ⟨z,hz,ht,hc,rfl⟩
  obtain ⟨i,hi,hie⟩:=hactual z hz ht hc
  exact mem_iUnion.mpr ⟨i,⟨z,hi,hie⟩⟩
end Poincare4D.ActualLocalTrackCompactCover
#print axioms Poincare4D.ActualLocalTrackCompactCover.localTrackCompactCover_of_chartCover
