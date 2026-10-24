import OriginalImmersionTarget
import ProtectedDiskMain

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualOriginalControlledImmersion
open Set Metric Function Filter Topology
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ActualOriginalC3TransverseAssembly
open ActualTruncatedThirdCoreIncidence (truncC3Map t₁)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualThirdCoreTrack ActualPhaseLiftCompression
open ActualOriginalTorusCompactIncidence (unitTorus torusCompactIncidenceTarget)
open ManifoldRelativeImmersion (IPlane JFour)

theorem originalControlledImmersion_of_torus
    (hTorus : torusCompactIncidenceTarget) : originalControlledImmersionTarget := by
  intro T hT w
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  letI := lIsManifold (ieFamily T (T.children 1 w).1)
  let R := (1+t₁)*FiniteKinkPorts.outerRadius (T.kinkCount 2 w)
  let z0 := (originalDiskGluing T w (originalHit T w) : ℂ)
  let c := ieMarkedChart T (T.children 1 w).1 hT (T.children 1 w).2
  let neg := T.sign 1 (T.children 1 w).1 (T.children 1 w).2
  let E := c.toPartialEquiv '' unitTorus
  have hR : 0<R := mul_pos (by norm_num [t₁]) (FiniteKinkPorts.outerRadius_pos _)
  obtain ⟨F,hF,hGlue,hRange,_hOutside,hInt,hExt⟩ :=
    ActualOriginalDiskFoldback.originalAmbientExtensionTarget_holds T w
  obtain ⟨V,hV,hzV,hVK,hLocal⟩ :=
    ActualOriginalC3ProtectedGerm.originalC3ProtectedGermTarget_holds T hT w F hGlue
  obtain ⟨_hEc,hE,_hzK,hFor⟩ := hTorus T hT w
  obtain ⟨hInc,hOriginal,_hAvoid⟩ := hFor F hGlue
  obtain ⟨d,hd,hRank,hdInt,hdCont,r,hr,hrV,C,hC,hCS,hGerm,H,hEnds,hFixed,hOutside,hAll⟩ :=
    ActualProtectedDiskImmersion.protectedDiskImmersionTarget_holds _ F hF R hR z0
      (hVK hzV) V hV hzV hVK hInt hExt hLocal E hE hInc
  have hdGerm : d =ᶠ[𝓝 z0] F := by
    filter_upwards [Metric.ball_mem_nhds z0 hr] with z hz
    exact ((hEnds z).2).symm.trans (hFixed 1 z (ball_subset_closedBall hz))
  have hAllOriginal (t : unitInterval) :
      OriginalSingleTorusIncidence c (crossingAngles neg).1 (-(crossingAngles neg).2)
        (fun y : OriginalExpandedDisk T w => H (t,(y:ℂ)))
        (originalDiskGluing T w (originalHit T w)) := by
    have hpfix : H (t,z0)=F z0 := hFixed t z0 (mem_closedBall_self hr.le)
    refine ⟨hpfix.trans hOriginal.1,?_⟩
    intro q hq1 hq2 y heq
    have hyE : H (t,(y:ℂ))∈E := ⟨q,⟨hq1,hq2⟩,heq⟩
    have hy : (y:ℂ)=z0 := (hAll t y y.property).mp hyE
    have hyy : y=originalDiskGluing T w (originalHit T w) := Subtype.ext hy
    have hq : c.toPartialEquiv q=F z0 := by
      exact heq.trans ((congrArg (fun z : ℂ => H (t,z)) hy).trans hpfix)
    have hOriginalQ := hOriginal.2 q hq1 hq2 (originalDiskGluing T w (originalHit T w)) hq
    exact ⟨hOriginalQ.1,hyy⟩
  refine ⟨F,d,hF,hGlue,hRange,hd,hRank,hdInt,hdCont,r,hr,hrV.trans hVK,
    hdGerm,C,hC,hCS,hGerm,H,hEnds,hFixed,hOutside,hAll,hAllOriginal,?_⟩
  have hFun : (fun y : OriginalExpandedDisk T w => H (1,(y:ℂ))) =
      (fun y : OriginalExpandedDisk T w => d (y:ℂ)) := by
    funext y
    exact (hEnds y).2
  rw [← hFun]
  exact hAllOriginal 1
end Poincare4D.ActualOriginalControlledImmersion
#print axioms Poincare4D.ActualOriginalControlledImmersion.originalControlledImmersion_of_torus
