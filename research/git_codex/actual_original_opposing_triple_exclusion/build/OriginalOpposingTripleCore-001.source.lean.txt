import OriginalOpposingTripleTarget
import ProtectedCrossingTripleCore
import ProtectedCrossingHomotopy

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalOpposingTripleExclusion
open Set Function Filter Topology Metric
open scoped Manifold ContDiff Classical
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ActualOriginalC3TransverseAssembly
open ActualTruncatedThirdCoreIncidence (truncC3Map t₁)
open ActualThirdCoreTrack ActualPhaseLiftCompression
open ActualOriginalTorusCompactIncidence (unitTorus)
open ActualOriginalImmersionCapPair (OriginalImmersionWitness)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualImmersionSelfPairs ActualFiniteTripleExclusion
open ActualOriginalOpposingSelfTransversality (protected_crossing_homotopy_trans)

/-- Refine the actual original opposing disk while retaining the SAME original
extension F and the ENTIRE original witness. All genericity/closed obstacle/
protected injectivity/homotopy-control inputs are discharged here. -/
theorem originalOpposingTripleFromWitnessTarget_holds : originalOpposingTripleFromWitnessTarget := by
  intro T hT w
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  letI := lIsManifold (ieFamily T (T.children 1 w).1)
  intro F g0 hOld hOldTrans
  let R := (1+t₁)*FiniteKinkPorts.outerRadius (T.kinkCount 2 w)
  let p := (originalDiskGluing T w (originalHit T w) : ℂ)
  let c := ieMarkedChart T (T.children 1 w).1 hT (T.children 1 w).2
  let neg := T.sign 1 (T.children 1 w).1 (T.children 1 w).2
  let K : Set ℂ := OriginalExpandedDisk T w
  let E := c.toPartialEquiv '' unitTorus
  rcases hOld with ⟨hF,hGlue,hRange,hg0,hRank0,hInt0,hCont0,
    r0,hr0,hr0K,hGerm0,C0,hC0,hCS0,hFar0,H0,hEnds0,hFixed0,hOutside0,
    hAll0,_hAllOriginal0,hEndOriginal0,_hNative0⟩
  have hR : 0<R := mul_pos (by norm_num [t₁]) (FiniteKinkPorts.outerRadius_pos _)
  have hE : IsClosed E :=
    (ActualOriginalTorusCompactIncidence.torusCompactIncidenceTarget_holds T hT w).2.1
  have hInc0 : ∀ z∈closedBall (0:ℂ) R, g0 z∈E ↔ z=p := by
    intro z hz
    rw [←(hEnds0 z).2]
    exact hAll0 1 z hz
  obtain ⟨g,hg,hRank,hIntK,ht,hNo,hpairs,hinv,himages,r,hr,hrr0,hrK,hGerm,
    C1,hC1,hCS1,hFar1,H1,hEnds1,hFixed1,hOutside1,hAll1⟩ :=
    protectedCrossingTripleTarget_holds (ieSet T (T.children 1 w).1)
      g0 hg0 R hR p r0 hr0 hr0K hRank0 (fun z _ => hInt0 z) hOldTrans E hE hInc0
  have hgCont : Continuous g := hg.continuous
  have hgInt (z : ℂ) : JFour.IsInteriorPoint (g z) :=
    lIsInteriorPoint (ieFamily T (T.children 1 w).1) (g z)
  have hGermF : g =ᶠ[𝓝 p] F := hGerm.trans hGerm0
  obtain ⟨H,hEnds,hFixed,hOutside,hAll⟩ := protected_crossing_homotopy_trans
    F g0 g hF hCont0 hgCont p r0 r R hrr0 K E
    H0 H1 hEnds0 hEnds1 hFixed0 hFixed1 hOutside0 hOutside1 hAll0 hAll1
  have hg0p : g0 p=F p :=
    (hEnds0 p).2.symm.trans (hFixed0 1 p (mem_closedBall_self hr0.le))
  have hAllOriginal (t : unitInterval) :
      OriginalSingleTorusIncidence c (crossingAngles neg).1 (-(crossingAngles neg).2)
        (fun y : OriginalExpandedDisk T w => H (t,(y:ℂ)))
        (originalDiskGluing T w (originalHit T w)) := by
    have hpfix : H (t,p)=F p := hFixed t p (mem_closedBall_self hr.le)
    refine ⟨hpfix.trans (hg0p.symm.trans hEndOriginal0.1),?_⟩
    intro q hq1 hq2 y heq
    have hyE : H (t,(y:ℂ))∈E := ⟨q,⟨hq1,hq2⟩,heq⟩
    have hy : (y:ℂ)=p := (hAll t y y.property).mp hyE
    have hyy : y=originalDiskGluing T w (originalHit T w) := Subtype.ext hy
    have hq : c.toPartialEquiv q=g0 p := by
      exact heq.trans ((congrArg (fun z : ℂ => H (t,z)) hy).trans
        (hpfix.trans hg0p.symm))
    have hOriginalQ := hEndOriginal0.2 q hq1 hq2
      (originalDiskGluing T w (originalHit T w)) hq
    exact ⟨hOriginalQ.1,hyy⟩
  have hEndOriginal :
      OriginalSingleTorusIncidence c (crossingAngles neg).1 (-(crossingAngles neg).2)
        (fun y : OriginalExpandedDisk T w => g (y:ℂ))
        (originalDiskGluing T w (originalHit T w)) := by
    have hFun : (fun y : OriginalExpandedDisk T w => H (1,(y:ℂ))) =
        (fun y : OriginalExpandedDisk T w => g (y:ℂ)) :=
      funext (fun y => (hEnds y).2)
    rw [←hFun]
    exact hAllOriginal 1
  obtain ⟨ψ,hSource,hCentre,hFormula,hDet,hTransport⟩ :=
    ActualOriginalNativeGermTransport.originalNativeGermTransportTarget_holds T hT w F hGlue
  obtain ⟨hNative,hDiff,hTrans⟩ := hTransport g hGermF
  refine ⟨g,?_,ht,hNo,hpairs,hinv,himages⟩
  exact ⟨hF,hGlue,hRange,hg,hRank,hgInt,hgCont,r,hr,hrK,hGermF,
    C0∪C1,hC0.union hC1,union_subset hCS0 hCS1,
    (fun z hz => (hFar1 z (fun h => hz (Or.inr h))).trans (hFar0 z (fun h => hz (Or.inl h)))),
    H,hEnds,hFixed,hOutside,hAll,hAllOriginal,hEndOriginal,
    ψ,hSource,hCentre,hFormula,hDet,hNative,hDiff,hTrans⟩

end Poincare4D.ActualOriginalOpposingTripleExclusion
#print axioms Poincare4D.ActualOriginalOpposingTripleExclusion.originalOpposingTripleFromWitnessTarget_holds
