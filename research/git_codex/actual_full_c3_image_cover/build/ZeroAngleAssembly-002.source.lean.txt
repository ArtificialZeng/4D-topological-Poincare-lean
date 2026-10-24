import FullC3CoverCore
import OutsideZeroCore
import PositiveLocalZeroMain
import NegativeLocalZeroMain
import JunctionTrackTarget
import PositiveCylinderMain
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option linter.style.haveILetI false
namespace Poincare4D.ActualFullC3ImageCover
open Set Metric Topology unitInterval
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (loopCircle)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas (jTau lChartedSpace lIsManifold)
open ThreeStageSmoothAtlas.Incoming (ieSet ieFamily)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualTruncatedThirdCoreIncidence (truncC3Map t₁)

/-- All zero-angle inputs except the two actual junction neighborhoods are now
supplied by proved original geometric producers. -/
theorem zeroAngleCover_of_junction
    (hj : ActualJunctionTrackPieceCover.junctionTrackPieceCoverTarget) : zeroAngleCoverInput := by
  intro T hT w τ₀ hτ₀
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  by_cases h0 : τ₀ = 0
  · subst τ₀
    obtain ⟨δ,hδ,_hδt,_hδ8,n,e,K,he,hK,hcover⟩ := hj T hT w false
    exact ⟨δ,hδ,n,e,K,he,hK,by simpa only [jTau, Bool.false_eq_true, ite_false] using hcover⟩
  by_cases hhalf : τ₀ = 1/2
  · subst τ₀
    obtain ⟨δ,hδ,_hδt,_hδ8,n,e,K,he,hK,hcover⟩ := hj T hT w true
    exact ⟨δ,hδ,n,e,K,he,hK,by simpa only [jTau, ite_true] using hcover⟩
  by_cases h1 : τ₀ = 1
  · subst τ₀
    obtain ⟨δ,hδ,_hδt,_hδ8,n,e,K,he,hK,hcover⟩ := hj T hT w false
    refine ⟨δ,hδ,n,e,K,he,hK,?_⟩
    intro t htδ τ hτ ht
    have ha : |(τ-1)-jTau false| ≤ δ := by simpa only [jTau, Bool.false_eq_true, ite_false, sub_zero] using hτ
    have hc := hcover t htδ (τ-1) ha ht
    have hperiod : ((τ-1 : ℝ) : loopCircle) = (τ : loopCircle) := by simp
    simpa only [hperiod] using hc
  by_cases hh : τ₀ < 1/2
  · have hτ : τ₀ ∈ Ioo (0 : ℝ) (1/2) := ⟨lt_of_le_of_ne hτ₀.1 (Ne.symm h0), hh⟩
    cases hk : T.sign 1 (T.children 1 w).1 (T.children 1 w).2 with
    | false =>
      obtain ⟨δ,hδ,_hδt,_hδa,_hδb,n,e,K,he,hK,hcover⟩ :=
        ActualPositiveLocalZeroCover.positiveLocalZeroCoverTarget_holds T hT w hk τ₀ hτ
      exact ⟨δ,hδ,n,e,K,he,hK,hcover⟩
    | true =>
      obtain ⟨δ,hδ,_hδt,_hδa,_hδb,n,e,K,he,hK,hcover⟩ :=
        ActualNegativeLocalZeroCover.negativeLocalZeroCoverTarget_holds T hT w hk τ₀ hτ
      exact ⟨δ,hδ,n,e,K,he,hK,hcover⟩
  · have hτ : τ₀ ∈ Ioo (1/2 : ℝ) 1 := ⟨lt_of_le_of_ne (le_of_not_gt hh) (Ne.symm hhalf), lt_of_le_of_ne hτ₀.2 h1⟩
    obtain ⟨δ,hδ,_hδt,n,e,K,he,hK,hcover⟩ := outsideZeroCoverTarget_holds T w τ₀ hτ
    exact ⟨δ,hδ,n,e,K,he,hK,hcover⟩

/-- Only the explicit FULL original junction-neighborhood input remains.
The whole positive-time cylinder, whole child and both-sign local zero arcs
are supplied by their actual compiled producers. -/
theorem fullC3ImageCover_of_junction
    (hj : ActualJunctionTrackPieceCover.junctionTrackPieceCoverTarget) : fullC3ImageCoverTarget :=
  fullC3ImageCover_of_inputs (zeroAngleCover_of_junction hj)
    ActualPositiveTimeCylinderCover.positiveTimeCylinderCoverTarget_holds
end Poincare4D.ActualFullC3ImageCover
#print axioms Poincare4D.ActualFullC3ImageCover.zeroAngleCover_of_junction
#print axioms Poincare4D.ActualFullC3ImageCover.fullC3ImageCover_of_junction
