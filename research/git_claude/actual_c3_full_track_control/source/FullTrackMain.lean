import FullTrackCore
import TailAnnulus
import PairedCapMain

/-! # Stage 2: the SAME-witness full-tail consumer

This is my `PairedCapMain` instantiation (`e68dc8c79`) unchanged, except for the radius:
- the Stage 1 radius `r` (`tailAvoidingAnnulusTarget_holds`) is obtained FIRST;
- the ONE sphere is then chosen by `compactLocalFullTrack` with the requested radius `min ρ r`, so `ε < r`.

Every non-cap point of THAT sphere is a chart point on the `r`-annulus (`two_lift_chart_or_cap`). Hence it avoids the
WHOLE original tail `1/4 ≤ t ≤ 1` in the ORIGINAL `BlockUnion T`.

`fullTrack_retains_pairedCapLedger` checks that the old target follows by forgetting clause (6). -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option linter.style.haveILetI false
namespace Poincare4D.ActualC3FullTrackControl
open Set Metric Function Filter Topology unitInterval
open scoped Manifold ContDiff
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open ActualIncomingJointCollar ActualCompressionCapPairing ActualCompressionWholeImage ActualCompressionCapSign
open ActualPhaseLiftCompression ActualThirdCoreTrack ActualC3PairedCapLedger
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualTruncatedThirdCoreIncidence (TruncatedC3Source truncC3Map t₁)
open ActualOriginalC3TransverseAssembly (originalHit chartedC3 nativeIntersectionMatrix nativeIntersectionCoefficient)

/-- **The frozen target holds.** -/
theorem originalC3FullTrackTarget_holds : originalC3FullTrackTarget := by
  intro T hT w
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  letI := lIsManifold (ieFamily T (T.children 1 w).1)
  let negative := T.sign 1 (T.children 1 w).1 (T.children 1 w).2
  let u := (crossingAngles negative).1
  let β := -(crossingAngles negative).2
  let c := ieMarkedChart T (T.children 1 w).1 hT (T.children 1 w).2
  dsimp only
  intro δ ρ hδ0 hδ hρ
  -- Stage 1 FIRST: the actual tail-avoiding annulus radius of the SAME marked chart
  obtain ⟨r,hr0,-,hr⟩ := tailAvoidingAnnulusTarget_holds T hT w
  obtain ⟨χ,hs,hcross,hform,hcomp⟩ := ActualC3LocalSourceChart.c3LocalSourceChartTarget_holds T hT w
  have hg : chartedC3 T w χ =ᶠ[𝓝 nativeCrossing] nativeTrack c negative :=
    ActualOriginalC3TransverseAssembly.original_chart_germ T hT w χ hs hcomp
  obtain ⟨hnd,hnt,-⟩ := thirdCoreNativeTarget_holds T hT w
  have hmd : MDifferentiableAt 𝓘(ℝ,E2) JFour (chartedC3 T w χ) nativeCrossing :=
    hnd.congr_of_eventuallyEq hg
  have ht : NativeSheetTransverse 𝓘(ℝ,ℝ × ℝ) 𝓘(ℝ,E2)
      (originalTorusPatch c u β) (chartedC3 T w χ) 0 nativeCrossing :=
    ActualOriginalC3TransverseAssembly.native_transverse_congr_germ 𝓘(ℝ,ℝ × ℝ) (originalTorusPatch c u β)
      (nativeTrack c negative) (chartedC3 T w χ) 0 nativeCrossing hg hnt
  have hb : ActualTruncatedThirdCoreIncidence.betaPt negative=β := by
    apply Circle.ext
    have hh := congrArg (fun z : ℂ => -z) (ActualTruncatedThirdCoreIncidence.neg_betaPt negative)
    simpa only [β,Circle.coe_neg,neg_neg] using hh
  have hi : OriginalSingleTorusIncidence c u β (truncC3Map T w) (originalHit T w) := by
    have hh := ActualTruncatedThirdCoreIncidence.truncC3Map_single_torus_incidence T hT w
    change OriginalSingleTorusIncidence c u (ActualTruncatedThirdCoreIncidence.betaPt negative)
      (truncC3Map T w) (originalHit T w) at hh
    rwa [hb] at hh
  -- ONE sphere, chosen AFTER r, with requested radius min ρ r
  obtain ⟨d,ε,a,b,θ,ell,hε,hεR,hεmin,ha,hab,hbh,hd,hsm,hrank,hln,hun,hdrank,hcol,hpair,hlo,hup,hnull,
    hlu,hnf,hinv,hH,hcover,p,hpn,hpy,hn,hts,hledger⟩ :=
    compactLocalFullTrack T hT (T.children 1 w).1 (T.children 1 w).2 u β δ (min ρ r) hδ0 hδ (lt_min hρ hr0)
      (TruncatedC3Source T w t₁) (truncC3Map T w) (originalHit T w) (chartedC3 T w χ) nativeCrossing
      (ActualTruncatedThirdCoreIncidence.continuous_truncC3Map T w) hi ht
  have hερ : ε<ρ := hεmin.trans_le (min_le_left _ _)
  have hεr : ε<r := hεmin.trans_le (min_le_right _ _)
  -- every NON-CAP point is a chart point on the r-annulus, hence avoids the whole original tail
  have htail : ∀ (q : CellBoundary 3) (t : I) (ζ : ActualTruncatedThirdCoreIncidence.ThirdCircle T w),
      q∉lowerCore ε ∪ upperCore ε → (1/4 : ℝ)≤(t : ℝ) →
      fVal T (T.children 1 w).1 (twoLiftCompressionMap c d ε β θ ell q)≠thirdCoreTrack T w t ζ := by
    intro q t ζ hq ht
    rcases hcover r hεr q with hc | ⟨z,hz,hSz⟩
    · exact absurd hc hq
    · rw [hSz]
      exact (hr z hz).2 t ζ ht
  have hu := ActualOriginalC3TransverseAssembly.native_transverse_unit _ (chartedC3 T w χ) p nativeCrossing hts
  exact ⟨χ,hs,hcross,hform,hg,hmd,hi,d,ε,a,b,θ,ell,hε,hεR,hερ,ha,hab,hbh,hd,hsm,hrank,hln,hun,
    hdrank,hcol,hpair,hlo,hup,hnull,hlu,hnf,hinv,hH,htail,p,hpn,hpy,hn,hts,hu.1,hu.2,hledger⟩

/-- The frozen literal raw consumer, applied to the real producer. -/
theorem originalC3FullTrack_exact : originalC3FullTrackTarget :=
  originalC3FullTrackExactRaw originalC3FullTrackTarget_holds

/-- The new target is a STRENGTHENING: my paired cap ledger follows by forgetting clause (6). -/
theorem fullTrack_retains_pairedCapLedger (h : originalC3FullTrackTarget) : originalC3PairedCapLedgerTarget := by
  intro T hT w
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  letI := lIsManifold (ieFamily T (T.children 1 w).1)
  dsimp only
  intro δ ρ hδ0 hδ hρ
  obtain ⟨χ,hs,hcross,hform,hg,hmd,hi,d,ε,a,b,θ,ell,hε,hεR,hερ,ha,hab,hbh,hd,hsm,hrank,hln,hun,
    hdrank,hcol,hpair,hlo,hup,hnull,hlu,hnf,hinv,hH,-,p,hpn,hpy,hn,hts,hdet,hcoef,hledger⟩ := h T hT w δ ρ hδ0 hδ hρ
  exact ⟨χ,hs,hcross,hform,hg,hmd,hi,d,ε,a,b,θ,ell,hε,hεR,hερ,ha,hab,hbh,hd,hsm,hrank,hln,hun,
    hdrank,hcol,hpair,hlo,hup,hnull,hlu,hnf,hinv,hH,p,hpn,hpy,hn,hts,hdet,hcoef,hledger⟩

end Poincare4D.ActualC3FullTrackControl

#print axioms Poincare4D.ActualC3FullTrackControl.originalC3FullTrackTarget_holds
#print axioms Poincare4D.ActualC3FullTrackControl.fullTrack_retains_pairedCapLedger
