import PairedCapCore
import ThirdCoreNativeMain
import C3LocalChart
import OriginalC3Germ
import TruncC3CanonicalIncidence
import RetainedUnitCore

/-! # CL-ACTUAL-C3-PAIRED-CAP-LEDGER: the original-data instantiation

The instantiation is root's `OriginalC3AssemblyMain` (`5478f334b`) unchanged, with this scope's retaining core in place
of root's core:
- the local source chart `c3LocalSourceChartTarget_holds` (`ec1455a02`);
- the germ `original_chart_germ` and the native track `thirdCoreNativeTarget_holds` (`ed153414f`);
- the canonical incidence `truncC3Map_single_torus_incidence` (`2a5a5f3eb`), with the beta conversion;
- the SAME literal `truncC3Map`.

The retained unit comes from root's `native_transverse_unit` (`8f2e2d618`), applied to the SAME retained pair.

`pairedCapLedger_retains_nativeUnit` checks that root's `originalC3NativeUnitTarget` follows by forgetting the new
conjuncts. `paired_cap_incidence_opposite_signs` is a named consumer: for each lower-cap incidence `x` and EVERY
opposing derivative matrix `B`, the reflected incidence `H x` has the same opposing parameter and the opposite local
sign. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option linter.style.haveILetI false
namespace Poincare4D.ActualC3PairedCapLedger
open Set Metric Function Filter Topology unitInterval
open scoped Manifold ContDiff
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open ActualIncomingJointCollar ActualCompressionCapPairing ActualCompressionWholeImage ActualCompressionCapSign
open ActualPhaseLiftCompression ActualThirdCoreTrack
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualTruncatedThirdCoreIncidence (TruncatedC3Source truncC3Map t₁)
open ActualOriginalC3TransverseAssembly (originalHit chartedC3 nativeIntersectionMatrix nativeIntersectionCoefficient)

/-- **The frozen target holds.** -/
theorem originalC3PairedCapLedgerTarget_holds : originalC3PairedCapLedgerTarget := by
  intro T hT w
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  letI := lIsManifold (ieFamily T (T.children 1 w).1)
  let negative := T.sign 1 (T.children 1 w).1 (T.children 1 w).2
  let u := (crossingAngles negative).1
  let β := -(crossingAngles negative).2
  let c := ieMarkedChart T (T.children 1 w).1 hT (T.children 1 w).2
  dsimp only
  intro δ ρ hδ0 hδ hρ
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
  obtain ⟨d,ε,a,b,θ,ell,hε,hεR,hερ,ha,hab,hbh,hd,hsm,hrank,hln,hun,hdrank,hcol,hpair,hlo,hup,hnull,
    hlu,hnf,hinv,hH,p,hpn,hpy,hn,hts,hledger⟩ :=
    compactLocalPairedCap T hT (T.children 1 w).1 (T.children 1 w).2 u β δ ρ hδ0 hδ hρ
      (TruncatedC3Source T w t₁) (truncC3Map T w) (originalHit T w) (chartedC3 T w χ) nativeCrossing
      (ActualTruncatedThirdCoreIncidence.continuous_truncC3Map T w) hi ht
  have hu := ActualOriginalC3TransverseAssembly.native_transverse_unit _ (chartedC3 T w χ) p nativeCrossing hts
  exact ⟨χ,hs,hcross,hform,hg,hmd,hi,d,ε,a,b,θ,ell,hε,hεR,hερ,ha,hab,hbh,hd,hsm,hrank,hln,hun,
    hdrank,hcol,hpair,hlo,hup,hnull,hlu,hnf,hinv,hH,p,hpn,hpy,hn,hts,hu.1,hu.2,hledger⟩

/-- The frozen literal raw consumer, applied to the real producer. -/
theorem originalC3PairedCapLedger_exact : originalC3PairedCapLedgerTarget :=
  originalC3PairedCapLedgerExactRaw originalC3PairedCapLedgerTarget_holds

/-- The new target is a STRENGTHENING: root's native-unit target follows by forgetting the new conjuncts. -/
theorem pairedCapLedger_retains_nativeUnit (h : originalC3PairedCapLedgerTarget) :
    ActualOriginalC3TransverseAssembly.originalC3NativeUnitTarget := by
  intro T hT w
  letI := lChartedSpace (ieFamily T (T.children 1 w).1)
  letI := lIsManifold (ieFamily T (T.children 1 w).1)
  dsimp only
  intro δ ρ hδ0 hδ hρ
  obtain ⟨χ,hs,hcross,hform,hg,hmd,hi,d,ε,a,b,θ,ell,hε,hεR,hερ,ha,hab,hbh,hd,hsm,hrank,hln,hun,
    -,-,hpair,-,-,-,-,-,-,-,p,hpn,hpy,hn,hts,hdet,hcoef,hledger⟩ := h T hT w δ ρ hδ0 hδ hρ
  exact ⟨χ,hs,hcross,hform,hg,hmd,hi,d,ε,a,b,θ,ell,hε,hεR,hερ,ha,hab,hbh,hd,hsm,hrank,hln,hun,
    hpair,p,hpn,hpy,hn,hts,hdet,hcoef,hledger⟩

/-- A named consumer for every opposing derivative matrix `B`. If the reflection law holds on the caps, every
lower-cap incidence `x` of `S` with ANY opposing map `f` is paired with `H x`, which has the SAME opposing source
parameter and the SAME ambient point. The two retained outward-positive frames have OPPOSITE local signs against
`B`. -/
theorem paired_cap_incidence_opposite_signs {X Y : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [TopologicalSpace Y] {ε : ℝ}
    (S : CellBoundary 3 → X) (f : Y → X) (hpair : ∀ q, q∈lowerCore ε → SignedPair S q)
    (x : ↥(capIncidences (lowerCore ε) S f)) (B : Matrix (Fin 4) (Fin 2) ℝ) :
    let H := capIncidenceHomeomorph S f (reflect_law_of_signed_pairs S hpair)
    (H x).val.2=x.val.2 ∧ S (H x).val.1=f x.val.2 ∧
    ∃ uw uw' : E2 × E2,
      positiveFrame x.val.1 uw.1 uw.2 ∧ positiveFrame (H x).val.1 uw'.1 uw'.2 ∧
      ActualIntersectionSign.localSign (frameMatrix (mfderiv 𝓘(ℝ,E2) JFour S (H x).val.1) uw'.1 uw'.2) B =
        -ActualIntersectionSign.localSign (frameMatrix (mfderiv 𝓘(ℝ,E2) JFour S x.val.1) uw.1 uw.2) B := by
  intro H
  obtain ⟨hv,hS⟩ := capIncidenceHomeomorph_parameters S f (reflect_law_of_signed_pairs S hpair) x
  obtain ⟨u,w,u',w',hf,hf',-,-,-,hsign⟩ := hpair x.val.1 x.property.1
  have h1 : (H x).val.1=capReflect x.val.1 := congrArg Prod.fst hv
  have h2 := congrArg Prod.snd hv
  refine ⟨h2,hS.trans x.property.2,(u,w),(u',w'),hf,h1 ▸ hf',?_⟩
  rw [h1]
  exact hsign B

end Poincare4D.ActualC3PairedCapLedger

#print axioms Poincare4D.ActualC3PairedCapLedger.originalC3PairedCapLedgerTarget_holds
#print axioms Poincare4D.ActualC3PairedCapLedger.pairedCapLedger_retains_nativeUnit
#print axioms Poincare4D.ActualC3PairedCapLedger.paired_cap_incidence_opposite_signs
