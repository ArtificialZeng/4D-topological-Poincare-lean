import ThirdCoreNativeMain
import C3LocalChartTarget
import CompactLocalCore
import OriginalC3Germ
import TruncC3CanonicalIncidence

/-! The original compact extended C3 and its original local source chart must
refer to ONE specified map. The compact Sum itself is not declared a manifold.
Freedman1982 pp385,388: retained transverse intersection before generic cap work. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.ActualOriginalC3TransverseAssembly
open Set Metric Function Filter Topology unitInterval
open scoped Manifold ContDiff
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open ActualIncomingJointCollar ActualCompressionCapPairing ActualCompressionWholeImage
open ActualPhaseLiftCompression ActualThirdCoreTrack
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualTruncatedThirdCoreIncidence (TruncatedC3Source truncC3Map t₁)

theorem originalC3TransverseAssemblyTarget_holds : originalC3TransverseAssemblyTarget := by
  intro T hT w
  let := lChartedSpace (ieFamily T (T.children 1 w).1)
  let := lIsManifold (ieFamily T (T.children 1 w).1)
  let negative := T.sign 1 (T.children 1 w).1 (T.children 1 w).2
  let u := (crossingAngles negative).1
  let β := -(crossingAngles negative).2
  let c := ieMarkedChart T (T.children 1 w).1 hT (T.children 1 w).2
  dsimp only
  intro δ ρ hδ0 hδ hρ
  obtain ⟨χ,hs,hcross,hform,hcomp⟩ := ActualC3LocalSourceChart.c3LocalSourceChartTarget_holds T hT w
  have hg : chartedC3 T w χ =ᶠ[𝓝 nativeCrossing] nativeTrack c negative :=
    original_chart_germ T hT w χ hs hcomp
  obtain ⟨hnd,hnt,-⟩ := thirdCoreNativeTarget_holds T hT w
  have hmd : MDifferentiableAt 𝓘(ℝ,E2) JFour (chartedC3 T w χ) nativeCrossing :=
    hnd.congr_of_eventuallyEq hg
  have ht : NativeSheetTransverse 𝓘(ℝ,ℝ × ℝ) 𝓘(ℝ,E2)
      (originalTorusPatch c u β) (chartedC3 T w χ) 0 nativeCrossing :=
    native_transverse_congr_germ 𝓘(ℝ,ℝ × ℝ) (originalTorusPatch c u β)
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
  have hmeet : truncC3Map T w (originalHit T w)=chartedC3 T w χ nativeCrossing := by
    dsimp [chartedC3,nativeCrossing]
    rw [ContinuousLinearEquiv.apply_symm_apply,hcross]
    rfl
  refine ⟨χ,hs,hcross,hform,hg,hmd,hi,?_⟩
  exact compactLocalTransverseTarget_holds T hT (T.children 1 w).1
    (T.children 1 w).2 u β δ ρ hδ0 hδ hρ (TruncatedC3Source T w t₁)
    (truncC3Map T w) (originalHit T w) (chartedC3 T w χ) nativeCrossing
    (ActualTruncatedThirdCoreIncidence.continuous_truncC3Map T w) hmd hmeet hi ht

theorem originalC3TransverseAssembly_exact_consumer :
∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2),
    letI := lChartedSpace (ieFamily T (T.children 1 w).1)
    letI := lIsManifold (ieFamily T (T.children 1 w).1)
    let negative := T.sign 1 (T.children 1 w).1 (T.children 1 w).2
    let u := (crossingAngles negative).1
    let β := -(crossingAngles negative).2
    let c := ieMarkedChart T (T.children 1 w).1 hT (T.children 1 w).2
    ∀ (δ ρ : ℝ), 0<δ → δ<Real.pi/4 → 0<ρ →
    ∃ χ : OpenPartialHomeomorph (ℝ × ℝ) (TruncatedC3Source T w t₁),
      (1/8,7/36)∈χ.source ∧ χ (1/8,7/36)=originalHit T w ∧
      (∀ x∈χ.source, 0<x.1 ∧ x.1<1/4 ∧ 1/8<x.2 ∧ x.2<1/4 ∧
        ∃ (h0 : x.1∈I) (h1 : ((⟨x.1,h0⟩:I):ℝ)≤t₁),
          χ x=Sum.inr ⟨(⟨x.1,h0⟩,radialSource (T.kinkCount 2 w) negative x.2),h1⟩) ∧
      (chartedC3 T w χ =ᶠ[𝓝 nativeCrossing] nativeTrack c negative) ∧
      MDifferentiableAt 𝓘(ℝ,E2) JFour (chartedC3 T w χ) nativeCrossing ∧
      OriginalSingleTorusIncidence c u β (truncC3Map T w) (originalHit T w) ∧
      ∃ (d : ℂ→ieSet T (T.children 1 w).1) (ε a b : ℝ) (θ ell : ℝ→ℝ),
        0<ε ∧ ε<TorusNeighborhood.collarWidth/2 ∧ ε<ρ ∧
        0<a ∧ a<b ∧ b<1/2 ∧ ContMDiff IPlane JFour ∞ d ∧
        ContMDiff 𝓘(ℝ,E2) JFour ∞ (twoLiftCompressionMap c d ε β θ ell) ∧
        (∀ p,Injective (mfderiv 𝓘(ℝ,E2) JFour (twoLiftCompressionMap c d ε β θ ell) p)) ∧
        (lowerCore ε).Nonempty ∧ (upperCore ε).Nonempty ∧
        (let S := twoLiftCompressionMap c d ε β θ ell
         (∀ q,q∈lowerCore ε → SignedPair S q) ∧
         ∃ p : CellBoundary 3,p∉lowerCore ε ∪ upperCore ε ∧ S p=truncC3Map T w (originalHit T w) ∧
           NativeNormalTransverse S (originalRadialDisk c u β) p ∧
           NativeSheetTransverse 𝓘(ℝ,E2) 𝓘(ℝ,E2) S (chartedC3 T w χ) p nativeCrossing ∧
           ∀ (q : CellBoundary 3) (y : TruncatedC3Source T w t₁),
             (S q=truncC3Map T w y ∧ q∉lowerCore ε ∪ upperCore ε ↔
               q=p ∧ y=originalHit T w)) :=
  originalC3TransverseAssemblyTarget_holds

end Poincare4D.ActualOriginalC3TransverseAssembly

#print axioms Poincare4D.ActualOriginalC3TransverseAssembly.originalC3TransverseAssemblyTarget_holds
