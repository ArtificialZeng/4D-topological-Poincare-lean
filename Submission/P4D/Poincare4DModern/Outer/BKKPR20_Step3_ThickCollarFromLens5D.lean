import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_ParabolicCompression5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_ThickLensComposition5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! A thin ambient Whitney-circle chart on two embedded original sheets
produces a thick Whitney collar of the required rectangular model, by exact
capture followed by the Euclidean sheet-preserving squeeze. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped ContDiff Manifold

/-- The local collar assembly on an actual physical pair of Whitney arcs.
`A` is the belt (flat) sheet and `B` the attaching (arch) sheet.
The boundary-capture hypotheses are supplied by physical Whitney arcs: at
a point of the boundary on an original sheet the point belongs to its arc. -/
theorem exists_step3_thickCollar_of_thin_lens
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
    {A B K U : Set M} {a b : Euc 2 → M}
    (hA : IsClosed A) (hB : IsClosed B)
    (ha : Set.range a ⊆ A) (hb : Set.range b ⊆ B)
    (haopen : Topology.IsOpenEmbedding (fun u => (⟨a u,ha ⟨u,rfl⟩⟩ : A)))
    (hbopen : Topology.IsOpenEmbedding (fun u => (⟨b u,hb ⟨u,rfl⟩⟩ : B)))
    {ρ : ℝ} (hρ : 0 < ρ) {Φ : Euc4 → M}
    (hsm : ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ Φ
      (Metric.thickening ρ parabLensBdry4D))
    (hinj : Set.InjOn Φ (Metric.thickening ρ parabLensBdry4D))
    (hbij : ∀ z ∈ Metric.thickening ρ parabLensBdry4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ z) ∘ Φ) z))
    (hsub : Φ '' Metric.thickening ρ parabLensBdry4D ⊆ U)
    (hF : ∀ s t : ℝ, |s| ≤ 1+ρ/4 → |t| < ρ/4 →
      Φ (parabSheetF (WithLp.toLp 2 ![s,t])) = a (WithLp.toLp 2 ![s,t]))
    (hG : ∀ t s : ℝ, |s| ≤ 1+ρ/4 → |t| < ρ/4 →
      Φ (parabSheetG (WithLp.toLp 2 ![t,s])) = b (WithLp.toLp 2 ![t,s]))
    (hK : K ⊆ Φ '' parabLensBdry4D)
    (hboundaryA : ∀ z ∈ parabLensBdry4D, Φ z ∈ A →
      ∃ s : ℝ, |s|≤1 ∧ Φ z = a (WithLp.toLp 2 ![s,(0:ℝ)]))
    (hboundaryB : ∀ z ∈ parabLensBdry4D, Φ z ∈ B →
      ∃ s : ℝ, |s|≤1 ∧ Φ z = b (WithLp.toLp 2 ![(0:ℝ),s])) :
    ∃ φ : Euc4 → M,
      ContMDiffOn (𝓘(ℝ,Euc4)) (𝓘(ℝ,Euc4)) ∞ φ whitneyModelOuterThickOpen ∧
      Topology.IsOpenEmbedding (fun x : whitneyModelOuterThickOpen => φ x.1) ∧
      (∀ x ∈ whitneyModelOuterThickOpen,
        Function.Bijective (fderiv ℝ (chartAt Euc4 (φ x) ∘ φ) x)) ∧
      φ '' whitneyModelOuterThickOpen ⊆ U ∧ K ⊆ φ '' whitneyModelOuterCollar ∧
      B ∩ (φ '' whitneyModelOuterThickOpen) =
        φ '' {z ∈ whitneyModelOuterThickOpen | z 1 = 2 - 2*z 0^2 ∧ z 3 = 0} ∧
      A ∩ (φ '' whitneyModelOuterThickOpen) =
        φ '' {z ∈ whitneyModelOuterThickOpen | z 1 = 1 ∧ z 2 = 0} := by
  obtain ⟨ρ',hρ',hρle,hcapA,hcapB⟩ := exists_step3_exact_lensCapture
    hA hB ha hb haopen hbopen hρ hsm hinj hF hG hboundaryA hboundaryB
  obtain ⟨f,hfc,hfi,hfb,hfsub,hFiff,hGiff,hfcover,hfstrip⟩ :=
    exists_sheetPreserving_thickCollar_compress_4d hρ'
  have hc : whitneyModelOuterThickOpen ⊆ whitneyThickCompactCarrier :=
    subset_closure.trans closure_whitneyModelOuterThickOpen_sub_compactCarrier
  exact step3_thickCollar_of_compression ha hb hρ hρ' hρle hsm hinj hbij hsub hF hG
    hcapA hcapB hK f hfc hfi hfb ((Set.image_mono hc).trans hfsub) hFiff hGiff
      (fun z hz => hfstrip z (hc hz)) hfcover

#print axioms exists_step3_thickCollar_of_thin_lens

end Poincare4DModern.Outer
