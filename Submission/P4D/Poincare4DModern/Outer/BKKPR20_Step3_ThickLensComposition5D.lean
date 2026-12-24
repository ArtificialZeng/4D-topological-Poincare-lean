import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_ExactLensCapture5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_OuterCollarsAndDualsBuild5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Composition of a sheet-preserving compression with the ambient
parabolic collar chart. -/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped ContDiff Manifold

/-- A sheet-preserving smooth compression into a captured part of a
parabolic lens chart gives exactly the thick Whitney collar geometry,
including the full derivative and open embedding certificates. -/
theorem step3_thickCollar_of_compression
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {A B K U : Set M} {a b : Euc 2 → M}
    (ha : Set.range a ⊆ A) (hb : Set.range b ⊆ B)
    {ρ ρ' : ℝ} (hρ : 0 < ρ) (hρ' : 0 < ρ') (hρle : ρ' ≤ ρ)
    {Φ : Euc4 → M}
    (hsm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ
      (Metric.thickening ρ parabLensBdry4D))
    (hinj : Set.InjOn Φ (Metric.thickening ρ parabLensBdry4D))
    (hbij : ∀ z ∈ Metric.thickening ρ parabLensBdry4D,
        Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ z) ∘ Φ) z))
    (hsub : Φ '' Metric.thickening ρ parabLensBdry4D ⊆ U)
    (hF : ∀ s t : ℝ, |s| ≤ 1+ρ/4 → |t| < ρ/4 →
      Φ (parabSheetF (WithLp.toLp 2 ![s,t])) = a (WithLp.toLp 2 ![s,t]))
    (hG : ∀ t s : ℝ, |s| ≤ 1+ρ/4 → |t| < ρ/4 →
      Φ (parabSheetG (WithLp.toLp 2 ![t,s])) = b (WithLp.toLp 2 ![t,s]))
    (hcapA : ∀ z ∈ Metric.thickening ρ' parabLensBdry4D, Φ z ∈ A →
      z ∈ Set.range parabSheetF)
    (hcapB : ∀ z ∈ Metric.thickening ρ' parabLensBdry4D, Φ z ∈ B →
      z ∈ Set.range parabSheetG)
    (hK : K ⊆ Φ '' parabLensBdry4D)
    (f : Euc4 → Euc4) (hfc : ContDiff ℝ ∞ f) (hfi : Function.Injective f)
    (hfb : ∀ z, Function.Bijective (fderiv ℝ f z))
    (hfsub : f '' whitneyModelOuterThickOpen ⊆ Metric.thickening ρ' parabLensBdry4D)
    (hFiff : ∀ z, f z ∈ Set.range parabSheetF ↔ z 1 = 1 ∧ z 2 = 0)
    (hGiff : ∀ z, f z ∈ Set.range parabSheetG ↔ z 1 = 2 - 2 * z 0 ^ 2 ∧ z 3 = 0)
    (hfstrip : ∀ z ∈ whitneyModelOuterThickOpen, |f z 1| ≤ 1+ρ'/4 ∧
      |f z 0| < ρ'/4 ∧ |f z 3| < ρ'/4)
    (hfcover : parabLensBdry4D ⊆ f '' whitneyModelOuterCollar) :
    ∃ φ : Euc4 → M,
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ φ whitneyModelOuterThickOpen ∧
      Topology.IsOpenEmbedding (fun x : whitneyModelOuterThickOpen => φ x.1) ∧
      (∀ x ∈ whitneyModelOuterThickOpen,
        Function.Bijective (fderiv ℝ (chartAt Euc4 (φ x) ∘ φ) x)) ∧
      φ '' whitneyModelOuterThickOpen ⊆ U ∧
      K ⊆ φ '' whitneyModelOuterCollar ∧
      B ∩ (φ '' whitneyModelOuterThickOpen) =
        φ '' {z ∈ whitneyModelOuterThickOpen | z 1 = 2 - 2 * z 0 ^ 2 ∧ z 3 = 0} ∧
      A ∩ (φ '' whitneyModelOuterThickOpen) =
        φ '' {z ∈ whitneyModelOuterThickOpen | z 1 = 1 ∧ z 2 = 0} := by
  let φ := Φ ∘ f
  have hfmem : ∀ z ∈ whitneyModelOuterThickOpen,
      f z ∈ Metric.thickening ρ' parabLensBdry4D := fun z hz => hfsub ⟨z,hz,rfl⟩
  have hfmem' : ∀ z ∈ whitneyModelOuterThickOpen,
      f z ∈ Metric.thickening ρ parabLensBdry4D :=
    fun z hz => Metric.thickening_mono hρle _ (hfmem z hz)
  have hφsm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ φ whitneyModelOuterThickOpen :=
    hsm.comp hfc.contMDiff.contMDiffOn hfmem'
  have hφinj : Function.Injective (fun x : whitneyModelOuterThickOpen => φ x.1) :=
    fun x y hx => Subtype.ext (hfi (hinj (hfmem' _ x.2) (hfmem' _ y.2) hx))
  refine ⟨φ,hφsm,isOpenEmbedding_of_continuous_injective_manifold
    isOpen_whitneyModelOuterThickOpen hφsm.continuousOn.restrict hφinj,?_,?_,?_,?_,?_⟩
  · intro x hx
    have hd := hfmem' x hx
    have hAt := hsm.contMDiffAt (Metric.isOpen_thickening.mem_nhds hd)
    have hc : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞
        (chartAt Euc4 (Φ (f x))) (Φ (f x)) :=
      (contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := Φ (f x))).contMDiffAt
        ((chartAt Euc4 (Φ (f x))).open_source.mem_nhds (mem_chart_source _ _))
    have hΦda : DifferentiableAt ℝ (chartAt Euc4 (Φ (f x)) ∘ Φ) (f x) :=
      (contMDiffAt_iff_contDiffAt.mp (hc.comp _ hAt)).differentiableAt (by simp)
    have hfd : DifferentiableAt ℝ f x := hfc.differentiable (by simp) x
    change Function.Bijective (fderiv ℝ ((chartAt Euc4 (Φ (f x)) ∘ Φ) ∘ f) x)
    rw [(hΦda.hasFDerivAt.comp x hfd.hasFDerivAt).fderiv]
    exact (hbij (f x) hd).comp (hfb x)
  · rintro _ ⟨z,hz,rfl⟩
    exact hsub ⟨f z,hfmem' z hz,rfl⟩
  · intro x hx
    obtain ⟨z,hz,hze⟩ := hK hx
    obtain ⟨w,hw,hwe⟩ := hfcover hz
    exact ⟨w,hw,by change Φ (f w) = x; rw [hwe,hze]⟩
  · ext x
    constructor
    · rintro ⟨hx,⟨z,hz,rfl⟩⟩
      exact ⟨z,⟨hz,(hGiff z).mp (hcapB (f z) (hfmem z hz) hx)⟩,rfl⟩
    · rintro ⟨z,⟨hz,hzG⟩,rfl⟩
      obtain ⟨q,hq⟩ := (hGiff z).mpr hzG
      have hi0 : q 0 = f z 0 := congrArg (fun u : Euc4 => u 0) hq
      have hi1 : q 1 = f z 1 := congrArg (fun u : Euc4 => u 1) hq
      obtain ⟨hs,ht,_⟩ := hfstrip z hz
      have hs' : |q 1| ≤ 1+ρ/4 := by rw [hi1]; linarith
      have ht' : |q 0| < ρ/4 := by rw [hi0]; linarith
      have hqvec : (WithLp.toLp 2 ![q 0,q 1] : Euc 2) = q := by
        ext i; fin_cases i <;> rfl
      have hmatch := hG (q 0) (q 1) hs' ht'
      rw [hqvec,hq] at hmatch
      refine ⟨?_,⟨z,hz,rfl⟩⟩
      change Φ (f z) ∈ B
      rw [hmatch]
      exact hb ⟨q,rfl⟩
  · ext x
    constructor
    · rintro ⟨hx,⟨z,hz,rfl⟩⟩
      exact ⟨z,⟨hz,(hFiff z).mp (hcapA (f z) (hfmem z hz) hx)⟩,rfl⟩
    · rintro ⟨z,⟨hz,hzF⟩,rfl⟩
      obtain ⟨q,hq⟩ := (hFiff z).mpr hzF
      have hi0 : q 0 = f z 1 := congrArg (fun u : Euc4 => u 1) hq
      have hi1 : q 1 = f z 3 := congrArg (fun u : Euc4 => u 3) hq
      obtain ⟨hs,_,ht⟩ := hfstrip z hz
      have hs' : |q 0| ≤ 1+ρ/4 := by rw [hi0]; linarith
      have ht' : |q 1| < ρ/4 := by rw [hi1]; linarith
      have hqvec : (WithLp.toLp 2 ![q 0,q 1] : Euc 2) = q := by
        ext i; fin_cases i <;> rfl
      have hmatch := hF (q 0) (q 1) hs' ht'
      rw [hqvec,hq] at hmatch
      refine ⟨?_,⟨z,hz,rfl⟩⟩
      change Φ (f z) ∈ A
      rw [hmatch]
      exact ha ⟨q,rfl⟩

#print axioms step3_thickCollar_of_compression

end Poincare4DModern.Outer
