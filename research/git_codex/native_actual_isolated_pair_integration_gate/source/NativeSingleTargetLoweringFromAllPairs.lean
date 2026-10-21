import NativeSingleTargetLowering
import ActualNativePairCutoff
import NativeBandTrajectoryCutoffRadius

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap.SingleTargetLowering
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open ActualNativeCriticalValueShift CountableMorseSupplier
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {a b : ℝ}
  {crit : Finset (CappedCylinder (U:Set P))}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- Actual all-pairs geometry produces the band-qualified invariant cutoff and
the q-only lowered original Morse function. The old critical set is arbitrary.
The cutoff is the frozen Claude native band supplier c9dbc5c145; the exact g₁
is Rearrange.rearranged g μ σ, and both μ and σ are constructed internally. -/
theorem exists_native_single_target_lowering_of_allPairs
    (D₀ : OriginalMorseData U g f₀ f₁)
    {D : GradientLikeStrip fiveModel g a b crit} (F : RelativeGradientFlow D)
    (hcrit : ∀ x, x∈crit ↔ g x∈Ioo a b ∧ IsCriticalPointAt nativeModel g x)
    (_htan : NativeFlow.TangentToEnds U (toNativeField D.V))
    (hint : ∀ r hr x, x∈(D.chart r hr).χ '' Metric.ball 0 (D.chart r hr).R' →
      nativeModel.IsInteriorPoint x)
    (hinj : Set.InjOn g (crit:Set (CappedCylinder (U:Set P))))
    {ε r' : ℝ} (hε : 0<ε) (_hr'ε : r'^2<ε)
    (hrad : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 24*ε<D.rm r hr^2 ∧ (D.chart r hr).r₀<r')
    (horbit : ∀ p hp q hq, (D.chart p hp).k=1 → (D.chart q hq).k=1 → g p<g q →
      ∀ x∈(D.chart p hp).χ '' {y | morseNorm 5 y<r'}, ∀ t,
        F.flow t x∉(D.chart q hq).χ '' {y | morseNorm 5 y<r'})
    {q : CappedCylinder (U:Set P)} (hq : q∈crit)
    {a₂ b₂ a₃ b₃ y₂ : ℝ} (ha₂ : a≤a₂) (hb₂ : b₂≤b) (h₃ : a₂<a₃ ∧ b₃<b₂)
    (hidx1 : ∀ r hr, g r∈Ioo a₂ b₂ → (D.chart r hr).k=1)
    (hsep : ∀ r hr, g r∉Ioo a₂ b₂ →
      g r+(D.chart r hr).R^2/2+ε<a₂ ∨ b₂+ε<g r-(D.chart r hr).R^2/2)
    (hqI : g q∈Ioo a₂ b₂) (hy₂ : a₃+ε<y₂ ∧ y₂<g q) (hq₃ : g q+ε<b₃)
    {c : ℝ} (hc : c∈Ioo a₂ b₂)
    (hcr : ∀ r∈crit, g r∈Ioo a₂ b₂ → c<g r-ε) :
    ∃ (μ : CappedCylinder (U:Set P)→ℝ) (ρ : ∀ r∈crit, ℝ) (σ : ℝ→ℝ)
      (g₁ : CappedCylinder (U:Set P)→ℝ) (D₁ : OriginalMorseData U g₁ f₀ f₁)
      (K : Set (CappedCylinder (U:Set P))),
      (∀ r hr, (D.chart r hr).r₀<ρ r hr ∧ ρ r hr≤r' ∧ (ρ r hr)^2≤2*ε) ∧
      ContMDiffOn fiveModel 𝓘(ℝ,ℝ) ∞ μ (g ⁻¹' Ioo a₂ b₂) ∧ (∀ x, μ x∈Icc 0 1) ∧
      (∀ x∈g ⁻¹' Ioo a₂ b₂, (mfderiv fiveModel 𝓘(ℝ,ℝ) μ x) (D.V x)=0) ∧
      (∀ r hr, r≠q → g r∈Ioo a₂ b₂ →
        ∀ x∈(D.chart r hr).χ '' {z | morseNorm 5 z<ρ r hr}, μ x=0) ∧
      (∀ x∈(D.chart q hq).χ '' {z | morseNorm 5 z<ρ q hq}, μ x=1) ∧
      (∀ x∈nativeModel.boundary (CappedCylinder (U:Set P)), g x∈Ioo a₂ b₂ →
        ∀ᶠ y in 𝓝 x, μ y=0) ∧
      (∀ r hr, r≠q → g r∈Ioo a₂ b₂ → ∀ x∈F.throughBall r hr (ρ r hr) c, μ x=0) ∧
      (∀ x∈F.throughBall q hq (ρ q hq) c, μ x=1) ∧
      ContDiff ℝ ∞ σ ∧ (∀ t, 0<deriv σ t) ∧ (∀ t, t∉Ioo a₃ b₃ → σ t=t) ∧
      g₁=Rearrange.rearranged g μ σ ∧
      IsCompact K ∧ K⊆g ⁻¹' Ioo a₂ b₂ ∧ (∀ x∈K, nativeModel.IsInteriorPoint x) ∧
      EqOn g₁ g Kᶜ ∧ ModifiedWithin g a₂ b₂ g₁ ∧ ModifiedWithin g a b g₁ ∧
      (∀ x, IsCriticalPointAt nativeModel g₁ x ↔ IsCriticalPointAt nativeModel g x) ∧
      (∀ x, IsCriticalPointAt nativeModel g x → morseIndex nativeModel g₁ x=morseIndex nativeModel g x) ∧
      g₁ q=y₂ ∧ (∀ x, IsCriticalPointAt nativeModel g x → x≠q → g₁ x=g x) ∧
      (∀ x, IsCriticalPointAt nativeModel g x → x≠q → x∉K) ∧
      (∀ᶠ x in 𝓝 q, g₁ x=g x+(y₂-g q)) ∧
      D₁.neighborhood=D₀.neighborhood ∧
      D₁.bottom_neighborhood=D₀.bottom_neighborhood\K ∧
      D₁.top_neighborhood=D₀.top_neighborhood\K := by
  let := original_native_sigmaCompact D₀
  have hg5 : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g := by
    have heq : g ∘ (modelChange U).symm=g := rfl
    simpa only [heq] using D₀.smooth.comp (modelChange U).symm.contMDiff
  have hεr : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2 :=
    fun r hr => ⟨(hrad r hr).1,by linarith [(hrad r hr).2.1]⟩
  have hsep' : ∀ r∈crit, g r∉Ioo a₂ b₂ → g r+ε≤a₂ ∨ b₂≤g r-ε := by
    intro r hr hrI
    rcases hsep r hr hrI with h | h
    · left; nlinarith [sq_nonneg (D.chart r hr).R]
    · right; nlinarith [sq_nonneg (D.chart r hr).R]
  have hcε : ∀ r∈crit, g r∈Ioo a₂ b₂ →
      (g r<c → g r+ε<c) ∧ (c<g r → c<g r-ε) := by
    intro r hr hrI
    constructor
    · intro h; linarith [hcr r hr hrI]
    · intro _; exact hcr r hr hrI
  have hcne : ∀ r∈crit, g r∈Ioo a₂ b₂ → g r≠c := by
    intro r hr hrI h
    linarith [hcr r hr hrI]
  have hnocommon := single_target_no_common_of_allPairs F hinj hidx1 horbit hq hqI
  obtain ⟨μ,ρ,hρ,hμ,hμ01,hμV,hμ0,hμ1,hμB,hμ0th,hμ1th⟩ :=
    CutoffRadius.exists_native_band_trajectoryCutoff_with_radius hg5 F hint ha₂ hb₂
      {r | r≠q} {q}
      (fun r _ _ => by by_cases h : r=q <;> simp [h])
      (fun r hr0 hr1 => hr0 (Set.mem_singleton_iff.mp hr1)) hc hε hεr hsep' hcε hcne
      (fun _ _ => r') (fun r hr => (hrad r hr).2.2) (by
        intro r hr q' hq' hr0 hq'1 hrI _
        have heq : q'=q := Set.mem_singleton_iff.mp hq'1
        subst q'
        exact hnocommon r hr hr0 hrI)
  obtain ⟨σ,g₁,D₁,K,hg₁,hσ,hσ',hσid,_,_,hK,hKsub,hKi,heq,hmod₂,hmod,
      hcrit₁,hidx₁,_,hvalq,hval,hotheroutside,hlocal,hN,hB,hT⟩ :=
    exists_native_single_target_lowering_of_radius_cutoff D₀ hcrit ha₂ hb₂ hq
      (fun r hr => (hρ r hr).1) hμ hμ01 hμV
      (fun r hr hrq hrI => hμ0 r hr hrq hrI)
      (hμ1 q hq rfl hqI) hμB h₃ ⟨by linarith [hε],hy₂.2⟩ (by linarith [hε])
  exact ⟨μ,ρ,σ,g₁,D₁,K,hρ,hμ,hμ01,hμV,
    fun r hr hrq hrI => hμ0 r hr hrq hrI,hμ1 q hq rfl hqI,hμB,
    fun r hr hrq hrI => hμ0th r hr hrq hrI,hμ1th q hq rfl hqI,
    hσ,hσ',hσid,hg₁,hK,hKsub,hKi,heq,hmod₂,hmod,hcrit₁,hidx₁,hvalq,hval,
    hotheroutside,hlocal,hN,hB,hT⟩

end Poincare4D.NativeRelativeCriticalSwap.SingleTargetLowering
