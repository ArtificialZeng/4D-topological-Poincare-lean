import NativeSingleTargetRaising
import NativeIndexZeroBasinCutoff

/-! Actual p-only height raising from the raw native basin cutoff fields.
The cutoff itself is the separate Claude supplier. The scalar shift, model
radii, original Morse data, rescaled strip, and actual flow are constructed. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap.SingleTargetRaising
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open ActualNativeCriticalValueShift CountableMorseSupplier SingleTargetLowering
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

/-- Actual index-zero band geometry produces the cutoff internally and
then the p-only raised original Morse function, native strip and flow. -/
theorem exists_native_single_target_raising
    (D₀ : OriginalMorseData U g f₀ f₁)
    {D : GradientLikeStrip fiveModel g a b crit} (F : RelativeGradientFlow D)
    (hcrit : ∀ x, x∈crit ↔ g x∈Ioo a b ∧ IsCriticalPointAt nativeModel g x)
    (htan : NativeFlow.TangentToEnds U (toNativeField D.V))
    (hint : ∀ r hr x, x∈(D.chart r hr).χ '' Metric.ball 0 (D.chart r hr).R' →
      nativeModel.IsInteriorPoint x)
    {a₁ b₁ a₃ b₃ y₁ : ℝ} (ha₁ : a≤a₁) (hb₁ : b₁≤b) (h₃ : a₁<a₃ ∧ b₃<b₁)
    (hsep : ∀ r hr, g r∉Ioo a₁ b₁ →
      g r+(D.chart r hr).R^2/2<a₁ ∨ b₁<g r-(D.chart r hr).R^2/2)
    {p : CappedCylinder (U:Set P)} (hp : p∈crit) (hkp : (D.chart p hp).k=0)
    (hpI : g p∈Ioo a₁ b₁) (hy₁ : g p<y₁)
    (hplat : a₃<g p-D.rm p hp^2/2 ∧ y₁+D.rm p hp^2/2<b₃)
    (hr₀ : ∀ r hr, 4*(D.chart r hr).r₀<D.rm r hr)
    (hidx0 : ∀ r hr, g r∈Ioo a₁ b₁ → (D.chart r hr).k=0) :
    ∃ μ : CappedCylinder (U:Set P)→ℝ,
    ∃ (σ : ℝ→ℝ) (D₁ : OriginalMorseData U (Rearrange.rearranged g μ σ) f₀ f₁)
      (K : Set (CappedCylinder (U:Set P)))
      (D₂ : GradientLikeStrip fiveModel (Rearrange.rearranged g μ σ) a b crit)
      (F₂ : RelativeGradientFlow D₂),
      ContDiff ℝ ∞ σ ∧ (∀ t, 0<deriv σ t) ∧ (∀ t, t∉Ioo a₃ b₃ → σ t=t) ∧
      K=tsupport (fun x => Rearrange.rearranged g μ σ x-g x) ∧
      IsCompact K ∧ K⊆g ⁻¹' Ioo a₁ b₁ ∧ (∀ x∈K, nativeModel.IsInteriorPoint x) ∧
      EqOn (Rearrange.rearranged g μ σ) g Kᶜ ∧
      ModifiedWithin g a₁ b₁ (Rearrange.rearranged g μ σ) ∧
      (∀ x, IsCriticalPointAt nativeModel (Rearrange.rearranged g μ σ) x ↔
        IsCriticalPointAt nativeModel g x) ∧
      (∀ x, IsCriticalPointAt nativeModel g x →
        morseIndex nativeModel (Rearrange.rearranged g μ σ) x=morseIndex nativeModel g x) ∧
      Rearrange.rearranged g μ σ p=y₁ ∧
      (∀ x, IsCriticalPointAt nativeModel g x → x≠p → Rearrange.rearranged g μ σ x=g x) ∧
      (∀ x, IsCriticalPointAt nativeModel g x → x≠p → x∉K) ∧
      D₁.neighborhood=D₀.neighborhood ∧
      D₁.bottom_neighborhood=D₀.bottom_neighborhood\K ∧
      D₁.top_neighborhood=D₀.top_neighborhood\K ∧
      (∀ r hr, (D₂.chart r hr).χ=(D.chart r hr).χ ∧ (D₂.chart r hr).k=(D.chart r hr).k ∧
        (D₂.chart r hr).r₀=(D.chart r hr).r₀ ∧ (D₂.chart r hr).R≤(D.chart r hr).R ∧
        (D₂.chart r hr).R'=(D.chart r hr).R') ∧
      (∀ r hr, D₂.rm r hr≤D.rm r hr) ∧
      (∀ r hr, g r∉Ioo a₁ b₁ → D₂.rm r hr=D.rm r hr) ∧
      D.rm p hp/2≤D₂.rm p hp ∧ D₂.rm p hp=(D₂.chart p hp).R ∧
      F₂.indexZeroBasin p hp=F.indexZeroBasin p hp ∧
      (∀ q hq ε, F.nativeGoodPairAt ε p q hp hq → F₂.nativeGoodPairAt ε p q hp hq) ∧
      NativeFlow.TangentToEnds U (toNativeField D₂.V) ∧
      (∀ r hr x, x∈(D₂.chart r hr).χ '' Metric.ball 0 (D₂.chart r hr).R' →
        nativeModel.IsInteriorPoint x) ∧
      (∀ x∈range (bottom (U:Set P)) ∪ range (top (U:Set P)),
        toNativeField D₂.V x=toNativeField D.V x) ∧
      (∀ x∈range (bottom (U:Set P)) ∪ range (top (U:Set P)),
        ∀ t, F₂.flow t x=F.flow t x) := by
  have hg5 : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g := by
    have heq : g ∘ (modelChange U).symm=g := rfl
    simpa only [heq] using D₀.smooth.comp (modelChange U).symm.contMDiff
  have hsep' : ∀ r hr, g r∉Ioo a₁ b₁ →
      g r+D.rm r hr^2/2<a₁ ∨ b₁<g r-D.rm r hr^2/2 := by
    intro r hr hrI
    have hR := pow_le_pow_left₀ (D.rm_pos r hr).le (D.hrm r hr).2 2
    rcases hsep r hr hrI with h | h
    · left; linarith
    · right; linarith
  obtain ⟨μ,hμ,hμ01,hμV,hμ1,hμ0,_,hμB⟩ :=
    BasinCutoff.exists_native_basinCutoff F hg5 hint ha₁ hb₁ hsep' hidx0 hp hpI
  exact ⟨μ,exists_native_single_target_raising_of_basin_cutoff D₀ F hcrit htan hint
    ha₁ hb₁ h₃ hsep hp hkp hpI hy₁ hplat hr₀ hμ hμ01 hμV hμ1 hμ0 hμB⟩

end Poincare4D.NativeRelativeCriticalSwap.SingleTargetRaising
