import NativeLoweringFlowTransport
import NativeRescaledStripEnds

/-! Actual same-function lowering and native strip/flow construction.
The radius and raw constness inputs to the rescale kernel are produced here
from the geometric cutoff; none is a desired strip or flow certificate. -/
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

/-- Actual lowering, original Morse data, compact interior support, a
shrunk strip/flow E/FE, and a rescaled lowered strip/flow D₂/F₂. The scalar
translation, all selected radii, and both new flows are constructed internally.
The only geometric input is the separately produced band cutoff μ/ρ. -/
theorem exists_native_lowered_strip_of_radius_cutoff
    (D₀ : OriginalMorseData U g f₀ f₁)
    {D : GradientLikeStrip fiveModel g a b crit} (F : RelativeGradientFlow D)
    (hcrit : ∀ x, x∈crit ↔ g x∈Ioo a b ∧ IsCriticalPointAt nativeModel g x)
    (htan : NativeFlow.TangentToEnds U (toNativeField D.V))
    (hint : ∀ r hr x, x∈(D.chart r hr).χ '' Metric.ball 0 (D.chart r hr).R' →
      nativeModel.IsInteriorPoint x)
    {a₂ b₂ a₃ b₃ ε y₂ : ℝ} (ha₂ : a≤a₂) (hb₂ : b₂≤b)
    (hε : 0<ε) (h₃ : a₂<a₃ ∧ b₃<b₂)
    (hsep : ∀ r hr, g r∉Ioo a₂ b₂ →
      g r+(D.chart r hr).R^2/2+ε<a₂ ∨ b₂+ε<g r-(D.chart r hr).R^2/2)
    {q : CappedCylinder (U:Set P)} (hq : q∈crit)
    (hy₂ : a₃<y₂ ∧ y₂<g q) (hq₃ : g q<b₃)
    {μ : CappedCylinder (U:Set P)→ℝ} {ρ : ∀ r∈crit, ℝ}
    (hρ : ∀ r hr, (D.chart r hr).r₀<ρ r hr ∧ ρ r hr≤(D.chart r hr).R')
    (hμ : ContMDiffOn fiveModel 𝓘(ℝ,ℝ) ∞ μ (g ⁻¹' Ioo a₂ b₂))
    (hμ01 : ∀ x, μ x∈Icc 0 1)
    (hμV : ∀ x∈g ⁻¹' Ioo a₂ b₂, (mfderiv fiveModel 𝓘(ℝ,ℝ) μ x) (D.V x)=0)
    (hμ0 : ∀ r hr, r≠q → g r∈Ioo a₂ b₂ →
      ∀ x∈(D.chart r hr).χ '' {z | morseNorm 5 z<ρ r hr}, μ x=0)
    (hμ1 : ∀ x∈(D.chart q hq).χ '' {z | morseNorm 5 z<ρ q hq}, μ x=1)
    (hμB : ∀ x∈nativeModel.boundary (CappedCylinder (U:Set P)), g x∈Ioo a₂ b₂ →
      ∀ᶠ y in 𝓝 x, μ y=0) :
    ∃ (σ : ℝ→ℝ) (D₁ : OriginalMorseData U (Rearrange.rearranged g μ σ) f₀ f₁)
      (K : Set (CappedCylinder (U:Set P))) (Rn rmn : ∀ r∈crit, ℝ)
      (E : GradientLikeStrip fiveModel g a b crit) (FE : RelativeGradientFlow E)
      (D₂ : GradientLikeStrip fiveModel (Rearrange.rearranged g μ σ) a b crit)
      (F₂ : RelativeGradientFlow D₂),
      ContDiff ℝ ∞ σ ∧ (∀ t, 0<deriv σ t) ∧ (∀ t, t∉Ioo a₃ b₃ → σ t=t) ∧
      (∀ᶠ t in 𝓝 (g q), σ t=t+(y₂-g q)) ∧
      K=tsupport (fun x => Rearrange.rearranged g μ σ x-g x) ∧
      IsCompact K ∧ K⊆g ⁻¹' Ioo a₂ b₂ ∧ (∀ x∈K, nativeModel.IsInteriorPoint x) ∧
      EqOn (Rearrange.rearranged g μ σ) g Kᶜ ∧
      ModifiedWithin g a₂ b₂ (Rearrange.rearranged g μ σ) ∧
      (∀ x, IsCriticalPointAt nativeModel (Rearrange.rearranged g μ σ) x ↔
        IsCriticalPointAt nativeModel g x) ∧
      (∀ x, IsCriticalPointAt nativeModel g x →
        morseIndex nativeModel (Rearrange.rearranged g μ σ) x=morseIndex nativeModel g x) ∧
      Rearrange.rearranged g μ σ q=y₂ ∧
      (∀ x, IsCriticalPointAt nativeModel g x → x≠q → Rearrange.rearranged g μ σ x=g x) ∧
      (∀ x, IsCriticalPointAt nativeModel g x → x≠q → x∉K) ∧
      D₁.neighborhood=D₀.neighborhood ∧
      D₁.bottom_neighborhood=D₀.bottom_neighborhood\K ∧
      D₁.top_neighborhood=D₀.top_neighborhood\K ∧
      (∀ r hr, (E.chart r hr).χ=(D.chart r hr).χ ∧ (E.chart r hr).k=(D.chart r hr).k ∧
        (E.chart r hr).R=(D.chart r hr).R ∧ (E.chart r hr).R'=(D.chart r hr).R') ∧
      (∀ r hr, E.rm r hr=D.rm r hr) ∧
      (∀ x, (∀ r hr, x∉(D.chart r hr).χ ''
        {y | morseNorm 5 y≤(D.chart r hr).r₀/2}) → E.V x=D.V x) ∧
      (∀ r hr, g r∉Ioo a₂ b₂ → Rn r hr=(D.chart r hr).R ∧ rmn r hr=D.rm r hr) ∧
      (∀ r hr, (D₂.chart r hr).χ=(E.chart r hr).χ ∧ (D₂.chart r hr).k=(E.chart r hr).k ∧
        (D₂.chart r hr).r₀=(E.chart r hr).r₀ ∧ (D₂.chart r hr).R'=(E.chart r hr).R' ∧
        (D₂.chart r hr).R=Rn r hr) ∧
      (∀ r hr, D₂.rm r hr=rmn r hr) ∧
      (∃ φ : CappedCylinder (U:Set P)→ℝ, Continuous φ ∧
        (∃ m M₀, 0<m ∧ ∀ x, m≤φ x ∧ φ x≤M₀) ∧ (∀ x, D₂.V x=φ x • E.V x)) ∧
      NativeFlow.TangentToEnds U (toNativeField D₂.V) ∧
      (∀ r hr x, x∈(D₂.chart r hr).χ '' Metric.ball 0 (D₂.chart r hr).R' →
        nativeModel.IsInteriorPoint x) ∧
      (∀ x∈range (bottom (U:Set P)) ∪ range (top (U:Set P)),
        toNativeField D₂.V x=toNativeField D.V x) ∧
      (∀ x∈range (bottom (U:Set P)) ∪ range (top (U:Set P)),
        ∀ t, F₂.flow t x=F.flow t x) := by
  obtain ⟨σ,hσ,hσ',_,hσid,hσmaps₃,hσq,hσtrans⟩ :=
    MonotoneShift.exists_monotoneShift (c₀:=a₃) (x₀:=g q) (y₀:=y₂) (c₁:=b₃)
      ⟨hy₂.1.trans hy₂.2,hq₃⟩ ⟨hy₂.1,hy₂.2.trans hq₃⟩
  have hg5 : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g := by
    have heq : g ∘ (modelChange U).symm=g := rfl
    simpa only [heq] using D₀.smooth.comp (modelChange U).symm.contMDiff
  have hμ0local : ∀ r∈crit, r≠q → g r∈Ioo a₂ b₂ → ∀ᶠ x in 𝓝 r, μ x=0 := by
    intro r hr hrq hrI
    filter_upwards [(D.isOpen_smallBall r hr).mem_nhds (D.p_mem_smallBall r hr)] with x hx
    exact hμ0 r hr hrq hrI x (image_mono
      (fun z (hz : morseNorm 5 z<(D.chart r hr).r₀) => hz.trans (hρ r hr).1) hx)
  have hμqlocal : ∀ᶠ x in 𝓝 q, μ x=1 := by
    filter_upwards [(D.isOpen_smallBall q hq).mem_nhds (D.p_mem_smallBall q hq)] with x hx
    exact hμ1 x (image_mono
      (fun z (hz : morseNorm 5 z<(D.chart q hq).r₀) => hz.trans (hρ q hq).1) hx)
  obtain ⟨Rn,rmn,hRn,hrmn,_,hRout,hconstD⟩ :=
    exists_native_lowering_model_radii hg5.continuous hε h₃ hsep hq
      (fun r hr => (hρ r hr).1) hμ0 hμ1 hσid hσtrans
  obtain ⟨E,FE,hEchart,hERn,hErmn,hErm,hEV,htanE,hendE⟩ :=
    exists_native_lowering_prepared_shrink D hg5 htan hint hRn hrmn
  have hμVE := (native_cutoff_invariant_of_shrink hEV hε hsep hq hρ hμV hμ0 hμ1).1
  have hconstE : ∀ r hr y, morseNorm 5 y≤Rn r hr →
      μ ((E.chart r hr).χ y)*(σ (g ((E.chart r hr).χ y))-g ((E.chart r hr).χ y))=
        μ r*(σ (g r)-g r) ∧
      μ ((E.chart r hr).χ y)*(deriv σ (g ((E.chart r hr).χ y))-1)=0 := by
    intro r hr y hy
    rw [(hEchart r hr).1]
    exact hconstD r hr y hy
  obtain ⟨D₂,hD₂chart,hD₂rm,⟨φ,hφ,hφb,hφV,_,_⟩,hendD₂,htanD₂,hintD₂⟩ :=
    RescaledStrip.exists_native_rescaled_strip_ends hg5 ha₂
      (show a₂<b₂ from h₃.1.trans (hy₂.1.trans (hy₂.2.trans (hq₃.trans h₃.2)))) hb₂
      E μ hμ hμ01 hμVE σ hσ hσ' hσid h₃ Rn rmn hERn hErmn hconstE hμB
  have hintE : ∀ r hr x, x∈(E.chart r hr).χ '' Metric.ball 0 (E.chart r hr).R' →
      nativeModel.IsInteriorPoint x := by
    intro r hr x hx
    rw [(hEchart r hr).1,(hEchart r hr).2.2.2] at hx
    exact hint r hr x hx
  have htan₂ := htanD₂ htanE
  obtain ⟨m,M₀,hm,hb⟩ := hφb
  obtain ⟨F₂,_,_⟩ := exists_native_lowering_flow_of_scalar FE htan₂ hφ hm hb hφV
  let g₁ := Rearrange.rearranged g μ σ
  have hshape : ∀ x, LocalShiftShape (I:=nativeModel) g g₁ (y₂-g q) x :=
    native_single_target_rearrangement_shape D₀ hcrit ha₂ hb₂ hμ hμ01 hμV hμ0local hμqlocal
      hσ hσ' hσid h₃ hσtrans
  have hg₁5 : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g₁ :=
    Rearrange.contMDiff_rearranged hg5 hμ hσ hσid h₃
  have hg₁n : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g₁ := by
    have heq : g₁ ∘ modelChange U=g₁ := rfl
    simpa only [heq] using hg₁5.comp (modelChange U).contMDiff
  let K := tsupport (fun x => g₁ x-g x)
  obtain ⟨hK,hKsub,hKi,heq⟩ := native_rearrangement_compact_interior_support D₀ hμB hσid h₃
  let D₁ : OriginalMorseData U g₁ f₀ f₁ := originalMorseDataOfLocalShift D₀ hK hKi heq hg₁n hshape
  have hσmaps : MapsTo σ (Ioo a₂ b₂) (Ioo a₂ b₂) := by
    intro t ht
    by_cases ht' : t∈Ioo a₃ b₃
    · exact ⟨h₃.1.trans (hσmaps₃ ht').1,(hσmaps₃ ht').2.trans h₃.2⟩
    · rw [hσid t ht']; exact ht
  have hsame : ∀ x, IsCriticalPointAt nativeModel g x → x≠q → g₁ =ᶠ[𝓝 x] g := by
    intro x hc hxq
    by_cases hx : g x∈Ioo a₂ b₂
    · have hxc : x∈crit := (hcrit x).mpr ⟨⟨ha₂.trans_lt hx.1,hx.2.trans_le hb₂⟩,hc⟩
      filter_upwards [hμ0local x hxc hxq hx] with y hy
      simp only [g₁,Rearrange.rearranged_apply,hy,zero_mul,add_zero]
    · exact Rearrange.rearranged_eventuallyEq_of_notMem D₀.smooth.continuous hσid h₃ hx
  have hg₁q : g₁ q=y₂ := by
    simp only [g₁,Rearrange.rearranged_apply,hμqlocal.self_of_nhds,one_mul,add_sub_cancel,hσq]
  have hend : ∀ x∈range (bottom (U:Set P)) ∪ range (top (U:Set P)),
      toNativeField D₂.V x=toNativeField D.V x := by
    intro x hx
    have h2 : toNativeField D₂.V x=toNativeField E.V x :=
      congrArg (mfderiv fiveModel nativeModel (modelChange U).symm x) (hendD₂ x hx)
    exact h2.trans (hendE x hx)
  refine ⟨σ,D₁,K,Rn,rmn,E,FE,D₂,F₂,hσ,hσ',hσid,hσtrans,rfl,hK,?_,hKi,heq,
    Rearrange.modifiedWithin_rearranged hμ01 hσid h₃ hσmaps,
    fun x => (hshape x).critical_iff D₀.smooth,fun x hx => (hshape x).index_eq hx,
    hg₁q,fun x hc hxq => (hsame x hc hxq).self_of_nhds,?_,rfl,rfl,rfl,
    hEchart,hErm,hEV,hRout,hD₂chart,hD₂rm,
    ⟨φ,hφ,⟨m,M₀,hm,hb⟩,hφV⟩,htan₂,hintD₂ hintE,hend,?_⟩
  · intro x hx
    have h := hKsub hx
    exact ⟨h₃.1.trans_le h.1,h.2.trans_lt h₃.2⟩
  · intro x hc hxq
    rw [notMem_tsupport_iff_eventuallyEq]
    filter_upwards [hsame x hc hxq] with y hy
    exact sub_eq_zero.mpr hy
  · intro x hx t
    exact native_flow_eq_on_ends_of_field_eq F F₂ hend hx t

end Poincare4D.NativeRelativeCriticalSwap.SingleTargetLowering
