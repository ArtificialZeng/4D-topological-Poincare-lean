import NativeTwoPointRearrangement

/-! Actual single-target rearrangement on the original physical-boundary W.
The critical set is arbitrary and finite; no two-critical or index inequality
is assumed. This is the local-germ/OriginalMorseData consumer. A genuine
band-aware invariant cutoff is a separate producer, not a desired output input.
-/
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
  {a b : ℝ} {crit : Finset (CappedCylinder (U:Set P))}
  {f₀ : P→ℝ} {f₁ : U→ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

omit [T2Space P] in
/-- A genuine positive-derivative rearrangement moves exactly the q germ by a
constant translation, fixes every other old critical germ, and creates no new
native critical point. Only band-critical points need local cutoff values. -/
theorem native_single_target_rearrangement_shape
    (D₀ : OriginalMorseData U g f₀ f₁)
    {D : GradientLikeStrip fiveModel g a b crit}
    (hcrit : ∀ x, x∈crit ↔ g x∈Ioo a b ∧ IsCriticalPointAt nativeModel g x)
    {a₂ b₂ : ℝ} (ha₂ : a≤a₂) (hb₂ : b₂≤b)
    {q : CappedCylinder (U:Set P)} {μ : CappedCylinder (U:Set P)→ℝ}
    (hμ : ContMDiffOn fiveModel 𝓘(ℝ,ℝ) ∞ μ (g ⁻¹' Ioo a₂ b₂))
    (hμ01 : ∀ x, μ x∈Icc 0 1)
    (hμV : ∀ x∈g ⁻¹' Ioo a₂ b₂, (mfderiv fiveModel 𝓘(ℝ,ℝ) μ x) (D.V x)=0)
    (hμ0 : ∀ r∈crit, r≠q → g r∈Ioo a₂ b₂ → ∀ᶠ x in 𝓝 r, μ x=0)
    (hμq : ∀ᶠ x in 𝓝 q, μ x=1)
    {σ : ℝ→ℝ} (hσ : ContDiff ℝ ∞ σ) (hσ' : ∀ t, 0<deriv σ t)
    {a₃ b₃ Δ : ℝ} (hσid : ∀ t, t∉Ioo a₃ b₃ → σ t=t)
    (h₃ : a₂<a₃ ∧ b₃<b₂) (hσq : ∀ᶠ t in 𝓝 (g q), σ t=t+Δ) :
    ∀ x, LocalShiftShape (I:=nativeModel) g (Rearrange.rearranged g μ σ) Δ x := by
  have hg5 : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g := by
    have heq : g ∘ (modelChange U).symm=g := rfl
    simpa only [heq] using D₀.smooth.comp (modelChange U).symm.contMDiff
  intro x
  by_cases hx : g x∈Ioo a₂ b₂
  · by_cases hxc : x∈crit
    · by_cases hxq : x=q
      · subst hxq
        right; left
        filter_upwards [hμq,D₀.smooth.continuous.continuousAt.tendsto.eventually hσq] with y hmy hsy
        simp only [Rearrange.rearranged_apply,hmy,one_mul,hsy]
        ring
      · left
        filter_upwards [hμ0 x hxc hxq hx] with y hy
        simp only [Rearrange.rearranged_apply,hy,zero_mul,add_zero]
    · right; right
      refine ⟨fun hc => hxc ((hcrit x).mpr ⟨⟨ha₂.trans_lt hx.1,hx.2.trans_le hb₂⟩,hc⟩),?_⟩
      have hμx : MDifferentiableAt fiveModel 𝓘(ℝ,ℝ) μ x :=
        (hμ.contMDiffAt ((isOpen_Ioo.preimage hg5.continuous).mem_nhds hx)).mdifferentiableAt (by simp)
      have hn5 := Rearrange.not_isCriticalPointAt_rearranged hg5 hμx hσ (hμ01 x) (hσ' (g x))
        (hμV x hx) (D.neg x ⟨ha₂.trans hx.1.le,hx.2.le.trans hb₂⟩ hxc)
      intro hc
      exact hn5 ((isCriticalPointAt_transContinuousLinearEquiv_iff nativeModel fiveCoordinates
        (Rearrange.rearranged g μ σ) x).mpr hc)
  · left
    exact Rearrange.rearranged_eventuallyEq_of_notMem D₀.smooth.continuous hσid h₃ hx

/-! The cutoff below is genuine geometric input from a separate producer:
it is smooth and constant along the old actual field, has the stated local
critical values and vanishes near the original physical boundary. The new
function, scalar monotone shift, Morse data and support are all outputs. -/

/-- Actual q-only lowering for arbitrary finite crit, given the native
invariant cutoff. The scalar monotone shift is chosen internally for the
specified y₂; the new function is exactly Rearrange.rearranged g μ σ.
Every other global original critical germ avoids the actual compact support. -/
theorem exists_native_single_target_lowering_of_cutoff
    (D₀ : OriginalMorseData U g f₀ f₁)
    {D : GradientLikeStrip fiveModel g a b crit}
    (hcrit : ∀ x, x∈crit ↔ g x∈Ioo a b ∧ IsCriticalPointAt nativeModel g x)
    {a₂ b₂ : ℝ} (ha₂ : a≤a₂) (hb₂ : b₂≤b)
    {q : CappedCylinder (U:Set P)} (hq : q∈crit)
    {μ : CappedCylinder (U:Set P)→ℝ}
    (hμ : ContMDiffOn fiveModel 𝓘(ℝ,ℝ) ∞ μ (g ⁻¹' Ioo a₂ b₂))
    (hμ01 : ∀ x, μ x∈Icc 0 1)
    (hμV : ∀ x∈g ⁻¹' Ioo a₂ b₂, (mfderiv fiveModel 𝓘(ℝ,ℝ) μ x) (D.V x)=0)
    (hμ0 : ∀ r∈crit, r≠q → g r∈Ioo a₂ b₂ → ∀ᶠ x in 𝓝 r, μ x=0)
    (hμq : ∀ᶠ x in 𝓝 q, μ x=1)
    (hμB : ∀ x∈nativeModel.boundary (CappedCylinder (U:Set P)), g x∈Ioo a₂ b₂ →
      ∀ᶠ y in 𝓝 x, μ y=0)
    {a₃ b₃ y₂ : ℝ} (h₃ : a₂<a₃ ∧ b₃<b₂)
    (hy₂ : a₃<y₂ ∧ y₂<g q) (hq₃ : g q<b₃) :
    ∃ (σ : ℝ→ℝ) (g₁ : CappedCylinder (U:Set P)→ℝ)
      (D₁ : OriginalMorseData U g₁ f₀ f₁) (K : Set (CappedCylinder (U:Set P))),
      g₁=Rearrange.rearranged g μ σ ∧
      ContDiff ℝ ∞ σ ∧ (∀ t, 0<deriv σ t) ∧
      (∀ t, t∉Ioo a₃ b₃ → σ t=t) ∧ σ (g q)=y₂ ∧
      K=tsupport (fun x => g₁ x-g x) ∧
      IsCompact K ∧ K⊆g ⁻¹' Ioo a₂ b₂ ∧ (∀ x∈K, nativeModel.IsInteriorPoint x) ∧
      EqOn g₁ g Kᶜ ∧ ModifiedWithin g a₂ b₂ g₁ ∧ ModifiedWithin g a b g₁ ∧
      (∀ x, IsCriticalPointAt nativeModel g₁ x ↔ IsCriticalPointAt nativeModel g x) ∧
      (∀ x, IsCriticalPointAt nativeModel g x → morseIndex nativeModel g₁ x=morseIndex nativeModel g x) ∧
      IsCriticalPointAt nativeModel g₁ q ∧ g₁ q=y₂ ∧
      (∀ x, IsCriticalPointAt nativeModel g x → x≠q → g₁ x=g x) ∧
      (∀ x, IsCriticalPointAt nativeModel g x → x≠q → x∉K) ∧
      (∀ᶠ x in 𝓝 q, g₁ x=g x+(y₂-g q)) ∧
      D₁.neighborhood=D₀.neighborhood ∧
      D₁.bottom_neighborhood=D₀.bottom_neighborhood\K ∧
      D₁.top_neighborhood=D₀.top_neighborhood\K := by
  obtain ⟨σ,hσ,hσ',_,hσid,hσmaps₃,hσq,hσtrans⟩ :=
    MonotoneShift.exists_monotoneShift (c₀:=a₃) (x₀:=g q) (y₀:=y₂) (c₁:=b₃)
      ⟨hy₂.1.trans hy₂.2,hq₃⟩ ⟨hy₂.1,hy₂.2.trans hq₃⟩
  have hσmaps : MapsTo σ (Ioo a₂ b₂) (Ioo a₂ b₂) := by
    intro t ht
    by_cases ht' : t∈Ioo a₃ b₃
    · exact ⟨h₃.1.trans (hσmaps₃ ht').1,(hσmaps₃ ht').2.trans h₃.2⟩
    · rw [hσid t ht']; exact ht
  let g₁ := Rearrange.rearranged g μ σ
  have hshape : ∀ x, LocalShiftShape (I:=nativeModel) g g₁ (y₂-g q) x :=
    native_single_target_rearrangement_shape D₀ hcrit ha₂ hb₂ hμ hμ01 hμV hμ0 hμq
      hσ hσ' hσid h₃ hσtrans
  have hg5 : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g := by
    have heq : g ∘ (modelChange U).symm=g := rfl
    simpa only [heq] using D₀.smooth.comp (modelChange U).symm.contMDiff
  have hg₁5 : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g₁ :=
    Rearrange.contMDiff_rearranged hg5 hμ hσ hσid h₃
  have hg₁n : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g₁ := by
    have heq : g₁ ∘ modelChange U=g₁ := rfl
    simpa only [heq] using hg₁5.comp (modelChange U).contMDiff
  let K := tsupport (fun x => g₁ x-g x)
  obtain ⟨hK,hKsub,hKi,heq⟩ := native_rearrangement_compact_interior_support D₀ hμB hσid h₃
  let D₁ : OriginalMorseData U g₁ f₀ f₁ := originalMorseDataOfLocalShift D₀ hK hKi heq hg₁n hshape
  have hmod : ModifiedWithin g a₂ b₂ g₁ :=
    Rearrange.modifiedWithin_rearranged hμ01 hσid h₃ hσmaps
  have hsame : ∀ x, IsCriticalPointAt nativeModel g x → x≠q → g₁ =ᶠ[𝓝 x] g := by
    intro x hc hxq
    by_cases hx : g x∈Ioo a₂ b₂
    · have hxc : x∈crit := (hcrit x).mpr ⟨⟨ha₂.trans_lt hx.1,hx.2.trans_le hb₂⟩,hc⟩
      filter_upwards [hμ0 x hxc hxq hx] with y hy
      simp only [g₁,Rearrange.rearranged_apply,hy,zero_mul,add_zero]
    · exact Rearrange.rearranged_eventuallyEq_of_notMem D₀.smooth.continuous hσid h₃ hx
  have hg₁q : g₁ q=y₂ := by
    simp only [g₁,Rearrange.rearranged_apply,hμq.self_of_nhds,one_mul,add_sub_cancel,hσq]
  refine ⟨σ,g₁,D₁,K,rfl,hσ,hσ',hσid,hσq,rfl,hK,?_,hKi,heq,hmod,hmod.mono ha₂ hb₂,
    fun x => (hshape x).critical_iff D₀.smooth,fun x hx => (hshape x).index_eq hx,
    ((hshape q).critical_iff D₀.smooth).mpr ((hcrit q).mp hq).2,hg₁q,
    fun x hc hxq => (hsame x hc hxq).self_of_nhds,?_,?_,rfl,rfl,rfl⟩
  · intro x hx
    have h := hKsub hx
    exact ⟨h₃.1.trans_le h.1,h.2.trans_lt h₃.2⟩
  · intro x hc hxq
    rw [notMem_tsupport_iff_eventuallyEq]
    filter_upwards [hsame x hc hxq] with y hy
    exact sub_eq_zero.mpr hy
  · filter_upwards [hμq,D₀.smooth.continuous.continuousAt.tendsto.eventually hσtrans] with y hmy hsy
    simp only [g₁,Rearrange.rearranged_apply,hmy,one_mul,hsy]
    ring

/-- Consume the actual retained model-ball radius room of the separate
band-aware trajectory-cutoff producer. Local constancy is derived from its
whole-ball values, using the old genuine open small balls. No local shape,
new function, critical equality or Morse-data certificate is an input. -/
theorem exists_native_single_target_lowering_of_radius_cutoff
    (D₀ : OriginalMorseData U g f₀ f₁)
    {D : GradientLikeStrip fiveModel g a b crit}
    (hcrit : ∀ x, x∈crit ↔ g x∈Ioo a b ∧ IsCriticalPointAt nativeModel g x)
    {a₂ b₂ : ℝ} (ha₂ : a≤a₂) (hb₂ : b₂≤b)
    {q : CappedCylinder (U:Set P)} (hq : q∈crit)
    {μ : CappedCylinder (U:Set P)→ℝ} {ρ : ∀ r∈crit, ℝ}
    (hρ : ∀ r hr, (D.chart r hr).r₀<ρ r hr)
    (hμ : ContMDiffOn fiveModel 𝓘(ℝ,ℝ) ∞ μ (g ⁻¹' Ioo a₂ b₂))
    (hμ01 : ∀ x, μ x∈Icc 0 1)
    (hμV : ∀ x∈g ⁻¹' Ioo a₂ b₂, (mfderiv fiveModel 𝓘(ℝ,ℝ) μ x) (D.V x)=0)
    (hμ0 : ∀ r hr, r≠q → g r∈Ioo a₂ b₂ →
      ∀ x∈(D.chart r hr).χ '' {z | morseNorm 5 z<ρ r hr}, μ x=0)
    (hμ1 : ∀ x∈(D.chart q hq).χ '' {z | morseNorm 5 z<ρ q hq}, μ x=1)
    (hμB : ∀ x∈nativeModel.boundary (CappedCylinder (U:Set P)), g x∈Ioo a₂ b₂ →
      ∀ᶠ y in 𝓝 x, μ y=0)
    {a₃ b₃ y₂ : ℝ} (h₃ : a₂<a₃ ∧ b₃<b₂)
    (hy₂ : a₃<y₂ ∧ y₂<g q) (hq₃ : g q<b₃) :
    ∃ (σ : ℝ→ℝ) (g₁ : CappedCylinder (U:Set P)→ℝ)
      (D₁ : OriginalMorseData U g₁ f₀ f₁) (K : Set (CappedCylinder (U:Set P))),
      g₁=Rearrange.rearranged g μ σ ∧
      ContDiff ℝ ∞ σ ∧ (∀ t, 0<deriv σ t) ∧
      (∀ t, t∉Ioo a₃ b₃ → σ t=t) ∧ σ (g q)=y₂ ∧
      K=tsupport (fun x => g₁ x-g x) ∧
      IsCompact K ∧ K⊆g ⁻¹' Ioo a₂ b₂ ∧ (∀ x∈K, nativeModel.IsInteriorPoint x) ∧
      EqOn g₁ g Kᶜ ∧ ModifiedWithin g a₂ b₂ g₁ ∧ ModifiedWithin g a b g₁ ∧
      (∀ x, IsCriticalPointAt nativeModel g₁ x ↔ IsCriticalPointAt nativeModel g x) ∧
      (∀ x, IsCriticalPointAt nativeModel g x → morseIndex nativeModel g₁ x=morseIndex nativeModel g x) ∧
      IsCriticalPointAt nativeModel g₁ q ∧ g₁ q=y₂ ∧
      (∀ x, IsCriticalPointAt nativeModel g x → x≠q → g₁ x=g x) ∧
      (∀ x, IsCriticalPointAt nativeModel g x → x≠q → x∉K) ∧
      (∀ᶠ x in 𝓝 q, g₁ x=g x+(y₂-g q)) ∧
      D₁.neighborhood=D₀.neighborhood ∧
      D₁.bottom_neighborhood=D₀.bottom_neighborhood\K ∧
      D₁.top_neighborhood=D₀.top_neighborhood\K := by
  have hμ0local : ∀ r∈crit, r≠q → g r∈Ioo a₂ b₂ → ∀ᶠ x in 𝓝 r, μ x=0 := by
    intro r hr hrq hrI
    filter_upwards [(D.isOpen_smallBall r hr).mem_nhds (D.p_mem_smallBall r hr)] with x hx
    exact hμ0 r hr hrq hrI x (image_mono
      (fun z (hz : morseNorm 5 z<(D.chart r hr).r₀) => hz.trans (hρ r hr)) hx)
  have hμqlocal : ∀ᶠ x in 𝓝 q, μ x=1 := by
    filter_upwards [(D.isOpen_smallBall q hq).mem_nhds (D.p_mem_smallBall q hq)] with x hx
    exact hμ1 x (image_mono
      (fun z (hz : morseNorm 5 z<(D.chart q hq).r₀) => hz.trans (hρ q hq)) hx)
  exact exists_native_single_target_lowering_of_cutoff D₀ hcrit ha₂ hb₂ hq
    hμ hμ01 hμV hμ0local hμqlocal hμB h₃ hy₂ hq₃

/-- The real all-pairs near-ball orbit family supplies exactly the q-only
no-common-orbit input inside an index-one band. The opposite height ordering
is handled by the same actual flow at -t, not by an extra geometry premise.
Reference credit: Isolate.lean:1442–1457. -/
theorem single_target_no_common_of_allPairs
    {D : GradientLikeStrip fiveModel g a b crit} (F : RelativeGradientFlow D)
    {a₂ b₂ r' : ℝ}
    (hinj : Set.InjOn g (crit:Set (CappedCylinder (U:Set P))))
    (hidx1 : ∀ r hr, g r∈Ioo a₂ b₂ → (D.chart r hr).k=1)
    (horbit : ∀ p hp q hq, (D.chart p hp).k=1 → (D.chart q hq).k=1 → g p<g q →
      ∀ x∈(D.chart p hp).χ '' {y | morseNorm 5 y<r'}, ∀ t,
        F.flow t x∉(D.chart q hq).χ '' {y | morseNorm 5 y<r'})
    {q : CappedCylinder (U:Set P)} (hq : q∈crit) (hqI : g q∈Ioo a₂ b₂) :
    ∀ r hr, r≠q → g r∈Ioo a₂ b₂ →
      ∀ x∈(D.chart r hr).χ '' {y | morseNorm 5 y<r'}, ∀ t,
        F.flow t x∉(D.chart q hq).χ '' {y | morseNorm 5 y<r'} := by
  intro r hr hrq hrI x hx t hmem
  have hkr := hidx1 r hr hrI
  have hkq := hidx1 q hq hqI
  rcases lt_or_gt_of_ne (fun h : g r=g q => hrq (hinj hr hq h)) with hlt | hlt
  · exact horbit r hr q hq hkr hkq hlt x hx t hmem
  · have h := horbit q hq r hr hkq hkr hlt (F.flow t x) hmem (-t)
    rw [F.flow_neg_flow] at h
    exact h hx

end Poincare4D.NativeRelativeCriticalSwap.SingleTargetLowering
