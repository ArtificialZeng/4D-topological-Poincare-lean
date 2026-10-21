import NativeQuantitativeLoweringRadii

/-! Actual quantitative q lowering. The scalar, finite shrink, rearranged
function, native strip and complete flow are all constructed here. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap.QuantitativeLowering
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

/-- Actual all-pairs geometry produces q-only lowering with the quantitative
room needed for p raising and the final smaller strip. No output function,
strip, flow, basin equality or new good-pair certificate is an input. -/
theorem exists_native_quantitative_lowering_of_allPairs
    (D₀ : OriginalMorseData U g f₀ f₁)
    {D : GradientLikeStrip fiveModel g a b crit} (F : RelativeGradientFlow D)
    (hcrit : ∀ x, x∈crit ↔ g x∈Ioo a b ∧ IsCriticalPointAt nativeModel g x)
    (htan : NativeFlow.TangentToEnds U (toNativeField D.V))
    (hint : ∀ r hr x, x∈(D.chart r hr).χ '' Metric.ball 0 (D.chart r hr).R' →
      nativeModel.IsInteriorPoint x)
    (hinj : Set.InjOn g (crit:Set (CappedCylinder (U:Set P))))
    {ε r' : ℝ} (hε : 0<ε) (hr'ε : r'^2<ε)
    (hrad : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 24*ε<D.rm r hr^2 ∧ (D.chart r hr).r₀<r')
    (horbit : ∀ p hp q hq, (D.chart p hp).k=1 → (D.chart q hq).k=1 → g p<g q →
      ∀ x∈(D.chart p hp).χ '' {y | morseNorm 5 y<r'}, ∀ t,
        F.flow t x∉(D.chart q hq).χ '' {y | morseNorm 5 y<r'})
    {q : CappedCylinder (U:Set P)} (hq : q∈crit)
    {p : CappedCylinder (U:Set P)} (hp : p∈crit)
    (hgood : F.nativeGoodPairAt ε p q hp hq)
    (hidx : ∀ r hr s hs, (D.chart r hr).k<(D.chart s hs).k → g r<g s)
    {a₂ b₂ a₃ b₃ y₂ : ℝ} (ha₂ : a≤a₂) (hb₂ : b₂≤b) (h₃ : a₂<a₃ ∧ b₃<b₂)
    (hidx1 : ∀ r hr, g r∈Ioo a₂ b₂ → (D.chart r hr).k=1)
    (hsep : ∀ r hr, g r∉Ioo a₂ b₂ →
      g r+(D.chart r hr).R^2/2+ε<a₂ ∨ b₂+ε<g r-(D.chart r hr).R^2/2)
    (hqI : g q∈Ioo a₂ b₂) (hy₂ : a₃+ε<y₂ ∧ y₂<g q) (hq₃ : g q+ε<b₃)
    {c : ℝ} (hc : c∈Ioo a₂ b₂)
    (hcr : ∀ r∈crit, g r∈Ioo a₂ b₂ → c<g r-ε) :
    ∃ μ : CappedCylinder (U:Set P)→ℝ,
    ∃ (σ : ℝ→ℝ) (D₁ : OriginalMorseData U (Rearrange.rearranged g μ σ) f₀ f₁)
      (K : Set (CappedCylinder (U:Set P)))
      (D₂ : GradientLikeStrip fiveModel (Rearrange.rearranged g μ σ) a b crit)
      (F₂ : RelativeGradientFlow D₂) (ε' : ℝ),
      ContDiff ℝ ∞ σ ∧ (∀ t, 0<deriv σ t) ∧ (∀ t, t∉Ioo a₃ b₃ → σ t=t) ∧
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
      (∀ r hr, (D₂.chart r hr).χ=(D.chart r hr).χ ∧
        (D₂.chart r hr).k=(D.chart r hr).k ∧ (D₂.chart r hr).R≤(D.chart r hr).R ∧
        (D₂.chart r hr).R'=(D.chart r hr).R') ∧
      (∀ r hr, D₂.rm r hr≤D.rm r hr) ∧
      (∀ r hr, g r∉Ioo a₂ b₂ →
        (D₂.chart r hr).R=(D.chart r hr).R ∧ D₂.rm r hr=D.rm r hr) ∧
      (D₂.chart q hq).R=D₂.rm q hq ∧
      (∀ r hr, (D₂.chart r hr).r₀^2/2<ε' ∧
        96*(D₂.chart r hr).r₀<D₂.rm r hr ∧ 48*(D₂.chart r hr).r₀<(D₂.chart r hr).R) ∧
      0<ε' ∧ ε'≤ε ∧ 128*(6:ℝ)^2*ε'<D.rm p hp^2 ∧
      32*(6:ℝ)^2*ε'<D₂.rm q hq^2 ∧ F₂.nativeGoodPairAt ε' p q hp hq ∧
      (∀ x, x∈crit ↔ Rearrange.rearranged g μ σ x∈Ioo a b ∧
        IsCriticalPointAt nativeModel (Rearrange.rearranged g μ σ) x) ∧
      (∀ r hr s hs, (D₂.chart r hr).k<(D₂.chart s hs).k →
        Rearrange.rearranged g μ σ r<Rearrange.rearranged g μ σ s) ∧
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
  obtain ⟨μ,ρ,hρ,hμ,hμ01,hμV,hμ0,hμ1,hμB⟩ :=
    exists_native_band_cutoff_of_allPairs D₀ F hint hinj hε hr'ε hrad horbit hq
      ha₂ hb₂ hidx1 hsep hqI hc hcr
  obtain ⟨σ,Rn,rmn,hσ,hσ',hσid,hσmaps,hσq,hσtrans,hRn,hrmn,hRin,hRout,hconstD⟩ :=
    exists_native_quantitative_lowering_radii hε hr'ε
      (fun r hr => by linarith [(hrad r hr).2.1]) h₃ hsep hq hy₂ hq₃
      (fun r hr => ⟨(hρ r hr).1,(hρ r hr).2.1,(hρ r hr).2.2.1⟩) hμ0 hμ1
  obtain ⟨ε',hε',hε'ε,hε'p,hε'q⟩ :=
    exists_native_lowering_scale hε (D.rm_pos p hp) (hrmn q hq).1
  obtain ⟨E,FE,hEchart,hErm,hEV,htanE,hendE,hsmallR,hsmallrm,hsmallε⟩ :=
    exists_native_quantitative_shrink D hg5 htan hint hε' hRn hrmn
  have hERn : ∀ r hr, 4*(E.chart r hr).r₀<Rn r hr ∧ Rn r hr≤(E.chart r hr).R := by
    intro r hr
    rw [(hEchart r hr).2.2.1]
    exact ⟨by linarith [hsmallR r hr,(E.chart r hr).hr₀],(hRn r hr).2⟩
  have hErmn : ∀ r hr, 2*(E.chart r hr).r₀<rmn r hr ∧ rmn r hr≤E.rm r hr ∧ rmn r hr≤Rn r hr := by
    intro r hr
    rw [hErm r hr]
    exact ⟨by linarith [hsmallrm r hr,(E.chart r hr).hr₀],(hrmn r hr).2⟩
  have hμVE := (native_cutoff_invariant_of_shrink hEV hε hsep hq
    (fun r hr => ⟨(hρ r hr).1,(hρ r hr).2.2.2⟩) hμV hμ0 hμ1).1
  have hconstE : ∀ r hr y, morseNorm 5 y≤Rn r hr →
      μ ((E.chart r hr).χ y)*(σ (g ((E.chart r hr).χ y))-g ((E.chart r hr).χ y))=
        μ r*(σ (g r)-g r) ∧
      μ ((E.chart r hr).χ y)*(deriv σ (g ((E.chart r hr).χ y))-1)=0 := by
    intro r hr y hy
    rw [(hEchart r hr).1]
    exact hconstD r hr y hy
  obtain ⟨D₂,hDchart,hDrm,⟨φ,hφ,⟨m,M₀,hm,hb⟩,hφV,_,_⟩,hendD₂,htanD₂,hintD₂⟩ :=
    RescaledStrip.exists_native_rescaled_strip_ends hg5 ha₂
      (show a₂<b₂ by linarith [h₃.1,h₃.2,hy₂.1,hy₂.2,hq₃]) hb₂
      E μ hμ hμ01 hμVE σ hσ hσ' hσid h₃ Rn rmn hERn hErmn hconstE hμB
  have hintE : ∀ r hr x, x∈(E.chart r hr).χ '' Metric.ball 0 (E.chart r hr).R' →
      nativeModel.IsInteriorPoint x := by
    intro r hr x hx
    rw [(hEchart r hr).1,(hEchart r hr).2.2.2] at hx
    exact hint r hr x hx
  have htan₂ := htanD₂ htanE
  have hint₂ := hintD₂ hintE
  obtain ⟨F₂,_,_⟩ := exists_native_lowering_flow_of_scalar FE htan₂ hφ hm hb hφV
  have hμ0local : ∀ r∈crit, r≠q → g r∈Ioo a₂ b₂ → ∀ᶠ x in 𝓝 r, μ x=0 := by
    intro r hr hrq hrI
    filter_upwards [(D.isOpen_smallBall r hr).mem_nhds (D.p_mem_smallBall r hr)] with x hx
    exact hμ0 r hr hrq hrI x (image_mono
      (fun z (hz : morseNorm 5 z<(D.chart r hr).r₀) => hz.trans (hρ r hr).1) hx)
  have hμqlocal : ∀ᶠ x in 𝓝 q, μ x=1 := by
    filter_upwards [(D.isOpen_smallBall q hq).mem_nhds (D.p_mem_smallBall q hq)] with x hx
    exact hμ1 x (image_mono
      (fun z (hz : morseNorm 5 z<(D.chart q hq).r₀) => hz.trans (hρ q hq).1) hx)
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
  have hmod : ModifiedWithin g a₂ b₂ g₁ :=
    Rearrange.modifiedWithin_rearranged hμ01 hσid h₃ hσmaps
  have hsame : ∀ x, IsCriticalPointAt nativeModel g x → x≠q → g₁ =ᶠ[𝓝 x] g := by
    intro x hc hxq
    by_cases hx : g x∈Ioo a₂ b₂
    · have hxc : x∈crit := (hcrit x).mpr ⟨⟨ha₂.trans_lt hx.1,hx.2.trans_le hb₂⟩,hc⟩
      filter_upwards [hμ0local x hxc hxq hx] with y hy
      simp only [g₁,Rearrange.rearranged_apply,hy,zero_mul,add_zero]
    · exact Rearrange.rearranged_eventuallyEq_of_notMem D₀.smooth.continuous hσid h₃ hx
  have hg₁q : g₁ q=y₂ := by
    simp only [g₁,Rearrange.rearranged_apply,hμqlocal.self_of_nhds,one_mul,add_sub_cancel,hσq]
  have hcrit₂ : ∀ x, IsCriticalPointAt nativeModel g₁ x ↔ IsCriticalPointAt nativeModel g x :=
    fun x => (hshape x).critical_iff D₀.smooth
  have hEχ : ∀ r hr, (E.chart r hr).χ=(D.chart r hr).χ := fun r hr => (hEchart r hr).1
  have hEk : ∀ r hr, (E.chart r hr).k=(D.chart r hr).k := fun r hr => (hEchart r hr).2.1
  obtain ⟨hkp,hkq,i,hi,hi'⟩ := hgood
  have hεr : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2 :=
    fun r hr => ⟨(hrad r hr).1,by linarith [(hrad r hr).2.1]⟩
  have hr' : 0<r' := (D.chart q hq).hr₀.trans (hrad q hq).2.2
  have harm := native_leftSphere_avoids_of_allPairs F hg5 hε hr'
    (fun r hr => by linarith [(hrad r hr).2.1]) horbit
  have hbasin : ∀ y∈(D.chart q hq).leftModelSphere ε,
      (D.chart q hq).χ y∈F.indexZeroBasin p hp ↔
        (D.chart q hq).χ y∈FE.indexZeroBasin p hp := by
    intro y hy
    exact ShrinkBasin.native_mem_basin_iff_of_shrink F FE hg5 hEχ hEk hErm hEV hε hεr
      (fun r hr => (hrad r hr).2.2) hidx
      (fun r hr s hs hkr hks hrs x hx t _ => harm r hr s hs hkr hks hrs x hx t)
      hp hq hkp hkq hy
  have hgoodE : FE.nativeGoodPairAt ε p q hp hq := by
    have hkE : (E.chart q hq).k=1 := (hEk q hq).trans hkq
    refine ⟨(hEk p hp).trans hkp,hkE,i,?_,?_⟩
    · rw [native_armPt_eq_ite,hEχ q hq,←native_armPt_eq_ite (D.chart q hq) hkq]
      exact (hbasin _ (NativeBridgeArmGeometry.armPt_mem_leftModelSphere _ hkq hε.le i)).1 hi
    · rw [native_armPt_eq_ite,hEχ q hq,←native_armPt_eq_ite (D.chart q hq) hkq]
      exact fun h => hi' ((hbasin _
        (NativeBridgeArmGeometry.armPt_mem_leftModelSphere _ hkq hε.le (i+1))).2 h)
  have hpO : g p∉Ioo a₂ b₂ := by
    intro h
    have hk1 := hidx1 p hp h
    omega
  have hrmp : D₂.rm p hp=E.rm p hp := by
    rw [hDrm p hp,(hRout p hp hpO).2,hErm p hp]
  have hgoodE' : FE.nativeGoodPairAt ε' p q hp hq :=
    FE.nativeGoodPairAt_of_le hg5 hε' hε'ε
      (by rw [hErm q hq]; linarith [(hrad q hq).2.1]) hgoodE
  have hgood₂ : F₂.nativeGoodPairAt ε' p q hp hq :=
    nativeGoodPairAt_of_positive_scalar FE F₂ hφ hm hb hφV (hDchart p hp).1 (hDchart q hq).1
      (hDchart p hp).2.1 (hDchart q hq).2.1 hrmp hgoodE'
  have hktotal : ∀ r hr, (D₂.chart r hr).k=(D.chart r hr).k :=
    fun r hr => (hDchart r hr).2.1.trans (hEk r hr)
  have hnewcrit := native_criticalSet_iff_of_modifiedWithin hcrit (hmod.mono ha₂ hb₂) hcrit₂
  have hsepweak : ∀ r (_hr : r∈crit), g r∉Ioo a₂ b₂ → g r<a₂ ∨ b₂<g r := by
    intro r hr hrI
    rcases hsep r hr hrI with h | h
    · left; nlinarith [sq_nonneg (D.chart r hr).R]
    · right; nlinarith [sq_nonneg (D.chart r hr).R]
  have hnewidx := native_index_order_of_lowered_height hktotal hidx hidx1 hsepweak hq hqI
    (y₂:=y₂) (show y₂∈Ioo a₂ b₂ from
      ⟨by linarith [h₃.1,hε,hy₂.1],by linarith [h₃.2,hε,hq₃,hy₂.2]⟩) hg₁q
    (fun r hr hrq => (hsame r ((hcrit r).mp hr).2 hrq).self_of_nhds)
  have hend : ∀ x∈range (bottom (U:Set P)) ∪ range (top (U:Set P)),
      toNativeField D₂.V x=toNativeField D.V x := by
    intro x hx
    have h2 : toNativeField D₂.V x=toNativeField E.V x :=
      congrArg (mfderiv fiveModel nativeModel (modelChange U).symm x) (hendD₂ x hx)
    exact h2.trans (hendE x hx)
  refine ⟨μ,σ,D₁,K,D₂,F₂,ε',hσ,hσ',hσid,rfl,hK,?_,hKi,heq,hmod,hcrit₂,
    (fun x hx => (hshape x).index_eq hx),hg₁q,
    (fun x hc hxq => (hsame x hc hxq).self_of_nhds),?_,rfl,rfl,rfl,?_,?_,?_,?_,?_,
    hε',hε'ε,hε'p,?_,hgood₂,hnewcrit,hnewidx,htan₂,hint₂,hend,?_⟩
  · intro x hx
    have h := hKsub hx
    exact ⟨h₃.1.trans_le h.1,h.2.trans_lt h₃.2⟩
  · intro x hc hxq
    rw [notMem_tsupport_iff_eventuallyEq]
    filter_upwards [hsame x hc hxq] with y hy
    exact sub_eq_zero.mpr hy
  · intro r hr
    exact ⟨(hDchart r hr).1.trans (hEχ r hr),hktotal r hr,
      (hDchart r hr).2.2.2.2.symm ▸ (hRn r hr).2,
      (hDchart r hr).2.2.2.1.trans (hEchart r hr).2.2.2⟩
  · intro r hr
    rw [hDrm r hr]
    exact (hrmn r hr).2.1
  · intro r hr hrO
    rw [(hDchart r hr).2.2.2.2,hDrm r hr]
    exact hRout r hr hrO
  · rw [(hDchart q hq).2.2.2.2,hDrm q hq]
    exact (hRin q hq hqI).1.trans (hRin q hq hqI).2.symm
  · intro r hr
    rw [(hDchart r hr).2.2.1,hDrm r hr,(hDchart r hr).2.2.2.2]
    exact ⟨hsmallε r hr,hsmallrm r hr,hsmallR r hr⟩
  · simpa only [hDrm q hq] using hε'q
  · intro x hx t
    exact native_flow_eq_on_ends_of_field_eq F F₂ hend hx t

end Poincare4D.NativeRelativeCriticalSwap.QuantitativeLowering
