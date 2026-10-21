import NativeLoweredGoodPair
import NativeShrinkBasin

/-! Actual all-pairs geometry to q-only lowering with the same native
good-pair predicate. The old-to-shrunk basin theorem is a separate supplier;
the positive scalar comparison is the frozen DS179 consumer. -/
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
variable {U : Opens P} {g g₁ : CappedCylinder (U:Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {a b : ℝ}
  {crit : Finset (CappedCylinder (U:Set P))}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- Actual allPairs geometry and the original native good pair produce
q-only lowering with the same native good-pair predicate, now for the actual
new function, native strip and complete flow. DS181 is consumed explicitly. -/
theorem exists_native_lowered_goodPair_of_allPairs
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
        ∀ t, F₂.flow t x=F.flow t x) ∧
      ∃ ε' : ℝ, 0<ε' ∧ ε'≤ε ∧ 24*ε'<D₂.rm p hp^2 ∧ 24*ε'<D₂.rm q hq^2 ∧
        F₂.nativeGoodPairAt ε' p q hp hq ∧
        (∀ x, x∈crit ↔ Rearrange.rearranged g μ σ x∈Ioo a b ∧
          IsCriticalPointAt nativeModel (Rearrange.rearranged g μ σ) x) ∧
        (∀ r hr s hs, (D₂.chart r hr).k<(D₂.chart s hs).k →
          Rearrange.rearranged g μ σ r<Rearrange.rearranged g μ σ s) := by
  obtain ⟨μ,ρ,hρ,hμ,hμ01,hμV,hμ0,hμ1,hμB⟩ :=
    exists_native_band_cutoff_of_allPairs D₀ F hint hinj hε hr'ε hrad horbit hq
      ha₂ hb₂ hidx1 hsep hqI hc hcr
  obtain ⟨σ,D₁,K,Rn,rmn,E,FE,D₂,F₂,hσ,hσ',hσid,hσtrans,hKdef,hK,hKsub,hKi,heq,
      hmod,hcrit₂,hidx₂,hvalq,hval,hout,hN,hB,hT,hEchart,hErm,hEV,hRout,hDchart,hDrm,
      ⟨φ,hφ,⟨m,M₀,hm,hb⟩,hφV⟩,htan₂,hint₂,hend,hflow⟩ :=
    exists_native_lowered_strip_of_radius_cutoff D₀ F hcrit htan hint ha₂ hb₂ hε h₃ hsep hq
      ⟨by linarith [hε],hy₂.2⟩ (by linarith [hε])
      (fun r hr => ⟨(hρ r hr).1,(hρ r hr).2.2.2⟩) hμ hμ01 hμV hμ0 hμ1 hμB
  have hg5 : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g := by
    have heq : g ∘ (modelChange U).symm=g := rfl
    simpa only [heq] using D₀.smooth.comp (modelChange U).symm.contMDiff
  obtain ⟨hkp,hkq,i,hi,hi'⟩ := hgood
  have hEχ : ∀ r hr, (E.chart r hr).χ=(D.chart r hr).χ := fun r hr => (hEchart r hr).1
  have hEk : ∀ r hr, (E.chart r hr).k=(D.chart r hr).k := fun r hr => (hEchart r hr).2.1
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
  let ε' : ℝ := min ε (min (D₂.rm p hp^2/64) (D₂.rm q hq^2/64))
  have hε' : 0<ε' := lt_min hε (lt_min
    (by have := D₂.rm_pos p hp; positivity) (by have := D₂.rm_pos q hq; positivity))
  have hε'ε : ε'≤ε := min_le_left _ _
  have hε'p : 24*ε'<D₂.rm p hp^2 := by
    have hh : ε'≤D₂.rm p hp^2/64 := (min_le_right _ _).trans (min_le_left _ _)
    nlinarith [sq_pos_of_pos (D₂.rm_pos p hp)]
  have hε'q : 24*ε'<D₂.rm q hq^2 := by
    have hh : ε'≤D₂.rm q hq^2/64 := (min_le_right _ _).trans (min_le_right _ _)
    nlinarith [sq_pos_of_pos (D₂.rm_pos q hq)]
  have hgoodE' : FE.nativeGoodPairAt ε' p q hp hq :=
    FE.nativeGoodPairAt_of_le hg5 hε' hε'ε
      (by rw [hErm q hq]; linarith [(hrad q hq).2.1]) hgoodE
  have hgood₂ : F₂.nativeGoodPairAt ε' p q hp hq :=
    nativeGoodPairAt_of_positive_scalar FE F₂ hφ hm hb hφV (hDchart p hp).1 (hDchart q hq).1
      (hDchart p hp).2.1 (hDchart q hq).2.1 hrmp hgoodE'
  have hnewcrit := native_criticalSet_iff_of_modifiedWithin hcrit (hmod.mono ha₂ hb₂) hcrit₂
  have hktotal : ∀ r hr, (D₂.chart r hr).k=(D.chart r hr).k :=
    fun r hr => (hDchart r hr).2.1.trans (hEk r hr)
  have hsepweak : ∀ r (_hr : r∈crit), g r∉Ioo a₂ b₂ → g r<a₂ ∨ b₂<g r := by
    intro r hr hrI
    rcases hsep r hr hrI with h | h
    · left; nlinarith [sq_nonneg (D.chart r hr).R]
    · right; nlinarith [sq_nonneg (D.chart r hr).R]
  have hnewidx := native_index_order_of_lowered_height hktotal hidx hidx1 hsepweak hq hqI
    (y₂:=y₂) (show y₂∈Ioo a₂ b₂ from
      ⟨by linarith [h₃.1,hε,hy₂.1],by linarith [h₃.2,hε,hq₃,hy₂.2]⟩) hvalq
    (fun r hr hrq => hval r ((hcrit r).mp hr).2 hrq)
  exact ⟨μ,σ,D₁,K,Rn,rmn,E,FE,D₂,F₂,hσ,hσ',hσid,hσtrans,hKdef,hK,hKsub,hKi,heq,
    hmod,hcrit₂,hidx₂,hvalq,hval,hout,hN,hB,hT,hEchart,hErm,hEV,hRout,hDchart,hDrm,
    ⟨φ,hφ,⟨m,M₀,hm,hb⟩,hφV⟩,htan₂,hint₂,hend,hflow,
    ε',hε',hε'ε,hε'p,hε'q,hgood₂,hnewcrit,hnewidx⟩

end Poincare4D.NativeRelativeCriticalSwap.SingleTargetLowering
