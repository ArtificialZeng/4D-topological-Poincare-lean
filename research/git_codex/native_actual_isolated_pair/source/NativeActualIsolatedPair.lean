import NativeQuantitativeMoves
import NativeIsolatedRestriction

/-! Actual isolation on the original native W. Both the quantitative moves
and the final two-critical restriction are produced internally from the
original honest inputs; neither is a certificate assumption. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap.ActualIsolatedPair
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

omit [T2Space P] in
/-- The actual original inputs produce a literal two-move function with
original Morse data and compact interior support, then an actual native strip
with critical set {p,q}, regular cuts, goodPair and the middle-ball exclusion.
The restricted field and flow are globally the actual moved field and flow;
on both physical ends they agree with the original field and all-real flow. -/
theorem exists_native_actual_isolated_pair
    [_instT2 : T2Space P]
    (D₀ : OriginalMorseData U g f₀ f₁)
    {D : GradientLikeStrip fiveModel g a b crit} (F : RelativeGradientFlow D)
    (hcrit : ∀ x, x∈crit ↔ g x∈Ioo a b ∧ IsCriticalPointAt nativeModel g x)
    (htan : NativeFlow.TangentToEnds U (toNativeField D.V))
    (hint : ∀ r hr x, x∈(D.chart r hr).χ '' Metric.ball 0 (D.chart r hr).R' →
      nativeModel.IsInteriorPoint x)
    (hinj : Set.InjOn g (crit:Set (CappedCylinder (U:Set P))))
    (hidx : ∀ r hr s hs, (D.chart r hr).k<(D.chart s hs).k → g r<g s)
    {G ε r' : ℝ} (hG : 0<G) (hε : 0<ε) (hr'ε : r'^2<ε)
    (hRG : ∀ r hr, (D.chart r hr).R^2≤G)
    (hgap : ∀ r∈crit, ∀ s∈crit, g r<g s → g r+16*G<g s)
    (hab : ∀ r∈crit, a+16*G<g r ∧ g r+16*G<b)
    (hrad : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 24*ε<D.rm r hr^2 ∧ (D.chart r hr).r₀<r')
    (horbit : ∀ p hp q hq, (D.chart p hp).k=1 → (D.chart q hq).k=1 → g p<g q →
      ∀ x∈(D.chart p hp).χ '' {y | morseNorm 5 y<r'}, ∀ t,
        F.flow t x∉(D.chart q hq).χ '' {y | morseNorm 5 y<r'})
    {p q : CappedCylinder (U:Set P)} (hp : p∈crit) (hq : q∈crit)
    (hgood : F.nativeGoodPairAt ε p q hp hq) :
    ∃ (g₂ : CappedCylinder (U:Set P)→ℝ) (Dorig : OriginalMorseData U g₂ f₀ f₁)
      (K : Set (CappedCylinder (U:Set P)))
      (Dmove : GradientLikeStrip fiveModel g₂ a b crit) (Fmove : RelativeGradientFlow Dmove)
      (ε' v₀ : ℝ)
      (D' : GradientLikeStrip fiveModel g₂ (v₀+2*G) (v₀+10*G) {p,q})
      (F' : RelativeGradientFlow D'),
      (∃ μq σq μp σp, g₂=Rearrange.rearranged (Rearrange.rearranged g μq σq) μp σp) ∧
      IsCompact K ∧ K⊆g ⁻¹' Ioo a b ∧ (∀ x∈K, nativeModel.IsInteriorPoint x) ∧
      EqOn g₂ g Kᶜ ∧ ModifiedWithin g a b g₂ ∧
      (∀ x, IsCriticalPointAt nativeModel g₂ x ↔ IsCriticalPointAt nativeModel g x) ∧
      (∀ x, IsCriticalPointAt nativeModel g x → morseIndex nativeModel g₂ x=morseIndex nativeModel g x) ∧
      (∀ x, IsCriticalPointAt nativeModel g x → x≠p → x≠q → g₂ x=g x) ∧
      Dorig.neighborhood=D₀.neighborhood ∧
      Dorig.bottom_neighborhood=D₀.bottom_neighborhood\K ∧
      Dorig.top_neighborhood=D₀.top_neighborhood\K ∧
      (∀ x, x∈crit ↔ g₂ x∈Ioo a b ∧ IsCriticalPointAt nativeModel g₂ x) ∧
      p≠q ∧ 0<ε' ∧ ε'≤ε ∧ 24*ε'<G ∧
      g₂ p=v₀+4*G ∧ g₂ q=v₀+8*G ∧
      a<v₀+2*G ∧ v₀+2*G<g₂ p ∧ g₂ p<g₂ q ∧ g₂ q<v₀+10*G ∧ v₀+10*G<b ∧
      (∀ x, g₂ x=v₀+2*G ∨ g₂ x=v₀+10*G → ¬IsCriticalPointAt nativeModel g₂ x) ∧
      (∀ x, x∈({p,q}:Finset (CappedCylinder (U:Set P))) ↔
        g₂ x∈Ioo (v₀+2*G) (v₀+10*G) ∧ IsCriticalPointAt nativeModel g₂ x) ∧
      F'.nativeGoodPairAt ε' p q (by simp) (by simp) ∧
      (∀ r hr, (D'.chart r hr).r₀^2<2*ε' ∧ 8*ε'<D'.rm r hr^2) ∧
      g₂ p+2*ε'<g₂ q ∧
      (∀ y, g₂ y∈Icc (g₂ p+ε') (g₂ q-ε') → ∀ r hr,
        y∉(D'.chart r hr).χ '' {z | morseNorm 5 z<(D'.chart r hr).r₀}) ∧
      (D'.chart p (by simp)).χ=(D.chart p hp).χ ∧
      (D'.chart q (by simp)).χ=(D.chart q hq).χ ∧
      (∀ x, D'.V x=Dmove.V x) ∧ (∀ x t, F'.flow t x=Fmove.flow t x) ∧
      NativeFlow.TangentToEnds U (toNativeField Dmove.V) ∧
      NativeFlow.TangentToEnds U (toNativeField D'.V) ∧
      (∀ r hr x, x∈(Dmove.chart r hr).χ '' Metric.ball 0 (Dmove.chart r hr).R' →
        nativeModel.IsInteriorPoint x) ∧
      (∀ x∈range (bottom (U:Set P)) ∪ range (top (U:Set P)),
        toNativeField D'.V x=toNativeField D.V x) ∧
      (∀ x∈range (bottom (U:Set P)) ∪ range (top (U:Set P)),
        ∀ t, F'.flow t x=F.flow t x) := by
  obtain ⟨g₂,Dorig,K,Dmove,Fmove,ε',v₀,hcomposition,hK,hKsub,hKi,heq,hmod,hcritical,hindices,
      hother,hN,hB,hT,hav₀,hv₀b,hgp,hgq,hlow,hhigh,hcharts,hradpq,hε',hε'ε,hεG,
      hgoodmove,hcritmove,htanmove,hintmove,hendmove,hflowmove⟩ :=
    QuantitativeMoves.exists_native_quantitative_moves D₀ F hcrit htan hint hinj hidx
      hG hε hr'ε hRG hgap hab hrad horbit hp hq hgood
  have hε'G : 24*ε'<G := (mul_le_mul_of_nonneg_left hε'ε (by norm_num)).trans_lt hεG
  obtain ⟨D',F',ha',hpa',hpq',hqb',hb',hreg,honlytwo,hgood',hradii,hgap',hmid,hV,hflow,hχp,hχq⟩ :=
    IsolatedRestrictionTargets.nativeIsolatedRestrictionTarget_proof Dmove Fmove hcritmove
      hG hε' hε'G hav₀ hv₀b (fun r hr => ⟨(hcharts r hr).2.2.2.1,(hcharts r hr).2.2.1⟩)
      hp hq hgoodmove hgp hgq (fun r hr hrp hk => hlow r hr hk hrp)
      (fun r hr hrq hk => hhigh r hr hk hrq) hradpq
  have hpq : p≠q := by
    intro h
    subst q
    have hk0 := hgood.1
    have hk1 := hgood.2.1
    omega
  have hnativeV : toNativeField D'.V=toNativeField Dmove.V := by
    funext x
    exact congrArg (mfderiv fiveModel nativeModel (modelChange U).symm x) (hV x)
  have htan' : NativeFlow.TangentToEnds U (toNativeField D'.V) := by
    rw [hnativeV]
    exact htanmove
  refine ⟨g₂,Dorig,K,Dmove,Fmove,ε',v₀,D',F',hcomposition,hK,hKsub,hKi,heq,hmod,hcritical,
    hindices,hother,hN,hB,hT,hcritmove,hpq,hε',hε'ε,hε'G,hgp,hgq,ha',hpa',hpq',hqb',hb',
    hreg,honlytwo,hgood',hradii,hgap',hmid,hχp.trans (hcharts p hp).1,
    hχq.trans (hcharts q hq).1,hV,hflow,htanmove,htan',hintmove,?_,?_⟩
  · intro x hx
    rw [hnativeV]
    exact hendmove x hx
  · intro x hx t
    exact (hflow x t).trans (hflowmove x hx t)

end Poincare4D.NativeRelativeCriticalSwap.ActualIsolatedPair
