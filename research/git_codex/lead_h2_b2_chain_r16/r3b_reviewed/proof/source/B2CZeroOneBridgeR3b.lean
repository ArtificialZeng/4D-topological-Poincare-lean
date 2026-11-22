import B2CZeroOnePreparationR3b
import NativeBridgeProducer

noncomputable section
set_option autoImplicit false
open Set Function TopologicalSpace
open scoped Manifold ContDiff
namespace Poincare4D.B2S.StandaloneR3b
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse NativeRelativeCriticalSwap

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
  {Z : RelTriad U} {D : BoundaryData Z}

private local instance : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ (W U)
  infer_instance

omit [T2Space P] in
/-- The required bounded path is the path of the same chunk, included
pointwise into the ambient cylinder. -/
theorem path_from_minimum_to_lowerR3b (hπ : Pi1Data Z) {S : MorseState D}
    {p : W U} (hp : p ∈ Crit S) :
    ∃ (q : W U) (γ : Path p q), q ∈ Z.lower ∧ S.f q = 0 ∧
      ∀ t, γ t ∈ Z.carrier ∧ S.f (γ t) ≤ 1 := by
  obtain ⟨q,⟨γ⟩⟩ := hπ.lower_meets ⟨p,hp.1⟩
  have hqN : q.val ∈ D.N := by
    apply D.faces_in
    rw [Z.boundary_eq]
    exact Or.inl (Or.inl q.property)
  let G : Path p q.val := γ.map continuous_subtype_val
  exact ⟨q.val,G,q.property,(S.fixed hqN).trans (D.lower q.val q.property),
    fun t => ⟨(γ t).property,(S.range _ (γ t).property).2⟩⟩

/-- The native bridge producer yields the actual two-arm geometry on a
wide strip. Its restriction to a literal two-critical active strip is
a separate geometric step. -/
theorem exists_native_zero_one_bridgeR3b {A : AdmissibleInputR3 D}
    (S : AdmissibleState A) (hπ : Pi1Data Z) (hord : Ordered S.val)
    (hsep : InjOn S.val.f (Crit S.val)) (hpos : 0 < countIndex S.val 0)
    {crit : Finset (W U)} (G : GradientLikeStrip fiveModel S.val.f 0 1 crit)
    (hcrit : ∀ x, x ∈ crit ↔ x ∈ Crit S.val)
    (htan : NativeFlow.TangentToEnds U (toNativeField G.V))
    (hint : ∀ p hp x, x ∈ (G.chart p hp).χ '' Metric.ball 0 (G.chart p hp).R' →
      nativeModel.IsInteriorPoint x) :
    ∃ (ε : ℝ) (E : GradientLikeStrip fiveModel S.val.f 0 1 crit)
      (F : RelativeGradientFlow E) (p q : W U) (hp : p ∈ crit) (hq : q ∈ crit),
      0 < ε ∧ F.nativeGoodPairAt ε p q hp hq ∧ Index S.val p = 0 ∧ Index S.val q = 1 := by
  have hMin : ∃ p ∈ Crit S.val, Index S.val p = 0 := by
    by_contra! h
    exact (Nat.ne_of_gt hpos) ((b2c_countIndex_zero_iff S.val 0).mpr h)
  obtain ⟨p₀,hp₀,hk₀⟩ := hMin
  have hG₀ := (hcrit p₀).mpr hp₀
  have hf5 : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ S.val.f :=
    fiveCoordinates.contMDiff_transContinuousLinearEquiv_left.mpr S.val.smooth
  have hIndex (x : W U) (hx : x ∈ crit) : (G.chart x hx).k = Index S.val x :=
    (G.chart x hx).hkidx.symm.trans
      (DifferentialGeometry.Morse.sigNeg_chartHessianAt_transContinuousLinearEquiv nativeModel
        fiveCoordinates S.val.smooth (state_critical_native_interior S.val ((hcrit x).mp hx))
        ((hcrit x).mp hx).2)
  obtain ⟨q₀,γ,_,hZero,hγ⟩ := path_from_minimum_to_lowerR3b hπ hp₀
  have hInj : InjOn S.val.f (↑crit : Set (W U)) :=
    fun x hx y hy he => hsep ((hcrit x).mp hx) ((hcrit y).mp hy) he
  have hOrd (x : W U) (hx : x ∈ crit) (y : W U) (hy : y ∈ crit)
      (h : (G.chart x hx).k < (G.chart y hy).k) : S.val.f x < S.val.f y := by
    rw [hIndex x hx,hIndex y hy] at h
    exact hord x ((hcrit x).mp hx) y ((hcrit y).mp hy) h
  obtain ⟨ε,E,F,hε,⟨p,q,hp,hq,hGood⟩,hCharts,_⟩ :=
    BridgeProducer.exists_nativeGoodPair_of_original G hf5 htan hint hInj hOrd
      hG₀ ((hIndex p₀ hG₀).trans hk₀) hZero.le γ (fun t => (hγ t).2)
  have hp0 : (E.chart p hp).k = 0 := hGood.1
  obtain ⟨hq1,_⟩ := hGood.2
  exact ⟨ε,E,F,p,q,hp,hq,hε,hGood,((hCharts p hp).2.1.trans (hIndex p hp)).symm.trans hp0,
    ((hCharts q hq).2.1.trans (hIndex q hq)).symm.trans hq1⟩

end Poincare4D.B2S.StandaloneR3b
