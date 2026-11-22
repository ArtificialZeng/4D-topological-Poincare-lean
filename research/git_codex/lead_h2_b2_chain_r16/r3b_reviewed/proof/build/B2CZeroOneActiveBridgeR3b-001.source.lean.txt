import B2CZeroOneBridgeR3b
import B2CProductSidedInputR3b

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

/-- The native bridge producer yields the actual two-arm geometry on a
wide strip. Its restriction to a literal two-critical active strip is
a separate geometric step. -/
theorem exists_native_zero_one_bridge_of_bounded_pathR3b {A : AdmissibleInputR3 D}
    (S : AdmissibleState A) (hord : Ordered S.val)
    (hsep : InjOn S.val.f (Crit S.val)) (hpos : 0 < countIndex S.val 0)
    {a b : ℝ} {crit : Finset (W U)} (G : GradientLikeStrip fiveModel S.val.f a b crit)
    (paths : ∀ p ∈ Crit S.val, Index S.val p = 0 →
      ∃ (q : W U) (γ : Path p q), S.val.f q ≤ a ∧ ∀ t, S.val.f (γ t) ≤ b)
    (hcrit : ∀ x, x ∈ crit ↔ x ∈ Crit S.val)
    (htan : NativeFlow.TangentToEnds U (toNativeField G.V))
    (hint : ∀ p hp x, x ∈ (G.chart p hp).χ '' Metric.ball 0 (G.chart p hp).R' →
      nativeModel.IsInteriorPoint x) :
    ∃ (ε : ℝ) (E : GradientLikeStrip fiveModel S.val.f a b crit)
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
  obtain ⟨q₀,γ,hZero,hγ⟩ := paths p₀ hp₀ hk₀
  have hInj : InjOn S.val.f (↑crit : Set (W U)) :=
    fun x hx y hy he => hsep ((hcrit x).mp hx) ((hcrit y).mp hy) he
  have hOrd (x : W U) (hx : x ∈ crit) (y : W U) (hy : y ∈ crit)
      (h : (G.chart x hx).k < (G.chart y hy).k) : S.val.f x < S.val.f y := by
    rw [hIndex x hx,hIndex y hy] at h
    exact hord x ((hcrit x).mp hx) y ((hcrit y).mp hy) h
  obtain ⟨ε,E,F,hε,⟨p,q,hp,hq,hGood⟩,hCharts,_⟩ :=
    BridgeProducer.exists_nativeGoodPair_of_original G hf5 htan hint hInj hOrd
      hG₀ ((hIndex p₀ hG₀).trans hk₀) hZero γ hγ
  have hp0 : (E.chart p hp).k = 0 := hGood.1
  obtain ⟨hq1,_⟩ := hGood.2
  exact ⟨ε,E,F,p,q,hp,hq,hε,hGood,((hCharts p hp).2.1.trans (hIndex p hp)).symm.trans hp0,
    ((hCharts q hq).2.1.trans (hIndex q hq)).symm.trans hq1⟩

/-- The wide [0,1] shortcut cannot serve the product: on a physical end
the product height is fixed and an end-tangent field has zero rate. -/
theorem product_no_tangent_whole_height_stripR3b
    (S : MorseState productBoundaryR2) {crit : Finset (W productCapR2)}
    (G : GradientLikeStrip fiveModel S.f 0 1 crit) :
    ¬ NativeFlow.TangentToEnds productCapR2 (toNativeField G.V) := by
  intro ht
  let z : Sphere4 := Classical.choice inferInstance
  let x := bottom (productCapR2 : Set Sphere4) z
  have hx : x ∈ productTriadR2.lower := mem_range_self z
  have hxN : x ∈ productBoundaryR2.N := productBoundaryR2.faces_in (Or.inl hx)
  have hxH : S.f x = 0 := (S.fixed hxN).trans (productBoundaryR2.lower x hx)
  have hRate : dfV fiveModel S.f G.V x = -1 := by
    have hw : S.f x ∈ Icc (0 : ℝ) 1 := by
      rw [hxH]
      exact left_mem_Icc.mpr zero_le_one
    apply G.unit x hw
    intro r hr h
    have hSmall : (G.chart r hr).r₀ ≤ (G.chart r hr).R' := by
      linarith [(G.chart r hr).hr₀,(G.chart r hr).hr₀R,(G.chart r hr).hRR']
    have hm := (G.chart r hr).image_lt_subset_image_ball hSmall h
    have hgt := (G.inStrip r hr hm).1
    rw [hxH] at hgt
    exact (lt_irrefl 0) hgt
  let V := toNativeField G.V
  have hV : toFiveField V = G.V := funext (toFiveField_toNativeField G.V)
  rw [← hV,toFiveField_rate S.f S.smooth,
    state_base_mfderiv_on_closed_collar S (subset_closure hxN)] at hRate
  have hZero := ht x (Or.inl (mem_range_self z))
  change (mfderiv nativeModel 𝓘(ℝ,ℝ) productBoundaryR2.base x) (V x) = (0 : ℝ) at hZero
  exact (by norm_num : (0 : ℝ) ≠ -1) (hZero.symm.trans hRate)

end Poincare4D.B2S.StandaloneR3b
