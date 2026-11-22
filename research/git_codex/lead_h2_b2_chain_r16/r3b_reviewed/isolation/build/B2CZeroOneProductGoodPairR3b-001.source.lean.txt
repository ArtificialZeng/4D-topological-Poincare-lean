import B2CZeroOneProductPath
import B2CCompactWindowBackgroundR3
import B2CStripFormulaR3b
import NativeBridgeProducer

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology TopologicalSpace
open scoped Manifold ContDiff Topology Classical
namespace Poincare4D.B2S.ZeroOne
open Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open NativeRelativeCriticalSwap

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance : IsManifold fiveModel ∞ ProductNativeR3b := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ ProductNativeR3b
  infer_instance

namespace ProductBorn
variable (B : ProductBorn)

private theorem ambient_critical (x : ProductNativeR3b) :
    IsCriticalPointAt nativeModel B.T.val.f x ↔ x = B.p ∨ x = B.q := by
  have h : IsCriticalPointAt nativeModel B.T.val.f x ↔ x ∈ Crit B.T.val :=
    ⟨fun hx => ⟨mem_univ x,hx⟩,fun hx => hx.2⟩
  rw [h,B.critical]
  rfl

/-- The all-pairs construction on the compact active band selects its
actual good arm. This step uses the model's bounded path to its lower face. -/
theorem native_good_pair_window :
    ∃ (crit : Finset ProductNativeR3b)
      (G : GradientLikeStrip fiveModel B.T.val.f productBirthOuterA productBirthOuterB crit)
      (F : RelativeGradientFlow G) (ε : ℝ) (hp : B.p ∈ crit) (hq : B.q ∈ crit),
      (∀ x, x ∈ crit ↔ x = B.p ∨ x = B.q) ∧ 0 < ε ∧ 2*ε < G.rm B.q hq^2 ∧
      F.nativeGoodPairAt ε B.p B.q hp hq := by
  let : CompactSpace ProductNativeR3b := ⟨productTriadR2.compact⟩
  let f := B.T.val.f
  let a := productBirthOuterA
  let b := productBirthOuterB
  have hWindow : IsCompact (f ⁻¹' Icc a b) :=
    (isClosed_Icc.preimage B.T.val.smooth.continuous).isCompact
  have hFin : {x | f x ∈ Icc a b ∧ IsCriticalPointAt nativeModel f x}.Finite :=
    ((finite_singleton B.p).union (finite_singleton B.q)).subset
      (fun x hx => (B.ambient_critical x).mp hx.2)
  have hL (x) (hx : f x = a) : ¬ IsCriticalPointAt nativeModel f x := by
    intro h
    rcases (B.ambient_critical x).mp h with rfl | rfl
    · exact B.p_in_window.1.ne hx.symm
    · exact B.q_in_window.1.ne hx.symm
  have hR (x) (hx : f x = b) : ¬ IsCriticalPointAt nativeModel f x := by
    intro h
    rcases (B.ambient_critical x).mp h with rfl | rfl
    · exact B.p_in_window.2.ne hx
    · exact B.q_in_window.2.ne hx
  obtain ⟨K,hK⟩ := b2c_native_chart_background_in_room B.T.val.smooth hWindow hFin hL hR
    (fun x _ hc => B.T.val.nondegenerate x (mem_univ _) hc)
    (fun _ hx => B.band_nativeInterior hx) (originalCancellationRoom productBoundaryR2)
    (isOpen_interior.sdiff isClosed_closure) (fun _ hx _ => B.band_room hx)
  have hCrit (x : ProductNativeR3b) : x ∈ K.crit ↔ x = B.p ∨ x = B.q := by
    rw [K.critical,B.ambient_critical]
    constructor
    · exact And.right
    · rintro (rfl | rfl)
      · exact ⟨B.p_in_window,Or.inl rfl⟩
      · exact ⟨B.q_in_window,Or.inr rfl⟩
  have hp := (hCrit B.p).mpr (Or.inl rfl)
  have hq := (hCrit B.q).mpr (Or.inr rfl)
  obtain ⟨G,hG,htan,_,_⟩ := b2c_relative_gradient_strip_formulaR3b B.T.val.smooth K
  have hPhys (x) (hx : x ∈ K.crit) (y)
      (hy : y ∈ (G.chart x hx).χ '' Metric.ball 0 (G.chart x hx).R') :
      nativeModel.IsInteriorPoint y := by
    rw [(hG x hx).1,(hG x hx).2] at hy
    exact K.interior x hx y hy
  have hInd (x) (hx : x ∈ K.crit) : (G.chart x hx).k = Index B.T.val x :=
    (G.chart x hx).hkidx.symm.trans
      (DifferentialGeometry.Morse.sigNeg_chartHessianAt_transContinuousLinearEquiv
        nativeModel fiveCoordinates B.T.val.smooth
        (hPhys x hx x (G.chart x hx).p_mem_image_ball) ((K.critical x).mp hx).2)
  have hInj : InjOn f (↑K.crit : Set ProductNativeR3b) := by
    intro x hx y hy he
    rcases (hCrit x).mp hx with rfl | rfl <;> rcases (hCrit y).mp hy with rfl | rfl
    · rfl
    · exact (B.pq_order.ne he).elim
    · exact (B.pq_order.ne he.symm).elim
    · rfl
  have hIdx (x) (hx : x ∈ K.crit) (y) (hy : y ∈ K.crit)
      (h : (G.chart x hx).k < (G.chart y hy).k) : f x < f y := by
    rw [hInd x hx,hInd y hy] at h
    rcases (hCrit x).mp hx with rfl | rfl <;> rcases (hCrit y).mp hy with rfl | rfl
    · exact (lt_irrefl _ h).elim
    · exact B.pq_order
    · rw [B.q_index,B.p_index] at h; omega
    · exact (lt_irrefl _ h).elim
  have hf5 : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ f :=
    fiveCoordinates.contMDiff_transContinuousLinearEquiv_left.mpr B.T.val.smooth
  obtain ⟨ε,E,FE,r',hε,hr',_,hChart,hRad,_,hArm,_,_,_,_⟩ :=
    AllPairGeometry.exists_nativeAllPairs_of_original G hf5 htan hPhys hInj hIdx
  have hIndE (x) (hx : x ∈ K.crit) : (E.chart x hx).k = Index B.T.val x :=
    (hChart x hx).2.1.trans (hInd x hx)
  have hIdxE (x) (hx : x ∈ K.crit) (y) (hy : y ∈ K.crit)
      (h : (E.chart x hx).k < (E.chart y hy).k) : f x < f y := by
    apply hIdx x hx y hy
    rwa [← (hChart x hx).2.1,← (hChart y hy).2.1]
  have hE0 : (E.chart B.p hp).k = 0 := (hIndE B.p hp).trans B.p_index
  obtain ⟨y,γ,hy,hγ⟩ := B.bounded_lower_path
  have hyA : f y ≤ a := by change B.T.val.f y ≤ (1/4 : ℝ); rw [hy]; norm_num
  have hRadii (z) (hz : z ∈ K.crit) : 8*ε < E.rm z hz^2 := by linarith [(hRad z hz).2]
  obtain ⟨p,q,hp',hq',hGood⟩ := FE.exists_bridge_at_of_bounded_path hf5 hε hRadii hr'
    hIdxE hArm hInj hp hE0 hyA γ hγ
  have hpEq : p = B.p := by
    rcases (hCrit p).mp hp' with hyp | hyq
    · exact hyp
    · have hk := (hIndE p hp').symm.trans hGood.1
      rw [hyq,B.q_index] at hk
      omega
  have hqEq : q = B.q := by
    rcases (hCrit q).mp hq' with hyp | hyq
    · have hk := (hIndE q hq').symm.trans hGood.2.1
      rw [hyp,B.p_index] at hk
      omega
    · exact hyq
  subst p
  subst q
  exact ⟨K.crit,E,FE,ε,hp,hq,hCrit,hε,by linarith [hRadii B.q hq],hGood⟩

end ProductBorn
end Poincare4D.B2S.ZeroOne
