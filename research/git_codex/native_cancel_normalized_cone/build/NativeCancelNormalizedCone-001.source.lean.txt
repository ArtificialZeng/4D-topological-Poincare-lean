import NativeCancelOrientedAxisCone

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.CancelNormalizedCone
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open NativeTransverseFieldTargets CancelAxisTube

/-- The actual normalized strict cone fits the old closed cone after a real
width choice. This is a scalar comparison, not a supplied cone certificate. -/
theorem normalized_cone_comparison {A T δ N z : ℝ}
    (hA : 0<A) (hT : 0<T) (hT1 : T^2≤1/4) (hδ : 0<δ)
    (hδA : δ≤T*A/4)
    (hc : N^2-z^2<((T/2)^2+2*δ^2/A^2)*N^2) :
    N^2-z^2<T^2*z^2 := by
  have hδsq := pow_le_pow_left₀ hδ.le hδA 2
  have hdiv : 2*δ^2/A^2≤T^2/8 := by
    apply (div_le_iff₀ (sq_pos_of_pos hA)).mpr
    nlinarith
  have hcoef : (T/2)^2+2*δ^2/A^2≤T^2/2 := by nlinarith [sq_nonneg T]
  have hbound : N^2-z^2<(T^2/2)*N^2 :=
    hc.trans_le (mul_le_mul_of_nonneg_right hcoef (sq_nonneg N))
  have ha : N^2/2<z^2 := by
    have hm := mul_nonneg (sub_nonneg.mpr (show T^2≤1 by linarith)) (sq_nonneg N)
    nlinarith
  have hm := mul_le_mul_of_nonneg_left ha.le (sq_nonneg T)
  have hfinish : (T^2/2)*N^2≤T^2*z^2 := by nlinarith
  exact hbound.trans_le hfinish

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
  {crit : Finset (CappedCylinder (U:Set P))}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance
variable {D : GradientLikeStrip fiveModel g a b crit} {F : RelativeGradientFlow D}
  {p q : CappedCylinder (U:Set P)} {hp : p∈crit} {hq : q∈crit}

/-- Numeric constants and the true normalized strict hcone-domain conclusion.
Deliberately no hdB field and no cancellation-field assertion. -/
structure NativeCancelConeConsts (B : AxisData D F hp hq) (σ δPrime ε : ℝ) where
  δ : ℝ
  τ : ℝ
  hδ : 0<δ
  hτ : 0<τ
  hδδPrime : 2*δ<δPrime
  hδsq : 4*δ^2<ε
  hτ1 : τ^2≤1/4
  hcone : ∀ y : Fin 5→ℝ, B.ρA≤morseNorm 5 y → morseNorm 5 y≤B.ρB →
    B.perpSq y<(τ^2+2*δ^2/B.ρA^2)*morseNorm 5 y^2 → 0<B.axial y →
    (D.chart p hp).χ y∈B.orientedTube σ ∧
      ‖nativeTransverseZeta F hq (g q-B.ν) ((D.chart p hp).χ y)‖<δPrime

/-- A real producer of numeric constants plus the actual normalized strict
cone inclusion, using only raw actual arm orientation and the old axis data. -/
theorem exists_nativeCancelConeConsts (B : AxisData D F hp hq)
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    {σ δPrime ε : ℝ} (hσ : σ=1 ∨ σ=-1) (hσu : 0<σ*B.qUq B.u₀)
    (hδPrime : 0<δPrime) (hε : 0<ε) :
    Nonempty (NativeCancelConeConsts B σ δPrime ε) := by
  obtain ⟨Δ,T,hΔ,hΔmax,hT,hTmax,hT1,hΔA,hcone⟩ :=
    B.exists_oriented_cone_control hg hσ hσu hδPrime hδPrime (by norm_num : (0:ℝ)<1/2)
  let δ : ℝ := min (Δ/2) (min (δPrime/4) (min (Real.sqrt ε/4) (T*B.ρA/4)))
  let τ : ℝ := T/2
  have hδ : 0<δ := lt_min (by positivity)
    (lt_min (by positivity) (lt_min (by positivity) (by have := B.rhoA_pos;positivity)))
  have hτ : 0<τ := by dsimp [τ];positivity
  have hδPrimeBound : δ≤δPrime/4 :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hδsqrt : δ≤Real.sqrt ε/4 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδTA : δ≤T*B.ρA/4 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have h2δ : 2*δ<δPrime := by linarith
  have h4δ : 4*δ^2<ε := by
    have hh := pow_le_pow_left₀ hδ.le hδsqrt 2
    have hs := Real.sq_sqrt hε.le
    nlinarith
  have hτ1 : τ^2≤1/4 := by dsimp [τ];nlinarith [sq_nonneg T]
  refine ⟨⟨δ,τ,hδ,hτ,h2δ,h4δ,hτ1,fun y hyA hyB hc ha => ?_⟩⟩
  have hn : morseNorm 5 y^2-B.axial y^2<T^2*B.axial y^2 :=
    normalized_cone_comparison B.rhoA_pos hT hT1 hδ hδTA hc
  have hclosed : B.perpSq y≤T^2*B.axial y^2+2*Δ^2 := by
    change morseNorm 5 y^2-B.axial y^2≤_
    nlinarith [sq_nonneg Δ]
  have hneg : -Δ≤B.axial y := by linarith
  have hmem := hcone y hyA hyB hclosed hneg
  refine ⟨hmem.1,?_⟩
  have hz : nativeTransverseZeta F hq (g q-B.ν) ((D.chart p hp).χ y)∈Metric.ball 0 δPrime := hmem.2
  simpa only [Metric.mem_ball,dist_zero_right] using hz

end Poincare4D.NativeRelativeCriticalSwap.CancelNormalizedCone
