import B2SHeightMixedUniform

noncomputable section
open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff Classical RealInnerProductSpace

namespace Poincare4D.B2S

open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse.CellAttachment
open NativeRelativeCriticalSwap UpperTransverse

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D} {C : NativePair S}
  {X : OneCrossing C} (B : OriginalCommonRegularTube X)

def commonMixedNormSq (x : W U) : ℝ :=
  ‖lowerMixedRead B x‖ ^ 2 + ‖upperMixedRead B x‖ ^ 2

omit [T2Space P] in
theorem commonMixedNormSq_pos {x : W U} (h : (heightMixed B x).2 ≠ 0) :
    0 < commonMixedNormSq B x := by
  by_contra! hzero
  have hp : ‖lowerMixedRead B x‖ = 0 := by
    unfold commonMixedNormSq at hzero
    nlinarith [sq_nonneg ‖upperMixedRead B x‖, norm_nonneg (lowerMixedRead B x)]
  have hq : ‖upperMixedRead B x‖ = 0 := by
    unfold commonMixedNormSq at hzero
    nlinarith [sq_nonneg ‖lowerMixedRead B x‖, norm_nonneg (upperMixedRead B x)]
  exact h (Prod.ext (norm_eq_zero.mp hp) (norm_eq_zero.mp hq))

omit [T2Space P] in
/-- The sum of the perpendicular squares is controlled by the actual two
mixed squares. This implies a coercive gap between the two old potentials. -/
theorem common_potential_gap {K η : ℝ} (hK : 0 < K) (hη : 0 ≤ η) (hηK : η ≤ 1 / (4 * K ^ 2))
    {x : W U} (hx : PerpControlled B K x) :
    upperTransversePotential B.upper η x ≤
      lowerTubePotential X B.lower.sectionData B.lower.tail η x - commonMixedNormSq B x / 2 := by
  let M := ‖(heightMixed B x).2‖
  let A := commonMixedNormSq B x
  have hA0 : 0 ≤ A := by dsimp [A,commonMixedNormSq]; positivity
  have hM : M ^ 2 ≤ A := by
    change (max ‖lowerMixedRead B x‖ ‖upperMixedRead B x‖) ^ 2 ≤
      ‖lowerMixedRead B x‖ ^ 2 + ‖upperMixedRead B x‖ ^ 2
    rcases le_total ‖lowerMixedRead B x‖ ‖upperMixedRead B x‖ with h | h
    · rw [max_eq_right h]
      exact le_add_of_nonneg_left (sq_nonneg _)
    · rw [max_eq_left h]
      exact le_add_of_nonneg_right (sq_nonneg _)
  have hp := pow_le_pow_left₀ (norm_nonneg (commonLowerPerp B x)) hx.1 (2 : ℕ)
  have hq := pow_le_pow_left₀ (norm_nonneg (commonUpperPerp B x)) hx.2 (2 : ℕ)
  change ‖commonLowerPerp B x‖ ^ 2 ≤ (K * M) ^ 2 at hp
  change ‖commonUpperPerp B x‖ ^ 2 ≤ (K * M) ^ 2 at hq
  have hKm := mul_le_mul_of_nonneg_left hM (sq_nonneg K)
  have hsum : ‖commonLowerPerp B x‖ ^ 2 + ‖commonUpperPerp B x‖ ^ 2 ≤ 2 * (K ^ 2 * A) := by
    rw [mul_pow] at hp hq
    linarith
  have hcoeff := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * K ^ 2)).mp hηK
  have hηsum : η * (‖commonLowerPerp B x‖ ^ 2 + ‖commonUpperPerp B x‖ ^ 2) ≤ A / 2 := calc
    _ ≤ η * (2 * (K ^ 2 * A)) := mul_le_mul_of_nonneg_left hsum hη
    _ = (2 * η * K ^ 2) * A := by ring
    _ ≤ (1 / 2 : ℝ) * A := mul_le_mul_of_nonneg_right (by linarith) hA0
    _ = A / 2 := by ring
  change η * ‖commonUpperPerp B x‖ ^ 2 - ‖upperMixedRead B x‖ ^ 2 ≤
    ‖lowerMixedRead B x‖ ^ 2 - η * ‖commonLowerPerp B x‖ ^ 2 - A / 2
  dsimp [A,commonMixedNormSq] at hηsum ⊢
  linarith

/-- A uniform off-axis gap on a compactly contained original flow
patch over a closed central band. The two potentials are the actual
original lower and upper chart potentials. -/
theorem exists_uniform_common_potential_gap {a b : ℝ} (hband : Icc a b ⊆ Ioo B.cp B.cq)
    (hspan : ∀ s ∈ Icc a b, transportedKernelSpan B (commonCenter B s)) :
    ∃ (O V : Set (W U)) (K η₀ : ℝ),
      IsOpen O ∧ O ⊆ B.domain ∧ commonCenter B '' Icc a b ⊆ O ∧
      IsOpen V ∧ X.gamma B.lower.sectionData.τ ∈ V ∧ IsCompact (closure V) ∧ closure V ⊆ B.V ∧
      (∀ y ∈ closure V, ∀ s ∈ Icc a b, commonRegularMove C B.cp s y ∈ O) ∧
      0 < K ∧ 0 < η₀ ∧ (∀ x ∈ O, PerpControlled B K x) ∧
      ∀ η ∈ Ioc 0 η₀, ∀ x ∈ O,
        upperTransversePotential B.upper η x ≤
          lowerTubePotential X B.lower.sectionData B.lower.tail η x - commonMixedNormSq B x / 2 ∧
        (x ∉ range X.gamma →
          upperTransversePotential B.upper η x < lowerTubePotential X B.lower.sectionData B.lower.tail η x) := by
  obtain ⟨O,K,hO,hK,hcover,hroom,_,hc⟩ := exists_uniform_perp_control B hband hspan
  obtain ⟨V,hV,hanchor,hcompact,hcl,hsw⟩ := exists_uniform_flow_patch B hO hcover
  let η₀ : ℝ := 1 / (4 * K ^ 2)
  refine ⟨O,V,K,η₀,hO,hroom,hcover,hV,hanchor,hcompact,hcl,hsw,hK,by dsimp [η₀]; positivity,
    fun x hx => (hc x hx).1,?_⟩
  intro η hη x hx
  have hgap := common_potential_gap B hK hη.1.le hη.2 (hc x hx).1
  refine ⟨hgap,fun hxγ => hgap.trans_lt ?_⟩
  have hpos := commonMixedNormSq_pos B (fun hzero => hxγ ((hc x hx).2.mp hzero))
  linarith

end Poincare4D.B2S
