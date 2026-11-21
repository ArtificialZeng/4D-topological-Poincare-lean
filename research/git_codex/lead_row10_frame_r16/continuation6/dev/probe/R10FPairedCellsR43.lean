import R10FProperFromBareR43
import R10FPlacementFamily

noncomputable section
set_option autoImplicit false
open Set Metric Topology Function
open scoped ContinuousMap

namespace Poincare4D.R10F.R43

open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 JointAssociation JointAssociationR4 ActualBetaDesignR4
open R41 (FourBall ClosedFourBall)
open R42

variable {T : LevelTree} {D : SBDefiningData T} {O : OrderedAssociation T}
  {Y : Type} [MetricSpace Y] (M : MeetingR4 O D Y)

def pairedCarrier (n : ℕ) : Set D.K :=
  (Subtype.val : D.Retained → D.K) ''
    (range (M.B.disk n) ∪ gapForR4 M.B (M.gapIndex (some (M.diskIndex n))))

theorem pairedCarrier_compact (H : BareGapCompactLeaf M) (n : ℕ) :
    IsCompact (pairedCarrier M n) :=
  ((isCompact_range (M.B.disk n).continuous).union (H _)).image continuous_subtype_val

/-- The closed design comparison covers the boundary of a gap. Every actual
pair also has a point in the omitted component itself. -/
theorem pairedCarrier_meets_complement (n : ℕ) :
    (pairedCarrier M n ∩ M.B.designᶜ).Nonempty := by
  let j : M.B.Unexplored := Quotient.out (M.gapIndex (some (M.diskIndex n)))
  have hj : j.val ∈ gapForR4 M.B (M.gapIndex (some (M.diskIndex n))) :=
    subset_closure (mem_connectedComponentIn j.2)
  exact ⟨j.val.val,⟨j.val,Or.inr hj,rfl⟩,j.2⟩

local notation "E₄" => EuclideanSpace ℝ (Fin 4)

/-- A compact set admitted to one actual open chart has a closed chart ball
hull inside that same chart. -/
theorem compact_in_chart_has_ball {X : Type} [TopologicalSpace X] [T2Space X]
    {u : E₄ → X} (hu : IsEmbedding u) {K : Set X} (hK : IsCompact K)
    (hKu : K ⊆ range u) :
    ∃ B : ClosedFourBall X, K ⊆ range B.chart ∧ range B.chart ⊆ range u := by
  obtain ⟨r,hr,hKr⟩ := (hu.isInducing.isCompact_preimage' hK hKu).isBounded.subset_closedBall_lt 0 0
  let a : E₄ ≃ₜ E₄ := Homeomorph.smulOfNeZero r hr.ne'
  let g : FourBall → X := u ∘ a ∘ Subtype.val
  have he : IsEmbedding g := hu.comp (a.isEmbedding.comp IsEmbedding.subtypeVal)
  let : CompactSpace FourBall := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let B : ClosedFourBall X := ⟨⟨g,he.continuous⟩,he.continuous.isClosedEmbedding he.injective⟩
  refine ⟨B,?_,?_⟩
  · intro x hx
    obtain ⟨w,rfl⟩ := hKu hx
    have hn : ‖w‖ ≤ r := mem_closedBall_zero_iff.mp (hKr hx)
    have ha : ‖r⁻¹ • w‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
      exact (mul_le_mul_of_nonneg_left hn (inv_nonneg.mpr hr.le)).trans
        (inv_mul_cancel₀ hr.ne').le
    refine ⟨⟨r⁻¹ • w,mem_closedBall_zero_iff.mpr ha⟩,?_⟩
    change u (r • (r⁻¹ • w)) = u w
    rw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
  · rintro _ ⟨x,rfl⟩
    exact ⟨a x.val,rfl⟩

/-- A sufficient geometric chart route for the paired cells. The chart
carriers here are in the compact actual quotient, with both parts of each pair. -/
def PairedChartLeaf : Prop :=
  ∃ m : MetricSpace D.K,
    m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace D.K) ∧
    ∃ u : ℕ → (E₄ → D.K), (∀ n, IsOpenEmbedding (u n)) ∧
      (∀ n, pairedCarrier M n ⊆ range (u n)) ∧
      (letI := m; ∀ ε : ℝ, 0 < ε → {n | ε ≤ diam (range (u n))}.Finite)

theorem upperDiagonal_of_pairedCharts (hD : R10F.DefinesActual D)
    (H : BareGapCompactLeaf M) (C : PairedChartLeaf M) : M.upperDiagonalControlTarget := by
  obtain ⟨m,hm,u,hu,hp,hn⟩ := C
  have hregion : D.region = CorrectedPresentation.definingRegion T := by
    change D = ActualStableStage.definingData T D.infinite at hD
    rw [hD]
    rfl
  letI : T2Space D.K := CorrectedPresentation.definingQuotientT2 D hregion
  have h (n : ℕ) : ∃ B : ClosedFourBall D.K,
      pairedCarrier M n ⊆ range B.chart ∧ range B.chart ⊆ range (u n) :=
    compact_in_chart_has_ball (hu n).isEmbedding (pairedCarrier_compact M H n) (hp n)
  choose B hB hBu using h
  refine ⟨m,hm,fun n => (B n).chart,fun n => (B n).embedding.isEmbedding,?_,hB⟩
  have hcompact : IsCompact (univ : Set D.K) := isCompact_univ
  letI := m
  intro ε hε
  apply (hn ε hε).subset
  intro n hlarge
  have hbounded : Bornology.IsBounded (range (u n)) := by
    have hc : @IsCompact D.K m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace univ :=
      hm.symm ▸ hcompact
    exact hc.isBounded.subset (subset_univ _)
  exact hlarge.trans (diam_mono (hBu n) hbounded)

end Poincare4D.R10F.R43
