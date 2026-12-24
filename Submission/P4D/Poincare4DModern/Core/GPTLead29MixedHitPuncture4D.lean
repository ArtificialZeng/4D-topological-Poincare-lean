import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25P1_41_PathSpecConverseAndPositiveGenus4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_V0_03D_02B_Sub24StepCNoUFAndClosedLoc4D

set_option maxSynthPendingDepth 3


set_option autoImplicit false

noncomputable section
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ,Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCaps Qv hLift} {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1}
  {G : Cdx25p1CorridorGenericFamily sep} {Sel : Extra05EPunctureSelection G}

/-- At a physical mixed crossing the Case-A selection forces the B source to be
punctured. It also determines the opposite point with its original parameter. -/
theorem gpt29_forced_mixed_puncture
    (hCase : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false)
    {x y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq}
    (hx : x.2.1.isRight = true) (hy : y.2.1.isRight = false)
    {u v : ClosedD2} (hit : (G.C x).disc.core u = (G.C y).disc.core v) :
    ∃ hu : u ∈ Sel.P x, Sel.partner x ⟨u,hu⟩ = (y,v) ∧ v ∉ Sel.P y := by
  classical
  have hxy : x ≠ y := by rintro rfl; simp [hx] at hy
  have off : v ∉ Sel.P y := by
    intro hv
    let b : Sel.P y := ⟨v,hv⟩
    rcases Sel.partner_unique y b x u ((Sel.partner_hit y b).symm.trans hit.symm) with h | h
    · exact hxy (congrArg Prod.fst h)
    · have hf := hCase ⟨y,b⟩
      change (Sel.partner y b).1.2.1.isRight = false at hf
      rw [← h] at hf
      exact Bool.noConfusion (hx.symm.trans hf)
  have hu : u ∈ Sel.P x := by
    by_contra h
    exact Sel.pair_disj_off_P x y hxy u v h off hit
  refine ⟨hu, ?_, off⟩
  rcases Sel.partner_unique x ⟨u,hu⟩ y v ((Sel.partner_hit x ⟨u,hu⟩).symm.trans hit) with h | h
  · exact (hxy (congrArg Prod.fst h.symm)).elim
  · exact h.symm

/-- Fix the body before the crossing. The same conclusion can therefore be
used on a body already selected to carry a longitude cap. -/
theorem gpt29_mixed_hit_on_fixed_body
    (D : CdxUltra25SelectedWideBodyData Sel)
    (hCase : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false)
    {x y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq}
    (hx : x.2.1.isRight = true) (hy : y.2.1.isRight = false)
    {u v : ClosedD2} (hit : (G.C x).disc.core u = (G.C y).disc.core v) :
    ∃ (j : Fin (D.Body.branch x).genus)
      (hu : u ∈ Sel.P x),
      cdx25p1_selectedPunc D x j = ⟨x,u,hu⟩ ∧
      Sel.partner x ⟨u,hu⟩ = (y,v) ∧ v ∉ Sel.P y ∧
      ∃ d : ℝ, 0 < d ∧ d ≤ 1/16 ∧
        ∀ q : unitInterval × attachingRegion, 0 < (q.1 : ℝ) →
          cdxUltra25_widePlanTEnd D.W.old ⟨x,u,hu⟩ (D.GN.glued ⟨x,u,hu⟩).sgnV1
            (cdxUltra25_wideExitRawFramed d q) ∉ ⋃ z, (D.Body.branch z).bodyEnv := by
  obtain ⟨hu,partner,off⟩ := gpt29_forced_mixed_puncture hCase hx hy hit
  obtain ⟨j,hj⟩ := cdx25p1_selectedWide_realizes_puncture D ⟨x,u,hu⟩
  change cdx25p1_selectedPunc D x j = ⟨x,u,hu⟩ at hj
  refine ⟨j,hu,hj,partner,off,?_⟩
  let Exit (p : S2BPuncIdx Sel) : Prop :=
    ∃ d : ℝ, 0 < d ∧ d ≤ 1/16 ∧
      ∀ q : unitInterval × attachingRegion, 0 < (q.1 : ℝ) →
        cdxUltra25_widePlanTEnd D.W.old p (D.GN.glued p).sgnV1
          (cdxUltra25_wideExitRawFramed d q) ∉ ⋃ z, (D.Body.branch z).bodyEnv
  exact (congrArg Exit hj).mp (cdx25p1_selectedWide_meridian_room D x j)

/-- Choose one body for all actual mixed crossings of the original cap family. -/
theorem gpt29_realize_mixed_hit
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift) {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hClear : V0Stage1ClearV3_ClosedLoc ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (hCase : ∀ p : S2BPuncIdx Sel, (Sel.partner p.1 p.2).1.2.1.isRight = false) :
    ∃ D : CdxUltra25SelectedWideBodyData Sel, ∀
      {x y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq}
      (_ : x.2.1.isRight = true) (_ : y.2.1.isRight = false)
      {u v : ClosedD2} (_ : (G.C x).disc.core u = (G.C y).disc.core v),
    ∃ (j : Fin (D.Body.branch x).genus)
      (hu : u ∈ Sel.P x),
      cdx25p1_selectedPunc D x j = ⟨x,u,hu⟩ ∧
      Sel.partner x ⟨u,hu⟩ = (y,v) ∧ v ∉ Sel.P y ∧
      ∃ d : ℝ, 0 < d ∧ d ≤ 1/16 ∧
        ∀ q : unitInterval × attachingRegion, 0 < (q.1 : ℝ) →
          cdxUltra25_widePlanTEnd D.W.old ⟨x,u,hu⟩ (D.GN.glued ⟨x,u,hu⟩).sgnV1
            (cdxUltra25_wideExitRawFramed d q) ∉ ⋃ z, (D.Body.branch z).bodyEnv := by
  obtain ⟨D⟩ := cdxUltra25_exists_selectedWideBodyData_limitClear hFull subset_union_right
    hClear.1.1 hClear.1.2.1 Sel (cdxUltra25_selectedLimitClear_of_closedLoc hClear.2) hCase
  refine ⟨D, ?_⟩
  intro x y hx hy u v hit
  exact gpt29_mixed_hit_on_fixed_body D hCase hx hy hit

#print axioms gpt29_forced_mixed_puncture
#print axioms gpt29_mixed_hit_on_fixed_body
#print axioms gpt29_realize_mixed_hit
end Poincare4DModern.Core
