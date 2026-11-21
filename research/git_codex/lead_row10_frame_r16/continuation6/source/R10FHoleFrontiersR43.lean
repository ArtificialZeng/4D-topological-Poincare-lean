import R10FDesignFibersR43
import IdealHoles
import IdealHandleSanity

noncomputable section
set_option autoImplicit false
open Set Topology Metric

namespace Poincare4D.R10F.R43

open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 JointAssociation JointAssociationR4 ActualBetaDesignR4
open IdealDesign IdealHandleModel ActualAlphaDesign
open Poincare4D.BingShrinking.Whitehead (Ambient)
open DS045CantorGapIntervals (closedGap leftEndpoint rightEndpoint wordMap)

theorem wordMap_in_open_unit (w : List Bool) {t : ℝ} (h : t ∈ Ioo (0 : ℝ) 1) :
    wordMap w t ∈ Ioo (0 : ℝ) 1 := by
  induction w with
  | nil => exact h
  | cons d w ih =>
    rw [wordMap_cons_eq]
    cases d <;> constructor <;> simp_all <;> linarith [ih.1,ih.2]

theorem closedGap_in_open_unit (w : List Bool) {t : ℝ} (h : t ∈ closedGap w) :
    t ∈ Ioo (0 : ℝ) 1 := by
  have hl := (wordMap_in_open_unit w (t := 1/3) ⟨by norm_num,by norm_num⟩).1
  have hr := (wordMap_in_open_unit w (t := 2/3) ⟨by norm_num,by norm_num⟩).2
  exact ⟨hl.trans_le h.1,h.2.trans_lt hr⟩

theorem modelHole_compact (S : CantorTreeCode) (j : HoleIndex S) :
    IsCompact (modelHole S j) := by
  cases j with
  | none =>
    let i : Handle → ℂ × ℂ := Subtype.val
    let K : Set (ℂ × ℂ) := closedBall 0 3 ×ˢ closedBall 0 1
    have hK : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
    have hi : K ⊆ range i := by
      rintro z ⟨h₁,h₂⟩
      refine ⟨⟨z,?_,?_⟩,rfl⟩
      · exact (mem_closedBall_zero_iff.mp h₁).trans (by norm_num)
      · exact (mem_closedBall_zero_iff.mp h₂).trans_lt (by norm_num)
    have hC : modelHole S none = i ⁻¹' K := by ext x; simp [modelHole,typeIII,i,K]
    rw [hC]
    exact IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hK hi
  | some j =>
    let K := closedHole j.1 j.2.val
    let i : Annular → Ambient := Subtype.val
    have hK : IsCompact K := isCompact_closedHole _ _
    have hi : K ⊆ range i := by
      intro z hz
      have h := closedGap_in_open_unit _ hz.2
      exact ⟨⟨z,h.1,h.2,((closedHole_subset_coreU _ _ hz).2).trans (by norm_num)⟩,rfl⟩
    exact (IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hK hi).image continuous_chart

theorem compact_actual_hole_frontier {T : LevelTree} {O : OrderedAssociation T}
    {D : SBDefiningData T} {Y : Type} [MetricSpace Y] (M : MeetingR4 O D Y)
    (i : HoleIndex O.readout) : IsCompact (frontier (gapForR4 M.B (M.gapIndex i))) := by
  let K := frontier (modelHole O.readout i)
  have hK : IsCompact K := (modelHole_compact _ i).of_isClosed_subset
    isClosed_frontier (modelHole_compact _ i).isClosed.frontier_subset
  let inc : designCarrier O.readout → Handle := Subtype.val
  have hi : K ⊆ range inc := fun x hx => ⟨⟨x,M.hole_frontier_carrier i hx⟩,rfl⟩
  have hS := IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hK hi
  rw [← M.gap_frontier]
  exact (hS.image continuous_quot_mk).image M.g.continuous

end Poincare4D.R10F.R43
