import R10FProperR42

/-! The compact-fiber residue in the ambient compact defining realization. -/
noncomputable section
set_option autoImplicit false
open Set Topology

namespace Poincare4D.R10F.R42

open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 JointAssociation JointAssociationR4 ActualBetaDesignR4

variable {T : LevelTree} {D : SBDefiningData T} {O : OrderedAssociation T}
  {Y : Type} [MetricSpace Y] (M : MeetingR4 O D Y)

def GapAvoidsPositiveLeaf : Prop :=
  ∀ x : M.B.support, Disjoint
    (closure ((Subtype.val : D.Retained → D.K) '' M.B.gapPlus x)) D.positiveFrontier

theorem compactGapPlus_iff_avoids_positive (hD : R10F.DefinesActual D) :
    CompactGapPlusLeaf M.B ↔ GapAvoidsPositiveLeaf M := by
  have hregion : D.region = CorrectedPresentation.definingRegion T := by
    change D = ActualStableStage.definingData T D.infinite at hD
    rw [hD]
    rfl
  letI : T2Space D.K := CorrectedPresentation.definingQuotientT2 D hregion
  letI : T2Space M.B.Space := M.r.isEmbedding.t2Space
  let j : D.Retained → D.K := Subtype.val
  have hj : IsEmbedding j := IsEmbedding.subtypeVal
  constructor
  · intro C x
    change Disjoint (closure (j '' M.B.gapPlus x)) D.positiveFrontier
    rw [((C x).image hj.continuous).isClosed.closure_eq]
    exact disjoint_left.mpr (by rintro _ ⟨z,_,rfl⟩ h; exact z.property h)
  · intro A x
    let K := closure (j '' M.B.gapPlus x)
    have hk : IsCompact K := isClosed_closure.isCompact
    have hKR : K ⊆ range j := by
      intro z hz
      have hp : z ∉ D.positiveFrontier := fun hh => (disjoint_left.mp (A x)) hz hh
      exact ⟨⟨z,hp⟩,rfl⟩
    have he : j ⁻¹' K = M.B.gapPlus x := by
      rw [show K = closure (j '' M.B.gapPlus x) from rfl, ← hj.closure_eq_preimage_closure_image]
      rw [← beta_gapPlus_fiber]
      exact (isClosed_singleton.preimage M.B.q.continuous).closure_eq
    rw [← he]
    exact hj.isInducing.isCompact_preimage' hk hKR

theorem proper_iff_avoids_positive (hD : R10F.DefinesActual D) :
    IsProperMap M.B.q ↔ GapAvoidsPositiveLeaf M := by
  refine ⟨?_, fun h => proper_of_actual_compact_gapPlus M hD
    ((compactGapPlus_iff_avoids_positive M hD).mpr h)⟩
  intro h
  apply (compactGapPlus_iff_avoids_positive M hD).mp
  intro x
  rw [← beta_gapPlus_fiber]
  exact h.isCompact_preimage isCompact_singleton

end Poincare4D.R10F.R42
