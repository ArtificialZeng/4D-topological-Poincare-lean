import BlockSignedSwapDerivativeCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualBlockPositivePhysicalChanges
open Set Function
open scoped ContDiff
open ThreeStageSmoothAtlas ActualLocalFamilyNativeOrientation
open GlobalSelfPlumbing (Ambient)

/-- Positive physical changes for the SAME CP3 `Option Label` family.
The point equalities are the original blockFamily transition arguments; the
additional real determinant laws come from the actual affine plumbing swaps. -/
theorem actualBlockPositivePhysicalChangesTarget_holds : positiveBlockFamilyTarget := by
  intro n sign i j
  cases i with
  | none =>
    cases j with
    | none =>
      refine ⟨id,contDiff_id.contDiffOn,?_,fun z _ => by simp⟩
      intro p q hpq
      exact congrArg Subtype.val ((FiniteNormalGerms.isOpenEmbedding_outsideChart sign).injective
        (congrArg Subtype.val hpq)).symm
    | some b =>
      refine ⟨id,contDiff_id.contDiffOn,?_,fun z _ => by simp⟩
      intro p q hpq
      exact diskChart_eq_outsideChart sign b q p (congrArg Subtype.val hpq).symm
  | some a =>
    cases j with
    | none =>
      refine ⟨id,contDiff_id.contDiffOn,?_,fun z _ => by simp⟩
      intro p q hpq
      exact (diskChart_eq_outsideChart sign a p q (congrArg Subtype.val hpq)).symm
    | some b =>
      obtain ⟨k,s⟩ := a
      obtain ⟨k',s'⟩ := b
      by_cases hk : k = k'
      · subst hk
        cases s <;> cases s'
        · refine ⟨id,contDiff_id.contDiffOn,?_,fun z _ => by simp⟩
          intro p q hpq
          exact congrArg Subtype.val ((diskChart_injective sign _) (congrArg Subtype.val hpq)).symm
        · refine ⟨plumbSwap sign k,(contDiff_plumbSwap sign k).contDiffOn,?_,?_⟩
          · intro p q hpq
            exact ((plumbing_overlap sign k p q).mp (congrArg Subtype.val hpq)).2
          · intro z _
            rw [det_fderiv_plumbSwap]
            norm_num
        · refine ⟨plumbSwapInv sign k,(contDiff_plumbSwapInv sign k).contDiffOn,?_,?_⟩
          · intro p q hpq
            have h := ((plumbing_overlap sign k q p).mp (congrArg Subtype.val hpq).symm).2
            rw [h,plumbSwap_leftInverse]
          · intro z _
            rw [det_fderiv_plumbSwapInv]
            norm_num
        · refine ⟨id,contDiff_id.contDiffOn,?_,fun z _ => by simp⟩
          intro p q hpq
          exact congrArg Subtype.val ((diskChart_injective sign _) (congrArg Subtype.val hpq)).symm
      · refine ⟨id,contDiff_id.contDiffOn,?_,fun z _ => by simp⟩
        intro p q hpq
        exact (disjoint_left.mp (diskChart_disjoint sign (k,s) (k',s') hk) (mem_range_self p)
          ⟨q,(congrArg Subtype.val hpq).symm⟩).elim

end Poincare4D.ActualBlockPositivePhysicalChanges
#print axioms Poincare4D.ActualBlockPositivePhysicalChanges.actualBlockPositivePhysicalChangesTarget_holds
