import R10FGapBoundaryR42
import R10FMeetingResiduesR42
import R10FBetaCountableR42

noncomputable section
set_option autoImplicit false
open Set Metric Topology Function
open scoped ContinuousMap

namespace Poincare4D.R10F.R43

open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 JointAssociation JointAssociationR4 ActualBetaDesignR4
open ActualAlphaDesign IdealHandleModel

variable {T : LevelTree} {D : SBDefiningData T} {O : OrderedAssociation T}
  {Y : Type} [MetricSpace Y] (M : MeetingR4 O D Y)

/-- The chosen meeting already gives a proper quotient on the design.
This statement only restricts beta to the design, before handling the holes. -/
theorem design_beta_proper_quotient :
    IsProperMap (M.B.q ∘ M.g) ∧ IsQuotientMap (M.B.q ∘ M.g) := by
  obtain ⟨f,hq,hp,hrep,_⟩ := exists_design_descent M.admissible M.qA M.alpha_exact
  have hfg : M.r ∘ (M.B.q ∘ M.g) = f := by
    funext z
    induction z using Quot.ind with
    | _ a =>
      exact (M.representative _).trans ((M.f_rep a).trans (hrep a).symm)
  have he : M.B.q ∘ M.g = M.r.symm ∘ f := by
    rw [← hfg, ← Function.comp_assoc]
    simp
  rw [he]
  exact ⟨M.r.symm.isProperMap.comp hp, M.r.symm.isQuotientMap.comp hq⟩

def designFiber (y : M.B.Space) : Set D.Retained :=
  {x | x ∈ M.B.openDesign ∧ M.B.q x = y}

theorem designFiber_compact (y : M.B.Space) : IsCompact (designFiber M y) := by
  have he : designFiber M y = M.g '' ((M.B.q ∘ M.g) ⁻¹' {y}) := by
    ext x
    constructor
    · rintro ⟨hx,hq⟩
      obtain ⟨z,rfl⟩ : x ∈ range M.g := M.g_range.symm ▸ hx
      exact ⟨z,hq,rfl⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨M.g_range ▸ mem_range_self z,hz⟩
  rw [he]
  exact ((design_beta_proper_quotient M).1.isCompact_preimage isCompact_singleton).image M.g.continuous

theorem designFiber_nonempty (y : M.B.Space) : (designFiber M y).Nonempty := by
  obtain ⟨z,hz⟩ := (design_beta_proper_quotient M).2.surjective y
  exact ⟨M.g z, M.g_range ▸ mem_range_self z, hz⟩

end Poincare4D.R10F.R43
