import SBA5R4LiteralOutside
noncomputable section
set_option autoImplicit false
open Set Metric
namespace Poincare4D.SBA5.R4
open ParentCollarLead SmoothStageLead
variable {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {N : ℕ}

theorem parent_raw_outside_base_lt (P : ParentCollarR2 sign k N) (τ : ℝ)
    (o : FiniteKinkPorts.Outside n)
    (ho : FiniteKinkPlumbing.outsideInclusion sign o ∈ (rawParentChart P τ).source) :
    ‖(o.1 : ℂ)‖ < FiniteKinkPorts.outerRadius n := by
  have hle : ‖(o.1 : ℂ)‖ ≤ FiniteKinkPorts.outerRadius n := mem_closedBall_zero_iff.mp o.1.property.1
  by_contra hnot
  have heq : ‖(o.1 : ℂ)‖ = FiniteKinkPorts.outerRadius n := le_antisymm hle (le_of_not_gt hnot)
  let a : FiniteKinkPorts.OuterTorus n := (⟨o.1,mem_sphere_zero_iff_norm.mpr heq⟩,o.2)
  have hm : FiniteKinkPlumbing.outerMark sign a = FiniteKinkPlumbing.outsideInclusion sign o := rfl
  have hr : FiniteKinkPlumbing.outsideInclusion sign o ∈ Set.range (FiniteCorrectedOuterMark.correctedMark sign) := by
    rw [FiniteCorrectedOuterMark.range_correctedMark]
    exact ⟨a,hm⟩
  obtain ⟨a',ha'⟩ := hr
  rw [rawParentChart_source] at ho
  obtain ⟨q,hq,hg⟩ := ho
  exact P.off_outer q ⟨hq.1.1,RevPC.parentPiece_im hq.1⟩ a' (hg.trans ha'.symm)
end Poincare4D.SBA5.R4
