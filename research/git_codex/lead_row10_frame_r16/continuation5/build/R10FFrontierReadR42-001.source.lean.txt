import R10FClosedDesignR42
import R10FUnarySource

noncomputable section
set_option autoImplicit false
open Set Metric Topology

namespace Poincare4D.R10F.R42

open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 JointAssociationR4
open CorrectedPresentation (finiteModel_not_mem_limit quotient_singleton_off_limit)
open GlobalSelfPlumbing (normalRadius)

/-- The positive trace of a finite stage is exactly its original normal-rim
preimage. This calculation does not turn the common-stage inclusion into an
identity of the two branch frontiers. -/
theorem finite_positive_iff_norm {T : LevelTree} (hT : CoreCassonTarget.NoTerminalVertices T)
    (n : ℕ) (x : Stage T n) :
    finiteInKR4 (ActualStableStage.definingData T hT) n x ∈
      (ActualStableStage.definingData T hT).positiveFrontier ↔ ‖x.val.2.val‖ = normalRadius := by
  let D := ActualStableStage.definingData T hT
  let y : FullHandle T := (D.finiteModel n x).val
  have hyn : y ∉ D.limitSet := finiteModel_not_mem_limit D n x
  change D.q y ∈ D.positiveFrontier ↔ ‖x.val.2.val‖ = normalRadius
  have hy : y = x.val := ActualStableStage.finiteModel_val hT n x
  constructor
  · rintro ⟨z,hz,he⟩
    have hzy := (quotient_singleton_off_limit D rfl hyn z).mp he
    subst z
    rcases hz with hr | hl
    · exact hy ▸ hr
    · exact (hyn hl).elim
  · intro h
    exact ⟨y, Or.inl (hy.symm ▸ h), rfl⟩

end Poincare4D.R10F.R42
