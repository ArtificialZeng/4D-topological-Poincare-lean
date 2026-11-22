import B7BExactGraftBoundary
import Nov18SmoothStageClosed
import SBA5R4Assembly

/-!
# VAA Unconditional Graft Emptiness

Upgrades `Row4Design.not_nonempty_graft_of_root_seam` (which required a supplied `SeamCollar`)
to unconditional emptiness of `Row4Design.Graft G P J` for EVERY `Q : LevelTree`, `m : ℕ`,
`G : GeometricTower Q (m + 1)`, `P`, and `J`, using the proved Nov 18 `StageBase` and `SeamCollar`
existence theorem (`SBA5.R4.stageBase_of_A2certified_and_parentR4`).

Consequences: frozen `Row4Design.graftPi1Target` and `Row4Design.addendumSevenTarget` hold
unconditionally VACUOUSLY.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

namespace Poincare4D.VAA

open FiniteBranchingPlumbingTower (LevelTree PortIndex Vertex rootVertex)
open PlacementContractR3 (GeometricTower)
open SmoothStageLead (StageBase SeamIndex SeamCollar)
open Row4Design

/-- Every `(m+2)`-stage geometric tower has a depth-zero seam index. -/
private def rootSeamIndex {Q : LevelTree} {m : ℕ} (G : GeometricTower Q (m + 1)) :
    SeamIndex Q (m + 1) :=
  let a : PortIndex Q 0 := ⟨rootVertex Q, ⟨0, G.nonterminal 0 (rootVertex Q)⟩⟩
  ⟨0, Nat.zero_lt_succ m, (Q.children 0).symm a⟩

/-- `Row4Design.Graft G P J` is unconditionally empty for every geometric tower `G`. -/
theorem graft_isEmpty {Q : LevelTree} {m : ℕ} (G : GeometricTower Q (m + 1))
    (P : ∀ a : PortIndex Q 0, SubTower G a) (J : ∀ a : PortIndex Q 0, Reembedding (P a).tower m) :
    IsEmpty (Graft G P J) := by
  constructor
  intro W
  obtain ⟨B, hC⟩ := SBA5.R4.stageBase_of_A2certified_and_parentR4
    ParentCollarLead.pcollA2CertifiedTargetR2_holds_nov18
    SBA5.R4.parentCompatibilityTargetR4_holds Q (m + 1)
  let s := rootSeamIndex G
  obtain ⟨C⟩ := hC s
  exact not_nonempty_graft_of_root_seam P J C rfl ⟨W⟩

/-- Frozen B7c (`Row4Design.graftPi1Target`) is VACUOUSLY TRUE. -/
theorem graftPi1Target_vacuous : Row4Design.graftPi1Target :=
  fun _ G _ P J _ _ W _ => ((graft_isEmpty G P J).false W).elim

/-- Frozen B10' (`Row4Design.addendumSevenTarget`) is VACUOUSLY TRUE. -/
theorem addendumSevenTarget_vacuous : Row4Design.addendumSevenTarget :=
  fun _ G _ P J _ _ _ W _ => ((graft_isEmpty G P J).false W).elim

end Poincare4D.VAA
