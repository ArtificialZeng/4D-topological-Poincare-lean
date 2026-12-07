import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS2P2_05_Step1Remaining4D
import Poincare4DModern.Core.OAI_SwarmP1BDirect_Step3_CdxS1_05_AuditFrozenFactory4D

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

/-- Literal P2_v2 follows because the frozen P1_v2 input forces the
outer index type to be empty. This is a vacuity result, not a geometric
height-four construction on nonempty inputs. -/
theorem cdxS2P2_step1_P2_v2_vacuous_uncond :
    P1BStep3Step1Piece2V2_PlusCapsToHeight4AvoidSclean := by
  intro ε M _ _ _ _ r δ_geom K ι P OG D H5 C1 _hCol S0 P0 P1 S_clean _hSfor _hScap _hSA1 _hSmix
  have hκ : IsEmpty OG.κ := cdxS1_piece1V2_index_isEmpty P1
  refine ⟨{
    b_pos := fun k _ => (hκ.false k).elim
    G4_pos := fun k _ => (hκ.false k).elim
    hCol := fun k _ => (hκ.false k).elim
    hBody_pw := fun a _ _ => (hκ.false a.1).elim
    hOpenCaps_disj_body := fun a _ => (hκ.false a.1).elim
    hBody_open_own := fun k _ => (hκ.false k).elim
    hBody_foreign_base := fun k _ _ _ => (hκ.false k).elim
    hBody_disj_Sclean := fun k _ _ _ => (hκ.false k).elim
    hBody_mixed := fun k _ _ _ => (hκ.false k).elim
    RoomIdx := Empty
    R_room := Empty.elim
    hR_open := fun ρ => ρ.elim
    hR_obs := fun ρ => ρ.elim
    hR_pw := fun ρ => ρ.elim
    hR_disj_base := fun ρ => ρ.elim
    hR_disj_Sclean := fun ρ => ρ.elim
    hR_disj_stage12 := fun ρ => ρ.elim
    roomOf := fun a _ => (hκ.false a.1).elim
    hSub2_in_room := fun a _ => (hκ.false a.1).elim
    hRoom_fin := fun ρ => ρ.elim
    hRoom_mixed := fun a _ _ _ => (hκ.false a.1).elim }⟩

/-- Formal implication with only P1_v2 left; the input has a certified
nonempty-instance obstruction, so this is NOT unconditional Pillar B. -/
theorem cdxS2P2_prop181_step1_of_P1_v2_only
    (hP1 : P1BStep3Step1Piece1V2_MinusR6AndDuals) :
    P1BStep3Prop181_Step1_Half1Height2AndR6Minus :=
  step3_prop181_step1_of_two_pieces hP1 cdxS2P2_step1_P2_v2_vacuous_uncond

theorem cdxS2P2_hP1B_v3_of_step1_P1_v2_only
    (hP1 : P1BStep3Step1Piece1V2_MinusR6AndDuals) :
    hP1B_v3 :=
  cdxS2P2_hP1B_v3_of_step1_two_pieces hP1 cdxS2P2_step1_P2_v2_vacuous_uncond

end Poincare4DModern.Core
#print axioms Poincare4DModern.Core.cdxS2P2_step1_P2_v2_vacuous_uncond
#print axioms Poincare4DModern.Core.cdxS2P2_prop181_step1_of_P1_v2_only
#print axioms Poincare4DModern.Core.cdxS2P2_hP1B_v3_of_step1_P1_v2_only

#print axioms Poincare4DModern.Core.cdxS1_piece1V2_index_isEmpty
#print axioms Poincare4DModern.Core.cdxS1_piece1V2_refuted_on_nonempty_instance
