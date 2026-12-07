import Poincare4DModern.Core.OAI_SwarmP1B_RefuteAndNonVac4D

/-! Partial acceptance for the Decision 4 attack.
The conditional obstruction and local enlargement example below are checked
independently. The unconditional old-frontier refutation and the full
two-grope V2 inhabitant are deliberately not asserted. -/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Accept

alias swarm_p1b_old_sep_refuted_of_slabs :=
  Poincare4DModern.Core.swarm_old_sep_refuted_of_slabs

alias swarm_p1b_local_enlargement_nonvacuous :=
  Poincare4DModern.Core.swarm_local_enlargement_nonvacuous

alias swarm_p1b_smooth_local_fixed_slabs_refuted :=
  Poincare4DModern.Core.swarm_smooth_local_fixed_slabs_refuted

alias swarm_p1b_smooth_local_enlargement_nonvacuous :=
  Poincare4DModern.Core.swarm_smooth_local_enlargement_nonvacuous

alias swarm_p1b_v2_of_embedded_caps :=
  Poincare4DModern.Core.swarm_v2_of_embedded_caps

#print axioms swarm_p1b_old_sep_refuted_of_slabs
#print axioms swarm_p1b_local_enlargement_nonvacuous
#print axioms swarm_p1b_smooth_local_fixed_slabs_refuted
#print axioms swarm_p1b_smooth_local_enlargement_nonvacuous
#print axioms swarm_p1b_v2_of_embedded_caps

end Poincare4DModern.Accept
