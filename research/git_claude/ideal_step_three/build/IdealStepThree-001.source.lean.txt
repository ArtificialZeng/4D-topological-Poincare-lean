import IdealStepThreeReduce
import IdealHoleE
import IdealHoleC
import IdealHoleM

/-!
# Step 3 of §8 for a path design (leaf H9): every hole image has a star-like chart in the Step 2 quotient

`idealStepThree_holds : idealStepThreeTarget`, by the officially compiled reduction
`idealStepThree_reduce : idealHoleETarget → idealHoleCTarget → idealHoleMTarget → idealStepThreeTarget` applied to

* `idealHoleE_holds` ((E′), the lead's module `IdealHoleE` of this scope),
* `idealHoleC_holds` ((C′), worker scope `codex-2/research/git_codex/lead_ideal_hole_c`, accepted by `AcceptIdealHoleC`),
* `idealHoleM_holds` ((M), worker scope `codex-3/research/git_codex/lead_ideal_hole_m`, accepted by
  `lead_accept/AcceptIdealHoleM`).

This is the hypothesis `hstar` of the conditional `idealAssembly_holds`. Not claimed: Theorem 8.1 on the standard
handle, the comparison with the actual Casson design, the β side, standardness, DET, Poincaré.
-/

namespace Poincare4D.IdealDesign

/-- **Step 3 for a path design.** -/
theorem idealStepThree_holds : idealStepThreeTarget :=
  idealStepThree_reduce idealHoleE_holds idealHoleC_holds idealHoleM_holds

end Poincare4D.IdealDesign
