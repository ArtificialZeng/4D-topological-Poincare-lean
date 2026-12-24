import Submission.P4D.Port436
import Submission.P4D.WholeOldPunctureRegularGlobalization
import Submission.P4D.ParameterBaseChange

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Genuine fixed-parameter local homeomorphisms of total regular families.
The existing continuous base-change theorem is used, not slice regularity as
an extra hypothesis. -/
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContinuousMap Simplicial
open LashofHandleContract
open LashofRegularGermSSet (Parameter)
namespace LashofRegularFamilyOpenImmersionEndgame

/-- Restrict the parameter to a point using actual base change, then cancel
both genuine PUnit.{1} product homeomorphisms. -/
theorem isLocalHomeomorph_eval_slice
    {A M Q : Type*} [TopologicalSpace A] [TopologicalSpace M] [TopologicalSpace Q]
    (F : RegularFamily A M Q) (a : A) :
    IsLocalHomeomorph (fun x => F.eval (a,x)) := by
  let G : RegularFamily PUnit.{1} M Q := F.reparam (ContinuousMap.const PUnit.{1} a)
  exact (Homeomorph.uniqueProd PUnit.{1} Q).isLocalHomeomorph.comp
    (G.regular.comp (Homeomorph.uniqueProd PUnit.{1} M).symm.isLocalHomeomorph)


#print axioms isLocalHomeomorph_eval_slice
end LashofRegularFamilyOpenImmersionEndgame
