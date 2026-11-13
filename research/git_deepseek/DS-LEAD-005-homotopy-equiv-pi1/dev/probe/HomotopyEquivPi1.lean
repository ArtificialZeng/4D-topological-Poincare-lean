import Mathlib.Topology.Homotopy.Equiv
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
# (d1) A homotopy equivalence induces a bijection of fundamental groups at every base point (Mathlib level)

Row 4 design (`claude-q/research/git_claude/lead_row4_design/PROOF_DAG.md` §3, item d1).
-/

set_option autoImplicit false
open scoped ContinuousMap

namespace Poincare4D.HomotopyEquivTools

theorem fundamentalGroup_map_bijective_of_homotopyEquiv {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₕ Y) (x : X) :
    Function.Bijective (FundamentalGroup.map e.toFun x) := by
  have hF : (FundamentalGroupoid.map e.toFun).FullyFaithful :=
    (FundamentalGroupoidFunctor.equivOfHomotopyEquiv e).fullyFaithfulFunctor
  constructor
  · intro a b hab
    apply CategoryTheory.End.ext
    apply hF.map_injective
    exact congrArg CategoryTheory.End.asHom hab
  · intro q
    refine ⟨.of (hF.preimage q.asHom), ?_⟩
    apply CategoryTheory.End.ext
    exact hF.map_preimage q.asHom

#print axioms fundamentalGroup_map_bijective_of_homotopyEquiv

end Poincare4D.HomotopyEquivTools
