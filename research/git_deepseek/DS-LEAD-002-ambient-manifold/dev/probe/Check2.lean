import IdealHandleTargets

set_option autoImplicit false

open Set
open Poincare4D.BingShrinking.Whitehead (Ambient)

namespace Poincare4D.IdealHandleModel

#check QuotientAddGroup.instSecondCountableTopology
#check @QuotientAddGroup.instSecondCountableTopology
#check QuotientAddGroup.isOpenQuotientMap_mk
#check Topology.IsOpenQuotientMap.secondCountableTopology
#check Topology.IsOpenQuotientMap

#synth SecondCountableTopology ℝ
#synth SeparatelyContinuousAdd ℝ
#synth SecondCountableTopology (ℝ ⧸ AddSubgroup.zmultiples (2 * Real.pi))

example : SecondCountableTopology Real.Angle := by
  unfold Real.Angle
  exact QuotientAddGroup.instSecondCountableTopology

example : SecondCountableTopology Real.Angle := by
  have hq : Topology.IsOpenQuotientMap ((↑) : ℝ → Real.Angle) :=
    QuotientAddGroup.isOpenQuotientMap_mk
  exact hq.secondCountableTopology

example (θ : Real.Angle) : θ ∈ (AddCircle.openPartialHomeomorphCoe (2 * Real.pi)
    (θ.toReal - Real.pi)).symm.source := by
  haveI : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  rw [OpenPartialHomeomorph.symm_source]
  sorry

end Poincare4D.IdealHandleModel
