import OriginalParentPortRetract
import BlockNegativeCollapseMain
import OriginalParentCoreAttachment

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualTwoBlockRelativeCollapse
open Set Topology Function ContinuousMap unitInterval
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Homotopy
open ActualReembeddingContract ActualBlockPortRelativeCollapse CoreFramedTubeBridge
open ActualBlockNegativeFaceCollapse

/-- Relative collapse on the original two blocks with the original WHOLE
solid-torus attachment. No NDR, child collapse, or compatibility input remains. -/
theorem actualTwoBlockRelativeCollapseTarget_holds :
    actualTwoBlockRelativeCollapseTarget := by
  intro n m sign childSign k
  let i : C(FiniteKinkPorts.OuterTorus m,Block childSign) :=
    ⟨FiniteCorrectedOuterMark.correctedMark childSign,
      (FiniteCorrectedOuterMark.isClosedEmbedding_correctedMark childSign).continuous⟩
  let f := explicitAttachMap sign (fun _ => m) k
  let K : Set (Block childSign) := range (FiniteKinkCore.coreDisk childSign)
  obtain ⟨_D,_H,Rchild,_h0,_hfix,_hend,_hmark,_hray,_hH,_hR⟩ :=
    actualBlockNegativeFaceCollapseTarget_holds m childSign
  obtain ⟨Rparent⟩ := exists_original_parent_port_retract n sign k
  have hK : IsClosed K := (isCompact_range (FiniteKinkCore.coreDisk childSign).continuous).isClosed
  have hi : Injective i :=
    (FiniteCorrectedOuterMark.isClosedEmbedding_correctedMark childSign).injective
  have hf : Injective f := (isClosedEmbedding_explicitAttachMap sign (fun _ => m) k).injective
  have hattach : ∀ a, i a ∈ K → f a ∈ portSpine sign k :=
    original_child_core_attaches_in_port_spine n m sign childSign k
  obtain ⟨R⟩ := Generic.exists_adjunction_relative_retract i f hi hf K hK
    (portSpine sign k) Rchild Rparent hattach
  have heq : Generic.finalCore i f K (portSpine sign k) = pairSpine sign childSign k := by
    exact union_comm _ _
  exact ⟨StrongDeformationRetract.congr heq R⟩

#print axioms actualTwoBlockRelativeCollapseTarget_holds
end Poincare4D.ActualTwoBlockRelativeCollapse
