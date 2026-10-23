import AdjunctionRelativeAssembly

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualTwoBlockRelativeCollapse
open Set Topology Function ContinuousMap unitInterval
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Homotopy
open ActualReembeddingContract ActualBlockPortRelativeCollapse CoreFramedTubeBridge

/-- The previously constructed original port motion packaged as an SDR. -/
theorem exists_original_parent_port_retract (n : ℕ) (sign : Fin n → Bool) (k : Fin n) :
    Nonempty (StrongDeformationRetract (portSpine sign k)) := by
  obtain ⟨_D,_htube,_hdist,_hK,H,h0,_hcore,_hray,hfixed,hfinish,_hformula,_hwhole⟩ :=
    actualBlockPortRelativeCollapseTarget_holds n sign k
  let r : C(Block sign,portSpine sign k) :=
    ⟨fun x => ⟨H (1,x),hfinish x⟩,
      (H.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  exact ⟨{
    retraction := r
    homotopy := {
      toHomotopy := {
        toContinuousMap := H
        map_zero_left := h0
        map_one_left := fun _ => rfl }
      prop' := hfixed } }⟩

#print axioms exists_original_parent_port_retract
end Poincare4D.ActualTwoBlockRelativeCollapse
