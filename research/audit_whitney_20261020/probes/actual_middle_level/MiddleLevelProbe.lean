import ActualOrderedSlabAttachments
import AllStrataCriticalComplement
import Lean
set_option pp.universes true
set_option pp.fullNames true

#check @Poincare4D.ActualProductConsumer.exists_actual_W_package
#check @Poincare4D.CappedBoundary.cappedChartedSpace
#check @Poincare4D.CappedBoundary.isManifold_capped
#check @Poincare4D.CappedBoundary.boundary_eq_ends
#check @Poincare4D.CappedBoundary.four_dimensional_model_finrank
#check @Poincare4D.NativeRegularSlabProduct.native_slab_product_of_complete_family
#check @Poincare4D.OrderedInteriorSlabs.exists_actual_joint_handles_and_ordered_slab_attachments
#check @Poincare4D.ProperJointHandles.exists_joint_family
#check @Poincare4D.AllStrataCommonCut.oldMaps_separated
#check @Poincare4D.AllStrataCommonCut.CutFamily.regular_off_cells

open Lean Elab Command in
run_cmd do
  let ns : Array Name := #[`Poincare4D.ActualProductConsumer.exists_actual_W_package,`Poincare4D.CappedBoundary.cappedChartedSpace,`Poincare4D.CappedBoundary.isManifold_capped,`Poincare4D.CappedBoundary.boundary_eq_ends,`Poincare4D.CappedBoundary.four_dimensional_model_finrank,`Poincare4D.NativeRegularSlabProduct.native_slab_product_of_complete_family,`Poincare4D.OrderedInteriorSlabs.exists_actual_joint_handles_and_ordered_slab_attachments,`Poincare4D.ProperJointHandles.exists_joint_family,`Poincare4D.AllStrataCommonCut.oldMaps_separated,`Poincare4D.AllStrataCommonCut.CutFamily.regular_off_cells]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for n in ns do
    let axs ← collectAxioms n
    unless axs.all allowed.contains do throwError "Unexpected axioms {n}: {axs}"
    liftIO <| IO.println s!"AXIOMS\t{n}\t{axs}"
