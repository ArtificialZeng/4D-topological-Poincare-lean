import I3VAttack
import I3VRestrict
import I3VDegenerateCut
import I3VSplitTail
import I3VDetector
import I3VRefuteCaseB
import I3VRefute
import I3VBoundaryCutR2
import I3VReductionR2
import I3VHalfSubtractTail
import I3VHalfSubtractSide
import I3VHalfSubtractRebase
import I3VTwoMoveAttachHelper
import I3VTwoMoveAttachSlide
import I3VTwoMoveAttachPi1
import I3VTwoMoveAttachRebase
import I3VHalfPatchLeaf
import I3VHalfUpdateReduce

/-! Audit of all I3V modules (Session 1 + Continuation 2): import all together and print axioms. -/

#print axioms Poincare4D.H1.Handle.I3V.boundaryCut_complexity_pos
#print axioms Poincare4D.H1.Handle.I3V.settled_iff_zero_linked_state
#print axioms Poincare4D.H1.Handle.I3V.linked_update_at_one_iff
#print axioms Poincare4D.H1.Handle.I3V.linked_state_restrict
#print axioms Poincare4D.H1.Handle.I3V.interior_degenerate_carrier_empty
#print axioms Poincare4D.H1.Handle.I3V.degenerate_carrier_boundaryCut
#print axioms Poincare4D.H1.Handle.I3V.split_caseB_two_contours
#print axioms Poincare4D.H1.Handle.I3V.linked_half_cut_update_conflicts_with_split_tail_obstruction
#print axioms Poincare4D.H1.Handle.I3V.BoundaryCutR2.carrier_ne_degenerate
#print axioms Poincare4D.H1.Handle.I3V.BoundaryCutR2.no_contour_inside
#print axioms Poincare4D.H1.Handle.I3V.actual_initial_singleton_supplies_cutR2
#print axioms Poincare4D.H1.Handle.I3V.linked_half_updateR2_yields_state
#print axioms Poincare4D.H1.Handle.I3V.terminalRouting_of_linked_half_cut_updateR2
#print axioms Poincare4D.H1.Handle.I3V.i3GeometryW_of_linked_half_cut_updateR2
#print axioms Poincare4D.H1.Handle.I3V.half_subtract_tail_pi1_iso
#print axioms Poincare4D.H1.Handle.I3V.half_subtract_side_pi1_surj
#print axioms Poincare4D.H1.Handle.I3V.half_subtract_pull_presentation
#print axioms Poincare4D.H1.Handle.I3V.arc_union_path_lifts
#print axioms Poincare4D.H1.Handle.I3V.two_move_attach_pi1_surj
#print axioms Poincare4D.H1.Handle.I3V.two_move_attach_side_joined
#print axioms Poincare4D.H1.Handle.I3V.two_move_attach_push_presentation
#print axioms Poincare4D.H1.Handle.I3V.half_attach_mode_has_arc
#print axioms Poincare4D.H1.Handle.I3V.linkedHalfCutUpdateLeafR2_of_halfPatchCircleLeaf
#print axioms Poincare4D.H1.Handle.I3V.i3GeometryW_of_halfPatchCircleLeaf
