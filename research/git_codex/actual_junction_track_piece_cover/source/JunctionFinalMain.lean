import JunctionTrackAssembly
import JunctionLocalInvProof
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualJunctionTrackPieceCover

/-- Full original junction-neighborhood finite compact smooth plane-image cover.
The sole original-local inverse input is discharged by its actual producer.
The original source, original track and frozen target are unchanged. -/
theorem junctionTrackPieceCoverTarget_holds : junctionTrackPieceCoverTarget :=
  junctionTrackPieceCover_of_localInverse
    ActualJunctionLocalInverse.junctionLocalInverseTarget_holds

/-- The original frozen raw consumer, applied to the actual full producer. -/
theorem junctionTrackPieceCover_exact : junctionTrackPieceCoverTarget :=
  junctionTrackPieceCoverExactRaw junctionTrackPieceCoverTarget_holds

end Poincare4D.ActualJunctionTrackPieceCover
#print axioms Poincare4D.ActualJunctionTrackPieceCover.junctionTrackPieceCoverTarget_holds
#print axioms Poincare4D.ActualJunctionTrackPieceCover.junctionTrackPieceCover_exact
