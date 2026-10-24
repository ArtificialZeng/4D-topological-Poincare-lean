import JunctionLocalInverseTarget
import JunctionEndpointReadout
import FullLocalArc

/-! # CL-RESUME-JUNCTION-LOCAL-INVERSE: frozen target (imported, not copied)

The target is Codex-2's frozen `Poincare4D.ActualJunctionTrackPieceCover.junctionLocalInverseTarget` (freeze `957e7cdf6`,
receipt `JunctionLocalInverseTarget-001`, source sha256 `a7d3979588ddc8161e27ccbd407e0d4f297a53a2c29785533e22e767ea61bcbc`).
It is IMPORTED from Codex-2's supplier objects, with no copy and no weakening. This module only records the exact type
and a literal raw consumer in my namespace, and checks that the committed suppliers to be used load together: Codex-2's
`endpoint_readout` (`386b301c4`) and my `fullLocalArcTarget_holds` (`9ca5a5378`).

Phase normalisation, checked against the ORIGINAL atlas BEFORE any proof (see `FREEZE.md`): the actual track's junction
polar angles are `(π/2, 0)` on the local half, at both junctions and for both signs. The target's
`(jPolarC (jNeg T w) j q).2 = (π/2 : ℂ)` is therefore CONSISTENT with the original formulas. -/

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualJunctionLocalInverse

/-- The literal raw consumer of the imported frozen target. -/
theorem junctionLocalInverseRaw
    (h : Poincare4D.ActualJunctionTrackPieceCover.junctionLocalInverseTarget) :
    Poincare4D.ActualJunctionTrackPieceCover.junctionLocalInverseTarget := h

end Poincare4D.ActualJunctionLocalInverse
#print Poincare4D.ActualJunctionTrackPieceCover.junctionLocalInverseTarget
#print axioms Poincare4D.ActualJunctionLocalInverse.junctionLocalInverseRaw
#check @Poincare4D.ActualJunctionTrackPieceCover.endpoint_readout
#check @Poincare4D.ActualFullLocalArcFormula.fullLocalArcTarget_holds
