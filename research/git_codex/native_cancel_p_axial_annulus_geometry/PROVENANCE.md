# Proof provenance and boundary

Reference: `stable435/differential-geometry/DifferentialGeometry/Topology/Morse/Cancellation/Flow/CancelFlow.lean:1367–1420,1989–2023`. The small normalized-defect geometry, beta-one comparison, strict cone comparison and inner-sphere dot estimate follow that reference mathematics, specialized to the actual original capped W and canonical C/K.

Reused without modification or recompilation: the literal Fin5 L2 `CancelModel` definitions and beta lemmas; actual canonical buffer/cone and full K.hcone; actual `PChartFlowRates.actualPVelocity`; `CancelHdB.pChartZ_orth`; DS189 `NativeQPositiveCoefficientTargets.theta_mul_morseNorm_sq_le`; actual middle-cutoff nonnegativity. The theta estimate is honestly strengthened to theta*N < mprime/3 on N>=rhoA>rp using the existing DS189 square estimate and the actual mprime=3/rp+3/rq+1. Nonzero velocity is never substituted for a positive component.

The final target does not need Good. Its last component is universal in rhoS and its already-supplied cutoff control, so it can consume the SAME rhoS from `PInnerAngularExit.nativePInnerAngularExitWithControlsTarget_holds` (root commit a54676b4f50d1255cc281004fd92d9858511e48d). It does not reselect that witness or assert its cutoff from an arbitrary radius. The actual annulus has N>=rhoA>0; no origin is erased from a larger asserted domain.

Only this new scope is written. No Git/state/UI/extra model or old-bank rebuild. All actual failed compiler attempts and complete source snapshots are retained. This is author proof/kernel evidence; independent semantic and human reviews remain NOT_REVIEWED.

Not asserted: p-axial-annulus finite exit, whole p-ball escape, whole-strip escape, 0/1 cancellation, DET, product, Poincare or Freedman.
