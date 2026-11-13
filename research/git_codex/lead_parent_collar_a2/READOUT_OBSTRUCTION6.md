# The single real-phase readout obstruction

The contradiction concerns the simultaneous requirements in continuation 5, not ParentCollarR2 or either A2 target.

ReadoutLaw in source/PCA2ReadoutDef.lean reads the requested statement R(G(q)) congruent to q modulo the integer phase shift literally: its normal coordinate and depth are unchanged, and its real phase is q.1.re plus an integer. WindowReadoutContinuous requires the SAME R to be continuous on G(parentSide intersect phaseWindow tau) for every real tau. No global continuity off those images is assumed.

Take q(t)=((t:Complex),0), depth zero and normal coordinate zero. These points belong to every actual parent domain at their respective phases. The accepted trace identifies G(q(t)) with the attaching core loop. This loop is continuous and has G(q(1))=G(q(0)). Both parameters 0 and 1 give the same core point in the window images centered at 0 and 1. Local real lifts recovering these parameters exactly differ by 1 there; equality modulo integers is the appropriate overlap law.

If a single R satisfied both requirements, r(t)=(R(G(q(t)))).1.re would be continuous: near each t the core loop stays in the image of the window centered at t. Periodicity gives r(1)=r(0). The modulo law gives r(t)=t+z(t), z(t) an integer. Thus g(t)=r(t)-t is continuous and integer-valued, but g(1)=g(0)-1. If g(0)=m, the IVT supplies g(t)=m-1/2 between the endpoint values m and m-1, contradicting integer-valuedness.

The Lean theorem no_single_window_continuous_readout proves this for every accepted PieceParameters C and every count N. no_produced_continuous_readout specializes it to chosenTube(hJ,...). It uses no unproved geometric residual predicate. This obstruction holds for both signs and arbitrarily small eta; scalar bounds cannot remove it.

A coherent intermediate statement would use a circle-valued phase, with codomain ((AddCircle 1) x Real) x Complex, or window-dependent real readouts whose overlap transition functions are integers. Circular encoding in complex coordinates also requires changing the readout law from literal addition of an integer to equality of encoded phases. These corrections preserve the intended A2 target but do not prove the still-open inverse overlap/ordering or image-openness claims.

No collision away from a shared endpoint is claimed. The numbers 0 and 1 above are the mandated periodic identification. OffTubesAnnulusProduced and SmoothNegProduced were not modified or worked on. The requested MainS3 theorem with only SmoothNegProduced is not established on this branch.
