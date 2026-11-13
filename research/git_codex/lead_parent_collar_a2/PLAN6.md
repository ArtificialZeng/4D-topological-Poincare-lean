# Continuation 5: readout route check

The requested single map has codomain Complex x Complex, hence its phase is real-valued. The left law modulo integers on the existing closed core gives r(t)=t+z(t), z(t) integer, while periodicity gives r(0)=r(1). If the same R is continuous on every phase-window image and the core trace is continuous, r is continuous. Then r(t)-t is a continuous integer-valued function. It is constant, contradicting r(1)-r(0)=1. An IVT proof uses the value z(0)-1/2 between its endpoint values z(0) and z(0)-1.

First state the exact modulo readout law and window-image continuity in PCA2ReadoutDef, without postulating a producer. Prove that the law implies fundamental injectivity. Then check the obstruction in Lean against the actual pieceMap trace, in a new module. This checks an apparent inconsistency of the requested intermediate construction; it is not a counterexample to ParentCollarR2 or pcollA2TargetR2.

At the periodic seam the exact numbers are t=0 and t=1, both at depth 0, normal coordinate 0. The block values coincide. Any real local lifts centered at 0 and 1 differ by 1 on their common core image. Exact agreement of these local real lifts is impossible; agreement modulo integers is correct. A normalized lift instead has a cut and fails continuity in a window crossing it.

A corrected readout would take values in ((AddCircle 1) x Real) x Complex, or use an indexed family of real lifts with integer transition functions. This does not itself solve the still-open inverse overlap/ordering problem. Frozen ParentCollarR2 and all accepted definitions remain unchanged. Only new modules are built, after successful probes; audit and handoff record whether the obstruction is certified.
