# Bounded source review: original negative-port zero-time collision

Reviewed Claude proof04813b84e / handoff7c0b733c6, `TerminalZeroTime.lean`,
frozen target3ed454508, source-bound author receiptTerminalZeroTime001.
This review did not recompile unchanged author code or claim whole-chain independent certification.

PASS_WITH_SCOPE: for ANY supplied original negative-sign terminal port, the two
literal circle parameters1/8 and1/4 are distinct in UnitAddCircle and have the same
original Stage projection. The hypotheses are explicit: original T,N,v,k, sign k=true,
and the full pointwise literal circle marking. The proof does not assume the collision.

- projection_val rewrites SAME Stage zero ray to SAME block time-one retraction.
- coreCircle_eq_original and coreProjection_first_half identify the original local arc.
- exact longitudinal arithmetic puts both local parameters in the negative middle phase.
- shear_zero_middle plus polar_equal_retraction_zero gives the identical local value.
- actual local/block/Stage maps preserve equality; AddCircle interval uniqueness proves distinctness.
- no old success premise, changed ray/circle, or statement about smooth Poincare appears.

Thus a universal claim that this PARTICULAR collapse gives embedded original circles at
time zero is unsupported and fails in the negative-port case. The positive-time annuli
1ea969c9a do not contain zero and remain valid. This is not a counterexample to Freedman's
4D topological Poincare theorem, nor does it itself show the whole original route fails.
The result stated here is conditional on an actual negative port, exactly as the Lean target;
we do not add a new global existence theorem for level trees in this review.

For Freedman p389, the finite intermediate boundary levels can be chosen at strictly
positive times. Root now supplies an actual open positive collar, and Claude is producing
literal open terminal boundary tubes, to obtain the topological ambient neighbourhoods
of those positive annuli. This alone does not justify the subsequent replacement by annuli
inside the reembedded cobordisms C_j, smooth general position, prescribed framing,
algebraic/geometric duals or Casson moves. Those remain real obligations.

No original source or frozen target was changed. No acceptance of a full zero-end annulus.
