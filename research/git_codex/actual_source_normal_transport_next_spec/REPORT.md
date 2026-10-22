# Frozen source-normal transport specification

The unmodified Target003 is well-typed under official Lean 4.35.0 (exit 0). Its source/object/log/receipt binding has been checked; its sole warning is the unused raw binder `hS`. The target is a proposition, not a proved producer. The two earlier failed attempts remain preserved.

The generic theorem is mathematically faithful: actual K fixes the zero-axis, so its derivative fixes horizontal tangent vectors and induces an invertible normal quotient map. Full rank of F.H∘K and the zero-section identity give the actual quotient frame in the literal complex real basis. Existing native-column smoothness, horizontal derivative and quotient-basis lemmas are sufficient; a new orientation input would be unnecessary.

There is one important reuse detail. The existing `actualFrameFromThickeningTarget_holds` wrapper takes global hd, while this generic target intentionally does not. Its proof and the reusable `nativeColumn_smooth`, `horizontal_derivative`, `quotient_basis_of_actual_jet` leaves work locally on the open Ω and do not need global hd. The new implementation should assemble those leaves, not strengthen the target or introduce a global extension problem.

The boundary germ must use the full compact support projection: V=F.Omega\Prod.fst''Q. Its openness follows from compactness. This establishes both K and K.symm identity for every normal parameter over V, hence actual derivative/frame equality, not merely pointwise zero-axis fixation.

In the selected original consumer, `prescribedFullFreeImmersion` clips Tn.omega to the true native-interior preimage, retaining all of S and the original H, radius and columns. Finite K was constructed to preserve the larger Tn domain, which alone does not establish preservation of this clipped domain. The missing implication is nevertheless derived from the already-proved support: its source projection lies in interior S⊆S⊆F.Omega and its normal bound lies inside Tn.radius=F.rho. The generic compact-support argument then applies to the exact clipped domain. No desired preservation property is added as an input.

The target retains all actual finite normalization parameters and exact SAME-J branch markings. It supplies normal data for the actual H′ rather than falsely retaining the old interior u. Its real consumer is framed finite plumbing/Casson comparison after source normalization, complementing the separate normalized open quotient proof 3cd8e24d37d811f4cc61d48c70b4e405e1a5caea. Neither target alone proves standard signed plumbing, Casson standardness, DET or the original theorem.

Task status: READY specification only; C1 implementation remains to be dispatched by root. TASK.md gives a bounded reading set and three executable checkpoints. The specification writer did not change raw Lean source, recompile dependencies, or start another model.
