# DS064 — original three-stratum critical-value isolation

This is a new proof task, not a review and not the existing interior-only enumeration. Import `AllStrataCriticalValueContract` and use namespace `Poincare4D.HCAllStrataCriticalValueContract` exactly. Definitions in that module are typed specifications; no proofs of the two checkpoints are supplied here.

1. Prove `ExactMembershipCheckpoint F` for the literal original `ProperJointHandles.JointFamily U g f₀ f₁ u v N`. Expand the union of the three finite image sets and retain actual point witnesses.
2. Without waiting for review, prove `CommonBandCheckpoint F`. The six input regularities concern only the original endpoint levels u/v. Derive c∈Ioo u v, use the finite union of **all three** critical-value sets to select a common positive radius with its entire closed band inside Ioo u v and containing no other value. Derive the three pointwise equal-value consequences from checkpoint 1. Multiple points and multiple strata sharing the same c must remain allowed.

Suggested APIs: `Set.Finite.mem_toFinset`, `Finset.mem_union`, `Set.Finite.image`; finite-set discreteness or a finite positive minimum; the old `OrderedCriticalValues.lean` in proper_joint_handles/resume-012 is a reference for interior-only membership. Reuse its reasoning without claiming that its interior-only set already covers bottom/top.

Actual consumer: choose common isolated three-stratum value bands for the next end-critical crossing on the same `CappedCylinder U`, then compose all strata with the existing interior critical-value recursion. Codex owns the actual half-handle/full-face quotient and whole-upper geometric comparison. DS064 must not alter those files or construct unrelated model manifolds.

Producer sources are read-only; output new `AllStrataCriticalValues.lean` in DS064 own scope, with terminal theorems `exact_membership_checkpoint` and `common_band_checkpoint`. Reuse the recorded compiler environment plus own objects. Actual official 4.35 compilation and terminal axiom checks, followed by proof commit and handoff; no routine independent review wait between the two checkpoints. No public push.
