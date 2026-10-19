# Original joint patch: moving-band regularity on all actual kernels

Owner Codex proof engineer; exclusive directory
`research/git_codex/actual_joint_patch_regularity/`, branch `agent/codex`.
Proof and verification commit: `3c7f8a526d98bd4e1e67b8c8aa72eabcabd8d57b`.

## Exact result

`Poincare4D.ActualJointPatchRegularity.jointFunction_noncritical_on_allKernels`:

For the ORIGINAL `A : JointRoundings F c eta`, actual `x ∈ allKernels A`,
`s ∈ Icc 0 1`, and

```lean
|jointFunction A (x,s) - c + (A.b/4)*(1-2*s)| ≤ 2*(A.b/200)
```

the original native-Icc manifold differential of
`fun z => jointFunction A (z,s)` is nonzero at x. The individual-kernel theorem
`jointFunction_noncritical_on_kernel` is proved first.

No global regularity, single-critical-point-per-value requirement, family-model
formula, vanished-other-corrections premise or independent support certificate
is assumed. The original finite index is preserved, including multiple points
at one value and empty strata. Only the original project typeclass assumptions
including `T2Space P`, real data A, and the displayed point/parameter/band
conditions appear.

## Actual proof and dependencies

- Root's `ActualJointPatch.jointFunction_mfderiv_on_oldMap` supplies derivative
  locality on the original handle; `kernel_subset_oldMap` supplies the required
  range fact from the actual point. The same proved uniform spatial germ supplies
  pointwise value locality; other corrections are not assumed zero.
- Interior: DS074's actual `correctionBall` yields y with Morse norm ≤R1<R2.
  DS075 `41661dcc` supplies the literal model equality. The actual correction
  identity and p's critical-value equation turn the displayed moving band into
  the genuine model strip. `A.ratiosI p` supplies epsilon=b/4, tau=b/200.
  Codex `4e4ceeff`'s native original-interior terminal proves noncriticality.
- Bottom/top: their actual compact kernel lies in the original open core by
  existing `bottomKernel_subset_core`/`topKernel_subset_core`. Required strict
  radii/time bounds follow from q and `A.boundB`/`A.boundT`, not extra premises.
  Codex `4c5e40b6`'s original native regularity terminals use q's positive delta
  and transition estimate. They do not need the narrow-band inequality.

## Verification and boundaries

Official Lean4.35 actual new source compilation; `JointKernelRegularity-002`
exit0, zero warnings, both terminal queries standard3. `Audit-001` checks both
owned declarations, their transitive axioms, unsafe/partial/implementedBy and
absence of owned axioms. Complete source hashes, receipts and exact type are
retained in this directory. First author build failed on a dependent rewrite of
the critical value and was repaired without changing the statement.

Off-allKernels baseline-critical capture and the GLOBAL moving band are assigned
to DS076/root. They are not assumed or implemented here. No assertion of global
proper product, whole-upper comparison, handle cancellation, DET or Poincare.
No old root/DeepSeek source was modified or duplicated.
