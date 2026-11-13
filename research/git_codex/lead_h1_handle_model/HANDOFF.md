# LEAD-CX-H1-HANDLE-MODEL handoff

Claude leads. Original `poincare_4d_topological` INCOMPLETE.

## R2.1 HA1 complete

Exact theorem `Poincare4D.H1.Handle.handleNeatModelTargetR21_holds` is in `source/HMNeatR21.lean`. It proves the frozen `handleNeatModelTargetR21 U` with closedness and a global NeatFrontier, including W, bottom, and top regularity. Official receipt `build/HMNeatR21-001.json` has exit 0.

The global witness is `patchedDefining_neat M`. The explicit cutoff sum is `HM.patchedDefining M`. Its superlevel equation is `HM.patchedDefining_tail_eq`. The construction uses the R2.1 inverse fields and the independently proved reviewer slope signs. Strict transition zeros have a positive radial derivative, while endpoint cutoff values retain the old or new derivative. Smooth end-curve lifts establish the actual bottom and top regularity fields.

## Final audit passed

`build/HMAudit-003.json` has exit 0. Exact frozen R2.1 HA1, its expanded statement, the global NeatFrontier witness, the conditional R2 bridge, and accepted HA2a all pass the type checks. The audit checks 203 owned constants and an explicit 36,847-constant closure. Only propext, Classical.choice, Quot.sound occur. Unknown constants throw.

New official exit histories

- HMNeatR21Local 1, 0
- HMNeatR21Ends 1, 1, 0
- HMNeatR21Patch 1, 1, 0
- HMNeatR21Set 1, 1, 0
- HMNeatR21Blend 1, 0
- HMNeatR21Global 1, 0
- HMNeatR21Transition 1, 0
- HMNeatR21Witness 0
- HMNeatR21 0
- HMNeatR2Bridge 0
- HMAudit rerun 0

## Remaining R2 input

Unconditional R2 HA1 remains open at construction of `R2ModelInverseProvider U` from the R2 chart assumptions. The required inverse is smooth on each `chart '' modelOpen` and satisfies `inv (chart w)=w` throughout modelRegion. The conditional theorem `handleNeatModelTarget_of_model_inverses` compiles in `HMNeatR2Bridge` with exit 0. This run supplies the full R2.1 theorem and the conditional R2 bridge.

## Preserved evidence

Accepted HA2a remains `HM.modelRetractTarget_holds`. HMSlope and its three historical failed receipts are preserved unchanged, with no further build. All passing source and object hashes match their latest official receipts. REPORT.md explains the proof and build histories. VERIFICATION.json gives machine-readable status, receipt indices, and hashes.

All writes remained within the assigned scope. No Git state mutation, install, environment or toolchain change, sub-agent, network, or frozen-input edit occurred. No question or approval is pending. Further route decisions remain with Claude.
