# LEAD-CX-H1-HANDLE-MODEL final report

Claude leads. The original `poincare_4d_topological` remains INCOMPLETE.

## Exact HA1 on revision 2.1

`Poincare4D.H1.Handle.handleNeatModelTargetR21_holds`, in `source/HMNeatR21.lean`, proves the exact frozen `handleNeatModelTargetR21 U` with its original type parameters and hypotheses. Official command `python3 environment/build.py HMNeatR21` passed on attempt 001, exit 0.

The constructive witness `patchedDefining_neat M` supplies a global `NeatFrontier U M.tail` with defining level zero. It includes the exact superlevel-set equation, smoothness on W, regularity on W, and regularity of the restrictions to the bottom and top. Closedness follows from the previously compiled `HM.model_tail_isClosed M.toHandleModel`.

## Construction and regularity

The old defining function is g=ρ−c. In chart i, write s=‖x‖²+2‖z‖² and choose χ(s)=smoothTransition((1500−s)/500). This cutoff is one for s≤1000 and zero for s≥1500. The correction χ(s)(μ₁−g) is transported by the R2.1 inverse and extended by zero. Its support is contained in the compact chart image of modelRegion∩{s≤1500}, strictly inside modelOpen. Pairwise disjoint chart images allow a finite sum of corrections.

`HM.patchedDefining M` is the resulting globally smooth function. `HM.patchedDefining_tail_eq` proves its superlevel set is exactly M.tail. On the transition region, μ₁=μ₀, so both chart functions have the same superlevel-set sign.

At cutoff zero or one, flatness of smoothTransition identifies the patched derivative with the old or new derivative. At a strict transition zero, both chart functions vanish. The x-radial derivative of μ₁ is positive. The old chart function has nonnegative right derivative there, from its normal-form sign condition. The positive cutoff weight therefore gives a strictly positive derivative of the blend. This proves regularity without a cancellation assumption.

For actual end points, `HM.model_face_of_side` identifies the matching model face. Radial curves preserve that face and therefore stay in the appropriate actual end near the point. The source constructs smooth curve lifts through the bottom and top inclusions, and uses the derivative chain rule to prove both end-restriction regularity fields.

The reviewer slope proof is imported through `RevHHR2Checks`. The failed HMSlope source and its three old failed receipts are preserved, and no additional HMSlope build occurred.

## Official continuation builds

Each command was `python3 environment/build.py <Module>` from this scope.

| Module | Official exits | Latest passing receipt |
|---|---|---|
| HMNeatR21Local | 1, 0 | build/HMNeatR21Local-002.json |
| HMNeatR21Ends | 1, 1, 0 | build/HMNeatR21Ends-003.json |
| HMNeatR21Patch | 1, 1, 0 | build/HMNeatR21Patch-003.json |
| HMNeatR21Set | 1, 1, 0 | build/HMNeatR21Set-003.json |
| HMNeatR21Blend | 1, 0 | build/HMNeatR21Blend-002.json |
| HMNeatR21Global | 1, 0 | build/HMNeatR21Global-002.json |
| HMNeatR21Transition | 1, 0 | build/HMNeatR21Transition-002.json |
| HMNeatR21Witness | 0 | build/HMNeatR21Witness-001.json |
| HMNeatR21 | 0 | build/HMNeatR21-001.json |
| HMNeatR2Bridge | 0 | build/HMNeatR2Bridge-001.json |
| HMAudit rerun | 0 | build/HMAudit-003.json |

All failed attempts in these histories were repaired within the three-attempt module limit. Some passing files have tactic or unused-section-variable linter warnings. The final source and object hashes of every passing module match their latest successful receipts.

## R2 boundary

Unconditional frozen R2 `handleNeatModelTarget` remains open in this run. Its chart fields supply smoothness on modelRegion, injectivity, immersion, and open image. Extending this proof to those models requires constructing smooth inverses on each open chart image and proving the left-inverse equation on the whole modelRegion.

`R2ModelInverseProvider U` formalizes that producer. `handleNeatModelTarget_of_model_inverses` proves the conditional result `R2ModelInverseProvider U → handleNeatModelTarget U`, officially at `HMNeatR2Bridge-001.json`, exit 0. The inverse provider has no proof here. Deriving it from the frozen R2 chart assumptions remains a separate inverse-function and chart-boundary argument. R2.1 supplies the required fields directly.

## Throwing audit

`python3 environment/build.py HMAudit` passed at `build/HMAudit-003.json`, exit 0. It checks the exact R2.1 target proof type against both the frozen target and its full expanded statement. It also checks the global NeatFrontier witness type, the conditional R2 bridge, and the existing exact HA2a theorem.

All 203 owned constants across the 16 passing proof modules, including private and generated declarations, pass the safety checks. A shared explicit closure walk visits types, values, inductives, constructors, and recursor rules. It throws on unknown constants and on axioms outside propext, Classical.choice, Quot.sound.

The closure contains 36,847 constants and exactly those three permitted axioms. `EXACT_HA2A_HA1_R21_AND_CONDITIONAL_R2_TYPES PASS` and `ALL_OWNED_SAFE_STD3_KNOWN_CLOSURE PASS` are in the official log. Printed axiom checks for full R2.1 HA1, the conditional R2 result, and accepted HA2a agree with the closure walk. The failed HMSlope file is excluded.

## Existing results and boundaries

Accepted HA2a is retained as `HM.modelRetractTarget_holds` from HMRetract2. Previous receipts and source snapshots remain under build. VERIFICATION.json records all build histories, exact source and object checks, the frozen R2/R2.1 and reviewer input hashes, and the final acceptance scope.

All writes stayed within the assigned scope. Only the prescribed official and probe runners were used with the prepared Lean 4.35.0 and 240 s / 8 GiB limits. No Git state mutation, installation, environment or toolchain edit, sub-agent, network use, or frozen-input edit occurred.
