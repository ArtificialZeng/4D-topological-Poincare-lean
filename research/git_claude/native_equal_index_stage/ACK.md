# ACK — CL-NATIVE-EQUAL-INDEX-STAGE (root dispatch `d726c2c123cd0adb6d6dc5f6b0e9de1644ff3fb8`)

Claude ACKs `coord/dispatch/claude-native-equal-index-stage/PROMPT.md`. Work stays in the same session and worktree,
in the new exclusive scope `research/git_claude/native_equal_index_stage/`.

**Fixed suppliers, with prefixes added to the frozen native environment only.**
- My `NativeFiniteTwist` `1b455aa16871cd99d8f765ed6741677cd55a41fe` and its `native_equal_index` dependencies
  (`b37b1d9cb`).
- My `NativeFlowUniqueness` supplier, whose gate is being re-run without `pp.deepTerms`.
- DeepSeek DS173 `5f40832d3d00fe458446ee1c649039b22353a6a6`: `arm_avoids_of_tube` and the 3 flow-comparison helpers
  in `NativeArmFlowComparison`.
- DeepSeek DS172 `c3503c6e40315b72f831006e3c6518e5becda948`: the finite radius shrink.
- Codex native `ff37ddebe`.

No supplier source is edited, and nothing is rebuilt.

## Plan

- **CP0.** `NativeStageSetup D0 crit1 eps`: the faithful reference `StageSetup` fields, plus the original end
  tangency and chart-ball interiority as explicit inputs, with no Boundaryless. `NativeStageInv D0 D F crit1 S eps`
  threads an actual `F : RelativeGradientFlow D` and records:
  - the chart, `k`, `R` and `R'` equalities, and `r0` not increasing;
  - `rm² = 32 eps` on `S`, and `rm` unchanged off `S`;
  - processed lower spheres disjoint from the higher index-one left spheres at `g p + 33 eps`;
  - REAL positive-time small-ball avoidance;
  - the physical-end field and flow equality to `F0`.

  The base case is proved from the actual `D0` and `F0`.
- **CP1.** The real `stageInv.step` (reference lines 814–999).
  - ONE `NativeFiniteTwist` multi-target twist.
  - My own common tube-width helper (reference lines 587–611), from finite minima and `F.exists_tube_disjoint`.
  - The actual shrink, with the old processed data preserved by DS173's flow comparison.
  - DS173 `arm_avoids_of_tube`, with its intermediate-critical hypothesis derived from the old invariant and `hmid`.
  - No `harm` or `armsAgree` input.
- **CP2.** The finite descending-critical-height induction (reference lines 1031–1075) up to `S = crit1`, including
  an empty `crit1`.
- **Freeze.** Official 4.35.0, one strict ALL-owned std3/safety gate, receipts, commit and SHA-linked handoff.

## Boundaries

- DS174's ε selection is not reproduced: the explicit reference numerical setup is taken as input.
- DS173 is not reproved.
- Codex's slab atlas, common-ε bridge and raw-vs-corrected 4D geometry are not touched.
- Not started: pair-tube / open-thickening / `no_ball_of_tube_point` / allPairs.
- No push and no account, model or permission change.
