# Freeze — CL-RESUME-C3-ORIGINAL-PLANE-ROUNDING

- `source/PlaneRoundingTarget.lean`: built into `build/PlaneRoundingTarget-001.json`, exit 0, zero warnings, std3. It is byte-identical to probe run `001`. Committed BEFORE any proof.
- Frozen: `originalPlaneRoundingTarget`, with its raw consumer `originalPlaneRoundingExactRaw`. It is the contract's clauses, with ORIGINAL objects only:
  - root's `readoutIndex`/`readoutShift` (negative native readout `156b155e9`), `creaseMap`, `smoothCrease`, `lChartDiffeo (ieFamily …)`;
  - my `readoutRect` and root's `originalSourceCollar`.
- **ε.** The contract's free `eps` is fixed to the consumer's `1/1024` (Codex `SupportedMain` `4dc1b8274`). The proof also gives a general-`ε` core lemma.
- **Model.** `modelWithCornersSelf ℝ ℂ` is written `𝓘(ℝ, ℂ)`.
