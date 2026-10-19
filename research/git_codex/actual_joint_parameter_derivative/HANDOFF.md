# Actual joint parameter derivative handoff

- Author: Codex subagent `/root/progress_deepseek` (not external DeepSeek).
- Proof commit: `15c3d19d1e3584cbe7a01468492353031ab4a00a`.
- Worktree/branch: `/Users/zeng/Lean4D-worktrees/codex`, `agent/codex`.
- Owned scope: `research/git_codex/actual_joint_parameter_derivative/` only.
- State: AUTHOR_COMPILED_STANDARD3, not independently reviewed or integrated.

## Exact actual new results

Namespace `Poincare4D.ActualJointParameterDerivative`, import `JointParameterAffine`:

1. `correction_scale A i x s` proves the original correction on every original interior/bottom/top index is `(1-s)*correction A i (x,0)`.
2. `normalizedFamily_affine A x s` proves original H(x,s)=(1-s)H(x,0)+sH(x,1) for **every real s**.
3. `normalizedFamily_hasDerivAt_parameter A x s` proves the actual parameter derivative is exactly `g x-jointFunction A (x,0)-A.b/2`.
4. `normalizedFamily_off_allKernels` and `normalizedFamily_parameter_slope_off_allKernels` supply the genuine original baseline formula outside the original finite kernel union and coefficient `-A.b/2`.

The original physical end charts and spatial-only if/dite zero-extension tests are explicitly proved affine in EndCorrectionAffine. The interior case reuses DS074 `interiorCorrection_eq`; the finite sum retains original Index F c. These are actual original A/H identities, not a new affine family or assumed affine predicate. No new geometric, regularity, T2, native-g-smoothness or bounded-parameter hypothesis is introduced.

## Verification

Two saved final mathematical sources plus Audit: official Lean 4.35.0, exit 0, zero warnings. All **15 owned declarations** (14 public mathematical theorems plus Lean-generated original-top equation declaration) satisfy transitive standard-three axioms and the unsafe/partial/implementedBy/owned-axiom rejection. Exact source hashes, receipt paths and full principal theorem types are recorded in verification.json / build/Audit-001.log. All failed attempts are retained.

## Next consumer and limits

Use these exact original parameter/baseline formulas in actual deep-fixed/relative transport. The separate native_joint_suspension proof `39473dcb0a9caabcc416fa978dd98cb584fa2866` already supplies generic native suspension construction and true completeness; this package does not duplicate that worker's source. No moving endpoint homeomorphism, whole-upper crossing, handle cancellation, product, DET, smoothing or original Poincaré completion is claimed.
