# DS076 — capture the actual critical fibre and prove off-support strip regularity

Owner DeepSeek, existing worktree/branch; NEW exclusive directory `research/git_deepseek/DS-076-critical-fiber-capture/`, module `CriticalFiberCapture.lean`. DS074 `3f53a4e3` and DS075 `41661dcc` are complete; reuse them. New root actual three-stratum patch is proof `5f67fa59c305396f125404f65bdc7f16c5acd2b6`, in Codex `research/git_codex/actual_three_stratum_joint_patch/`, import `ActualJointPatch`. Its environment plus your DS075 environment suffice; prepend existing root objects. No old dependencies rebuild or duplicate local geometry.

Consumer: root's actual moving-level flow. Codex separately proves on-support narrow-band regularity. You own off-support capture and regularity ONLY. Do not redo on-support model derivatives, bottom/top regularity, or joint sum construction.

Use original `F : JointFamily U g f₀ f₁ u v N`, `A : JointRoundings F c η` and the SAME native capped W throughout. The true support is root `ActualThreeStratumJointPatch.allKernels A`, not the union of all old cells. All indices and empty fibres must remain legal.

CP1, no extra geometry input:
```lean
theorem critical_fibre_subset_allKernels (hc : c ∈ Icc u v) :
  {x | g x = c ∧ IsCriticalPointAt I_native g x} ⊆ allKernels A
```
For each actual critical x use the literal interior index p=(x,critical proof,gx=c); choose y=0 in the ORIGINAL DS074 correctionBall. `A.sameI p` and `F.interior.center` plus `(A.DI p).map_zero` give x, and q.R₀_nonneg/q.R₀_R₁ give the positive radius. Do not assume critical points already lie in a support or that there is only one critical point.

CP2, exact off-support derivative from the already constructed corrections: for x∉allKernels A prove spatial `mfderiv I_native` of `jointFunction A (·,s)` equals that of g, for every real s. Use compact/closed allKernels and uniform baseline equality, or the existing finite-patch derivative lemma. No resulting derivative equality is allowed as a premise.

CP3, on an actual isolated critical-value band, derive regularity OFF support. Inputs are the explicit known band data (not the desired regularity):
```
ha : 0 < a
hband : Icc (c-a) (c+a) ⊆ Icc u v
hisolated : ∀ x, g x ∈ Icc (c-a) (c+a) →
  IsCriticalPointAt I_native g x → g x = c
hsmall : A.b/4 + 2*(A.b/200) ≤ a
```
For every real s∈Icc0 1 and x∉allKernels A satisfying
`|jointFunction A (x,s)-c+(A.b/4)*(1-2*s)|≤2*(A.b/200)`, prove the actual joint-function slice noncritical at x. Use the off-support equality to bound `|g x-c|≤a`, then CP1/2. Preserve all hypotheses honestly: ha/hband/hisolated are supplied later by actual finite-critical-value/common-band producer, hsmall by choosing rounding eta≤a/2. Do not introduce an assumption already saying x is regular or the target family is regular.

If CP1/2 compile, continue CP3 without a review wait. Official435 source build/std3 output, commit+handoff with exact consumers. Only source allowlist: your DS074/075, root two modules above, canonical `JointHandleSeparation.lean` around InteriorFamily.center. No full-project scan, no new account/model/permissions/public push. ACK and actual work; handoff each compiled checkpoint if session budget stops. This package does not prove full handle cancellation, W product, DET or original Poincare.
