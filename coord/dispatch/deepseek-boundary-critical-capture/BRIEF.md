# DS077 — actual end-critical capture and OFF-support boundary regularity

Owner DeepSeek, same worktree/branch. DS076 `ba70f91b` is complete after concrete root guidance; retain all its proofs and drafts. NEW exclusive directory `research/git_deepseek/DS-077-boundary-critical-capture/`, module `BoundaryCriticalCapture.lean`. Root owns the whole global-family assembly; Codex separately owns boundary ON-support regularity `fa28cc10`. Do not redo either.

Consumer: an actual moving-level flow on the same W must have noncritical restrictions to its native bottom and top ends, not merely a nonzero ambient derivative. Import root `ActualJointPatch`5f67fa59, DS076 `CriticalFiberCapture`, `OriginalEndKernels`, and compiler-required existing APIs. Reuse DS076 environment plus own objects; no dependency rebuild.

CP1: without extra geometric inputs, for original F,A and hc:c∈Icc u v prove:
```
∀ x, f₀ x=c → IsCriticalPointAt E4model f₀ x →
  bottom U x ∈ allKernels A
∀ x:U, f₁ x=c → IsCriticalPointAt E4model f₁ x →
  top U x ∈ allKernels A
```
Use the literal original BottomAt/TopAt index, F.bottom/top.center, χ.map_zero, original closedHandle at zero and time 0 in the actual parameterKernel. This should not assume every boundary point or critical point lies in an old box; prove the required critical-center membership. Small_model_mem_closedHandle from OriginalEndBoxCore may help, but the parameterKernel energy must really be 0 at the chosen center. Keep k=0/4.

CP2: for any bottom/top point outside allKernels, prove the derivative of `jointFunction A (bottom U ·,s)` / top equals that of `g∘bottom` / `g∘top` on the ORIGINAL P/U E4 model, for every real s. Pull the actual common spatial off-support neighborhood back through continuous bottom/top. Do not assume a derivative equality.

CP3: given an actual isolated band for f₀ or f₁ and explicit ORIGINAL baseline end identity
`hend : ∀x,g(bottom U x)=f₀ x` (top analog), derive off-support boundary noncriticality in the same global moving band `|jointFunction A(end x,s)-c+(A.b/4)*(1-2*s)|≤2*(A.b/200)`, s∈Icc0 1. Band premises match DS076 (`0<a`, Icc(c-a)(c+a)⊆Icc u v, critical values in it equal c, b/4+2(b/200)≤a). Use CP1 to contradict x outside K; do NOT try to claim the strip avoids c for all s. End identities are explicit original baseline data already supplied by the native product collars, not a new desired-regularity premise.

Proceed CP1→2→3 immediately upon actual author compile, no review wait. Commit and handoff official435/std3 with exact files, preserving failed attempts. If blocked on a concrete dependent chart/zero API, supply that exact error; no status-only stop before trying Lean. No account/model/limits/permission/public push changes. Do not claim global product/DET/Poincare. Only source allowlist: named existing objects, OriginalEndBoxCore, JointHandleSeparation bottom/top fields and DS076 proof.
