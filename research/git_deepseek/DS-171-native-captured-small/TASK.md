DS171 - genuine eventual shrinking for the actual stable-slice captured set, arbitrary Morse index.

# Exact independent DS task: general native stable-slice shrinking

Owner scope: root should allocate a new exclusive DS directory, e.g. `research/git_deepseek/DS-next-native-captured-eventually-small/`. This file is a dispatch specification, NOT a proof or an active call. Root controls DS mutual exclusion and actual execution. Do not touch native_uniform_exit or existing supplier sources.

Imports: `NativeBasinCaptured` from fixed DS170 commit `11a5c82eb4fa9c703990d0cfa3af24e91c68d41b`; `NativeModelFlowConfinement` from the fixed native source/object stack (source at ff37ddebe2440f0f11897ca7529f34c79ab7acb8 also matches the inherited 4852636 integration). The existing actual zero-basin source at `48c3b96468e27f69cbe67cf44f53d1a40f7f71fe` may be read as proof guidance; do NOT merely restate its index-zero result. Use the official435 inherited object environment; no whole-library rebuild.

Namespace/API: `Poincare4D.NativeRelativeCriticalSwap.RelativeGradientFlow`. The context is exactly DS170 NativeBasinCaptured.lean: P topological/charted Euclidean4/smooth/T2; U:Opens P; g:actual CappedCylinder U→Real; actual a,b,crit,D,fiveModel,F. Proposed public name `nativeCaptured_eventually_small`:

```lean
(F : RelativeGradientFlow D)
{r : CappedCylinder (U:Set P)} {hr : r∈crit}
{x : CappedCylinder (U:Set P)} (hx : x∈F.nativeCaptured r hr)
{rho : ℝ} (hrho : 0<rho) ⊢
∃T : ℝ, ∀t, T≤t → F.flow t x∈(D.chart r hr).χ ''
  {y | morseNorm 5 y<rho ∧ negPart (D.chart r hr).hk y=0}
```

This is for EVERY Morse index, not only k=0. Do not add an index-zero assumption, C∞/SC/Boundaryless, desired attraction/terminal/classifier, arbitrary tube certificate or any new stable-entry input beyond the actual nativeCaptured membership. No new captured definition: directly consume DS170's literal stable-slice saturation. Its witness time may be any real number.

Minimal read list: DS170 NativeBasinCaptured.lean; native_relative_critical_swap/NativeModelFlowConfinement.lean:38 (actual coordinate ODE), :45 (actual forward stable-slice confinement); native_relative_critical_swap/NativeGradientFlowLaws.lean (actual flow laws); reference Strip/Terminal.lean:22–51 (pure scalar decay) and :507–end (reference captured_eventually_small). Existing zero-basin NativeIndexZeroBasinTube.lean's private scalar estimate/uniform-attraction proof is optional guidance.

The genuine analytical chain is: unpack ONE actual stable-slice entry (negPart=0), keep its forward orbit in the original compact coordinate ball by the already proved native confinement, use ModelField.theta_ge_of_le to obtain a positive scalar rate bound, and integrate the existing coordinate-ODE derivative estimate for normSq_posPart. This proves eventual arbitrary-radius shrinking. The reference pure scalar estimate has no Boundaryless requirement, but no compiled Terminal object is available in the inherited bank; if needed include that small scalar calculation privately from already loaded ModelField lemmas rather than rebuilding Terminal/library or exporting a duplicate generic layer. Preserve arbitrary Morse index; negPart=0 is from the supplied real stable-slice entry, not Fin0.

Real consumer: original Cancellation/Setup/Bridge.lean IsClassFun.extend, at the hC neighborhood argument, uses captured_eventually_small to move an actual captured point into a common small chart neighborhood and pull its constant-class neighborhood back by the real continuous F.flow T. This is independent of the actual uniform exit for non-stable initial points in native_uniform_exit. Return real main/audit official435 receipts, all-owned std3/safety records, frozen source/host allowlist and fixed supplier SHAs. Root owns Git.


Execution: existing isolated deepseek-4 only; exclusively research/git_deepseek/DS-171-native-captured-small/. Module NativeCapturedEventuallySmall. Root owns shared Git. No live previous DS child; DS170 completed/hostcommitted. Codex owns native_uniform_exit and will NOT implement this stable-decay block. First read the listed actual stable ODE and DS170 header, then write genuine source; no whole repository reread or rebuilding inherited library. Official435 build: python3 environment/build.py NativeCapturedEventuallySmall from this scope. After main PASS run ONE strict all-owned std3/safety audit with actual terminal type and #print axioms. Freeze REPORT.md, READY.json/author-build.json and actual source-linked receipt metadata, host files restricted to this scope excluding objects and .gitignore. Absolute cwd and log paths; repo-relative manifest files. Preserve failed build logs. Do not claim Bridge or cancellation or original theorem complete. No direct Git, Desktop duplicate, account/payment/API/model/permission changes.
