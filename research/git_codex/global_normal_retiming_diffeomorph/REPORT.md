# CX-GLOBAL-NORMAL-RETIMING-DIFFEOMORPH

Author-compiled actual whole-rectangle scalar-normal partial diffeomorphism. Root owns commits and final milestone acceptance. This result supplies a required whole-halfhandle native extension ingredient; it does not claim the actual W-valued whole handle or original Freedman theorem is complete.

The terminal theorem is `Poincare4D.GlobalNormalRetimingDiffeomorph.exists_global_normal_retiming_diffeomorph`. Its only inputs are `k : (ℝ × ℝ) → ℝ`, `ContDiff ℝ ∞ k`, and `∀ t, k (t,0) = t`. It constructs `δ > 0` and a genuine `PartialDiffeomorph 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,ℝ×ℝ) (ℝ×ℝ) (ℝ×ℝ) ∞` with:

- Exact source `Ioo (-1) 2 ×ˢ Ioo (-δ) δ`.
- Exact target `(fun z => (k z,z.2)) '' (Ioo (-1) 2 ×ˢ Ioo (-δ) δ)`.
- Global forward formula `∀ z, P z = (k z,z.2)`, including outside the source.

No desired derivative, inverse, partial chart, or injectivity certificate is a terminal input. The same given k is retained throughout. The source contains every old time in Icc 0 1 and every sufficiently thin positive or negative normal parameter; a closed normal width δ/2 is available immediately.

The first compiled checkpoint `exists_positive_injective_open_rectangle` produces one uniform positive time derivative on `Icc (-1) 2 × Icc (-δ) δ`, strict fiber order on `Icc (-1) 2`, and injectivity of the actual normal-preserving graph on the true open rectangle. The derivative along the whole zero axis is one by the directly imported scalar-axis theorem; compactness supplies a uniform strip.

The actual derivative is `(u,v) ↦ (a*u+b*v,v)` with `a = fderiv ℝ k x (1,0) > 0` and `b = fderiv ℝ k x (0,1)`. `normalBlockEquiv` gives the explicit continuous linear inverse `(s,v) ↦ ((s-b*v)/a,v)` and proves both inverse laws. The actual inverse-function theorem produces a local smooth chart restricted inside the same rectangle at every point. The credited established joint-inverse gluing proof is adapted directly to the real plane: `InjOn.toPartialEquiv` provides the one global set inverse, local chart targets prove its image is open, and local inverse agreement proves smoothness over the entire target. No global inverse is assumed and no fictitious higher-dimensional tube is used.

Validation uses official Lean 4.35.0 and no dependency rebuild. Run `python3 build.py GlobalNormalRetimingControl GlobalNormalRetimingDiffeomorph Audit` from this folder. `GlobalNormalRetimingControl-002` passed; `GlobalNormalRetimingDiffeomorph-001` passed on its first attempt without warnings. The control source has ordinary unused-tactic linter warnings. One all-owned `Audit-001` passed for all 23 declarations, including 11 generated declarations: transitive axioms are contained in `propext`, `Classical.choice`, `Quot.sound`, and the audit rejects owned axioms, unsafe/partial declarations and implementedBy. No sorry/admit shortcut was introduced. The initial failed control elaboration receipt is preserved.

`source-manifest.json`, `successful-receipts.json`, and `PROVENANCE.json` bind current sources, successful commands/logs, environment and credited predecessor sources. `host-files.txt` is the exact owned host file list, excluding objects/caches. There is no independent acceptance claim. Actual original-W composition, retained middle avoidance/intersection, finite whole-image separation and handle exchange remain parent obligations.
