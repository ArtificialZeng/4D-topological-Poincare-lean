# Local boundary lift — author result

FINAL author PASS under official Lean 4.35.0. Source SHA256: `28ef9e3ac75441786308eccc938cc7467f3d6331da9f4a1d76d5c98ac5575469`. Both public declarations compile with an empty whole-source diagnostic log and use only `propext`, `Classical.choice`, and `Quot.sound`. Seventeen explicit source/object/config/checker/query hashes are unchanged.

Namespace: `Poincare4D.WhitneyExit.LocalBoundaryLift`.

`exists_global_real_parameter` starts from an actual open neighborhood `V` of zero with `ContDiffOn ℝ ∞ r V`, `r 0 = t`, and an arbitrary open complex target containing `(t : ℂ)`. It constructs a globally smooth real `ρ` that agrees with `r` as a whole germ at zero and whose entire real-axis complex image lies in that target.

The literal construction is `ρ u = t + β u * (r u - t)`. The bump has closed support in an actual neighborhood where `r` is smooth and `‖r u - t‖` is less than a chosen target-ball radius. Outside that support `ρ` has the constant germ `t`; within it the factor lies in `[0,1]`, giving the required full range bound. Thus the old local function is never assumed globally smooth.

`exists_local_boundary_lift` takes a genuine `PartialDiffeomorph 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) N ℂ ∞`, `(t : ℂ)` in its target, and the same real parameter with `deriv r 0 ≠ 0`. It outputs an actual `γ : ℝ → N` with:

```text
global ContMDiff ∞ γ
IsDiffImmersionAt γ 0
γ =ᶠ[𝓝 0] (fun u => a.symm (r u : ℂ))
γ 0 = a.symm (t : ℂ)
∀ u, γ u ∈ a.source
```

Only `TopologicalSpace N` and `ChartedSpace ℂ N` are required; no additional Hausdorff or global-manifold instance is assumed. Global smoothness is proved by composing the actual chart inverse only with the newly controlled range inside its smooth target. Regularity at zero is proved from the actual nonzero scalar derivative, the injective real inclusion in `ℂ`, native tangent-space derivative transport and the local diffeomorphism property of the chart inverse. Global injectivity or regularity away from zero is not claimed.

## Necessary local-smoothness precision

The theorem deliberately uses a fixed open neighborhood carrying `ContDiffOn ∞`. Bare `ContDiffAt ℝ ∞ r 0` does not provide that assertion: Mathlib's `Analysis/Calculus/ContDiff/Defs.lean:929` explicitly permits neighborhoods to depend on the finite derivative order. Correspondingly `ContDiffAt.contDiffOn` (`:1013`) needs `m = ∞ → n = ω`, and `ContDiffAt.eventually` (`:1035`) excludes `n = ∞`. A globally smooth exact germ cannot simply be obtained from the weaker pointwise quantifier. The actual `UpperArcExitParameter.exitParameter_data` producer supplies the stronger, genuine neighborhood through its explicit denominator-nonzero domain, so no desired curve/lift is introduced as an extra hypothesis.

The complete proof uses only Mathlib imports. Its final fresh gate excluded all DG, Poincare and other research library paths and reused only the normal Mathlib/package/toolchain cache. This is an author result, not an independent review or a full recursive import-closure rebuild.

Evidence: `local-boundary-lift-evidence/verification.json`. Freeze: `LocalBoundaryLift-source-freeze.json`. Fresh object: `local-boundary-lift-evidence/objects/LocalBoundaryLift.olean`. Reproduction: `python3 research/whitney_exit/verify_local_boundary_lift.py` from the project root. No older frozen or canonical source was changed.
