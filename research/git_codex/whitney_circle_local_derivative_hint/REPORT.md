# Compiled Whitney-circle local derivative hints

Frozen after official Lean 4.35 successful source-stable helper004 and Audit001. No further mathematical edits or recompilation are needed. This closes only DS101's narrow local-derivative/affine-chain-rule API obstruction; no DS101 circle source was written here.

Import `LocalDerivativeHint` and open `Poincare4D.WhitneyCircleLocalDerivativeHint`. Prepend this scope's `objects` bank to DS100's existing official environment (retained in environment.json).

Compiled APIs:

- `eventuallyEq_mfderiv_apply_one f₁ f t h`: local equality `h : f₁ =ᶠ[𝓝 t] f` implies equality of ambient mfderiv evaluated at `1 : ℝ`.
- `eventuallyEq_mfderiv_apply_one_ne_zero f₁ f t h hv`: transfers nonzero evaluated mfderiv through that local equality.
- `affine_mfderiv_apply_one_ne_zero A hA hv a b ha t`: a smooth real curve with everywhere nonzero velocity remains regular under `s ↦ a*s+b`, for `a ≠ 0`. Use `(a,b)=(2,0)` and `(-2,2)` for the two halves, then the local-equality transfer.

The exact compiled tangent-cast bridge is `h.mfderiv_eq`, followed by `congrArg (fun L : ℝ →L[ℝ] TangentSpace (𝓡∂ 4) (f₁ t) => L (1 : ℝ))` and `change` of that evaluated equality. The explicit tangentSpaceCast has identity underlying function in the actual model, so `change` succeeds directly. No extra tangent-space theorem or inventory is required.

For affine source derivatives, after `rw [mfderiv_eq_fderiv]`, use an explicit `change (fderiv ℝ (fun s : ℝ => a*s+b) t) (1 : ℝ) = a` before `fderiv_apply_one_eq_deriv`. The ambient chain-rule proof uses `calc`/explicit terms instead of a rewrite search across implicit tangent-space types.

Current helper source SHA256: `853d95c16e83ca0d3818132e721d7a26736d445063ec84857a42d62f15458d6f`.
Current Audit source SHA256: `49cd9ece434d97da46de60ba1f16624b94b7f9b266e7d5efbcd0737dc49446e4`.

Both final logs contain no compiler warnings/errors. All THREE owned mathematical declarations, private/generated included by the module audit, have only propext/Classical.choice/Quot.sound. Audit rejects owned axioms, unsafe, partial, and implementedBy. Actual commands, timestamps and log hashes are in build/LocalDerivativeHint-004.json and build/Audit-001.json; verification.json and READY_FOR_COMMIT.json bind the exact final sources. Earlier unsuccessful attempts are preserved locally and are not part of this host files list.

No Git/index, task/state, old-source, DS101 target, field/flow or reference-library edits were performed. Root may administratively commit this exact candidate and supply its import/API to one bounded DS101 retry. Mathematical acceptance and the complete DS101 circle remain separate.
