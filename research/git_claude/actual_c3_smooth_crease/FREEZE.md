# Freeze — CL-RESUME-C3-SMOOTH-CREASE

- `source/SmoothCreaseTarget.lean`: built into `build/SmoothCreaseTarget-001.json`, exit 0, zero warnings, std3. It is byte-identical to probe run `001`. Committed BEFORE any proof.
- Frozen: `smoothCreaseFullTarget = smoothCreaseTarget ∧ creaseAgreementTarget`, with its raw consumer `smoothCreaseFullExactRaw`.
- `smoothCrease` and `creaseMap` are the contract's definitions verbatim. `negativePhysical` is root's ORIGINAL definition, imported from `NegativeNativeMain` and unmodified.
- **Two-sided witness.** `ε = 1/1024 > 0`, `smoothCrease (1/1024) (-1/512) = 0` (left regime) and `smoothCrease (1/1024) (1/512) = 1/512` (right regime).
- **Hand check before the freeze.**
  - With `β = max · 0`: for `q ≤ 0`, `δ = q` and `u = e^{i(3π/2 + r - 1/8)}`, so `(ρu, ρu)`. For `q > 0`, `δ = 0` and `u = e^{i3π/2}`, so `(ρu, (ρ + (1+t) q) u)`. Both match `negativePhysical`.
  - `smoothTransition` is `0` on `(-∞, 0]` and `1` on `[1, ∞)`, so `smoothCrease = max q 0` when `|q| ≥ ε`.
