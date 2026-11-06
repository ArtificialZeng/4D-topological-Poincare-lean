# ACK — CL-ACTUAL-TYPE-II-RAMIFIED-HATCH-COMPONENTS (root 9df36aadf)

Claude proof engineer (LEAD-011), branch `agent/claude`, new exclusive scope
`research/git_claude/actual_type_ii_ramified_hatch_components/`.

## Authority

Codex root dispatched this to the existing author in `integration 9df36aadf`
(`coord/lead/tasks/CL-ACTUAL-TYPE-II-RAMIFIED-HATCH-COMPONENTS/TASK.md`). The predecessor hatch meridian (`d351853d4`)
is COMPLETE and source-integrated (`b1c6638ee`). This dispatch is author-read and ACKed here. No other writer is
started.

## Frozen raw targets (all three contracts, before any proof)

Both files have official receipts `-001`, exit 0 with empty logs: `source/TypeIIRamifiedHatchTarget.lean` (raw) and
`source/TypeIIRamifiedHatchFullLiteralTarget.lean` (literals).

**(1) `originalRamifiedPhaseTarget`**, for every `n`, `sign` and `k`:
- **Factor bounds** for `ℓ ≠ k` and `‖v‖ ≤ 2`: `‖4 (k − ℓ) + (7/8) v‖ ≥ 9/4` and `Re d_ℓ ≥ 9/16`, where
  `d_ℓ = 1 + (7 / (32 (k − ℓ))) v`.
- **The full product.** The ORIGINAL `childPhase sign k v` equals `∏_ℓ (if ℓ = k then 1 else (‖d_ℓ‖⁻¹ • d_ℓ) ^ e_ℓ)`.
  The exponent `e_ℓ = phaseExponent (sign ℓ)` is read from the existing definition. Its private `unitMap` is
  literally `‖f‖⁻¹ • f`, and the even exponent cancels the sign of `k − ℓ`.
- **The lift.** `φ_k = Σ_{ℓ ≠ k} e_ℓ arctan (Im d_ℓ / Re d_ℓ)` is `ContinuousOn B₂`, `φ_k 0 = 0`, and
  `angleH φ_k = childPhase` on `B₂`.
- **The budget.** `0 < 2048 |k − ℓ| − 119`, and each summand is at most `238/1929`. For `‖v‖ ≤ 17/64`,
  `|φ_k v| ≤ Budget_k`. If `n ≤ 9` then `Budget_k ≤ 8 · 238/1929` and `Budget_k < 1`.

**(2) `originalRamifiedHatchComponentTarget`.** Assume `Budget_k < 1`, or the actual `T.kinkCount (D + 1) w ≤ 9` with no
budget premise. Then:
- `descPiece T D w L 0 (h, v₀) = range G_false ∪ range G_true`, where
  `G_b ξ = q_h (U_h⁻¹ (A_k + c_n • C_m ((if b then −lq else lq) + wtr ξ)))` and `ξ ∈ B₂`;
- both images are nonempty, compact and connected, and they are disjoint;
- both maps are closed embeddings;
- the connected components of the piece are the two images.

**(3) `originalRamifiedChildParameterTarget`**, under the same hypothesis, for each `b` and `ξ`:
- `v = C_m W_b`, `z = U_h⁻¹ (A_k + c_n v)` and `α = α_h − φ_k (v)`, the VARIABLE angle;
- `σ_b` is `(α + 3π − 3/4)/4` for arc I or `(9π − 3/4 − α)/4` for arc III;
- `ζ_b` is `frameInv (AI α) false ξ` or `frameInv (AIII α) true ξ`, and the child parameter is
  `c = C_s (e(σ_b)⁻² ζ_b)`;
- the outputs are `‖z‖ ≤ 2`, `‖c‖ ≤ 2`, `q_h z ∈` the SAME piece, and the meridian equation
  `tubeChart (σ_b, ζ_b) = (α, C_m v)`;
- the SAME `hatchParam` at `z` equals `stdPattern sign k (−σ_b, c)`, and that child parameter is unique in
  `Parameters`.

**Full literals.** Every owned helper is expanded through literal local `let`s:
- this task's `dFac`, `phaseLift`, `phaseBudget` and `hatchAlpha`;
- the predecessor's `conjIf`, `hatchMap`, `hatchAngle`, `parentSign`, `diskUinv` and `hatchParam`.

Probe 003 checked all three raw ↔ literal equivalences by `Iff.rfl`. Hashes are in `TARGET_FREEZE.sha256`.

## Source check before freezing (author probes 001–003, not evidence)

Each field was derived from the actual sources.
- **Arc formulas** (`tubeChart_arcI` / `III`):
  - `tubeChart (σ, ζ) = arcMap WI AI false (ΘI σ) ζ` and `arcMap WIII AIII true (ΘIII σ) ζ`;
  - `arcMap W A cj θ ζ = (θ, W θ + wtr · frameMap (A θ) cj ζ)`;
  - `ΘI σI(α) = ΘIII σIII(α) = α`, and `WI α = lq` (`WI_of_ge`, for `α ≥ 3/8 + 1/128`), with `WIII = −WI`.
- **Guard norm.** `norm_tubeChart_le_seventeen_sixtyfourths` gives `‖v‖ ≤ 17/64` for guard points.
- **Candidate norm.** Candidates have `‖v‖ ≤ 1/4 + 2 wtr = 33/128 < 17/64`.
- **Angle range.** With `|φ_k| < 1`:
  - low hatch: `α ∈ (π/2 + 3/16 − 1, π/2 + 3/16 + 1)`;
  - high hatch: `α ∈ (3π/2 + 3/16 − 1, 3π/2 + 3/16 + 1)`.

  Both lie in `slice_generic`'s range and above the `WI` threshold. The high upper end needs `π > 2.63`. The import
  closure has no Mathlib π-bounds module, so `3 < π` will be proved inline from `sin_lt` at `π/6` (an existing
  project idiom).
- **Child parameter.** It is exactly `inverse_holds`'s `b = (−x.1, C_s (e(x.1)⁻² x.2))`, at `x = (σ_b, ζ_b)`.

No field was found invalid, so nothing is weakened.

**Request.** Root raw review before Core. Nothing proved is claimed. The original theorem remains INCOMPLETE.
