# CL-RESUME-C3-SMOOTH-CREASE: report

## Header

- Contract: integration `46c929acc`. ACK `f8403be2f`. Freeze `af16c3e21`.
- Owner: Claude-Q alone; no extra model and no project reread.
- Source: an explicit smoothing of the already proved ORIGINAL negative C3 producer (Freedman 1982 finite-stage context, printed pp. 385 and 388). The formula and its bounds are derived here; they are not attributed verbatim to Freedman.

## Result

`Poincare4D.ActualC3SmoothCrease.smoothCreaseFullTarget_holds : smoothCreaseFullTarget` is PROVED. The raw consumer gives `smoothCreaseFull_exact`.

**1. `smoothCrease ε q = q · smoothTransition ((q + ε)/(2ε))`.** For every `ε > 0`:
- `ContDiff ℝ ∞ (smoothCrease ε)`;
- `smoothCrease ε q = 0` for `q ≤ -ε`, and `= q` for `ε ≤ q`;
- `= max q 0` whenever `ε ≤ |q|`;
- `|smoothCrease ε q| ≤ |q|` and `|q - smoothCrease ε q| ≤ |q|` everywhere.

The two-sided witness is `ε = 1/1024 > 0`, with `smoothCrease (1/1024) (-1/512) = 0` and `smoothCrease (1/1024) (1/512) = 1/512`. No monotonicity or derivative bound is claimed; `smoothCrease` may be negative for negative `q`.

**2. `creaseMap β` (the contract's definition).**
- `creaseMap (max · 0) x = negativePhysical x` for EVERY `x`. This is root's ORIGINAL branch definition (`156b155e9`), unmodified, and the identity uses no geometric assumption.
- For `ε > 0` and `ε ≤ |x.2 - 1/8|`, `creaseMap (smoothCrease ε) x = negativePhysical x`.
- `ContDiff ℝ ∞ (creaseMap (smoothCrease ε))`, as a real map `ℝ × ℝ → ℂ × ℂ`.

## Proof

- **Smoothness of the crease.** `smoothCrease` is the identity times `smoothTransition ∘ affine`. Its regimes come from `zero_of_nonpos` / `one_of_one_le`, and its bounds from `0 ≤ smoothTransition ≤ 1`.
- **Agreement.** `creaseMap_congr`: `creaseMap` reads `β` only at `q = x.2 - 1/8`. With `max · 0` it matches `negativePhysical` branch by branch (`δ = q` on the left, `δ = 0` on the right).
- **Smoothness of the map.** `Circle.exp θ = Complex.exp (θ I)`, `Complex.contDiff_exp`, the smooth real scalars, `ContDiff.smul` and `prodMk`.

## Receipts

All receipts: Lean 4.35, environment `d367ce5071d9…`, zero warnings, watchdog clear.

| receipt | exit | source | olean |
|---|---|---|---|
| SmoothCreaseTarget-001 (frozen) | 0 | 0f4afcea7208 | 2018766e036d |
| SmoothCrease-001 | 0 | f0f7cc51a3b9 | 246145f827f7 |
| AuditSmoothCrease-001 | **1** | — | — |
| AuditSmoothCrease-002 | 0 | 22b3fc32d4aa | ae8f0dbe4731 |

- **Gate 001 (kept, failed).** It threw "The producer does not use `Circle.coe_exp`". That lemma is a definitional rfl rewrite and leaves no constant in the proof term, so requiring it was my error.
- **Gate 002 (passed).** It drops that name only. ALL28 (11 + 16 + 1, 7 of them generated); std3; owned and transitive safety; closure 29079. The target is SUPPLIED twice with the exact frozen type.
- **USES.** `Real.smoothTransition` and `.contDiff`, `.nonneg`, `.le_one`, `.zero_of_nonpos`, `.one_of_one_le`; `Complex.contDiff_exp`; root's `negativePhysical`.
- **Pins.** Root's `NegativeNativeMain`/`Target` and my `NegativeCorner`/`RadiusReadout` oleans equal their committed receipts (`SUPPLIER_PINS.json`).
- **Probes.** Run `002` failed (`abs_of_nonneg` rewrote `|q|` instead of `|1 - s|`). Run `003` passed and is byte-identical to the official source.

## Scope (NOT claimed)

- This is a candidate LOCAL smooth replacement. It equals the ORIGINAL map outside the narrow strip `|r - 1/8| < ε`.
- It does NOT prove preservation of the time ends, the seams or the global C3. It gives no ambient isotopy and no full immersion; the injective derivative and the port containment are root's.
- The global seam regularity remains unproved, as do Whitney/DET and the original theorem.
