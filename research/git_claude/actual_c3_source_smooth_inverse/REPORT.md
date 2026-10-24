# CL-RESUME-C3-SOURCE-SMOOTH-INVERSE: report

## Header

- Contract: integration `8d024c87b`. ACK `a9f618a48`. Freeze `15bfb4fb3`.
- Owner: Claude-Q alone; no extra agents, no other source edits, no full-project reread or whole-library rebuild.

## Result

`Poincare4D.ActualC3SourceSmoothInverse.sourceSmoothInverseTarget_holds : sourceSmoothInverseTarget` is PROVED. The raw consumer gives `sourceSmoothInverse_exact`.

- **Global smoothness.** `ContDiff ℝ ∞ (originalSourceCollar m sign)` holds for every `m` and `sign` (`originalSourceCollar_contDiff`).
- **Local smooth inverse.** For every `m`, `sign` and `x` with `-1 < x.1`, `collarChart m sign hx : OpenPartialHomeomorph (ℝ × ℝ) ℂ` satisfies:
  - `x ∈ e.source`, and `e y = originalSourceCollar m sign y` on `e.source` (by rfl);
  - `ContDiffOn ℝ ∞ e e.source` and `ContDiffOn ℝ ∞ e.symm e.target`.

## Proof

1. **Smoothness.** Root's `originalBoundaryCurve_exp` gives `curve r = R · exp ((π · radialLocalTime s r) I)`. `radialLocalTime` is affine (`fun_prop`), `Complex.contDiff_exp` handles the exponential, and the collar is `(1 + t) • curve r`.
2. **Rank, with no hypothesis.**
   - Root's `originalSourceCollar_det` gives `det = (1+t) · originalBoundarySpeed s · R²`, which is `> 0` on `{-1 < t}` by `originalBoundarySpeed_pos` and `outerRadius_pos`.
   - `injective_of_det_ne_zero` turns a nonzero real `2×2` determinant into an injective `ℝ² → ℂ`. With `finrank 2 = 2`, `linearEquivOfInjective` gives the continuous linear equivalence `collarDerivEquiv`, and `HasFDerivAt` holds with it.
3. **Inverse function theorem** (pinned Mathlib).
   - `ContDiffAt.toOpenPartialHomeomorph` gives the local homeomorphism `= originalSourceCollar`. It is restricted by `restrOpen` to the open set `{-1 < t}`, so the derivative is an equivalence at EVERY source point.
   - Smoothness on the source comes from global smoothness.
   - Smoothness of `e.symm` at every target point `a` comes from `OpenPartialHomeomorph.contDiffAt_symm`, using the equivalence at `e.symm a` (which lies in `{-1 < t}`).

The derivative, determinant, speed, radius and exp lemmas are root's, CONSUMED and not reproved.

## Receipts

All receipts: Lean 4.35, environment `5b1b938a9101…`, zero warnings, watchdog clear.

| receipt | exit | source | olean |
|---|---|---|---|
| SmoothInverseTarget-001 (frozen) | 0 | c8e5f7e275fc | ce1559adfa29 |
| SmoothInverse-001 | 0 | 82613060c234 | 05d12b4f56ac |
| AuditSmoothInverse-001 | 0 | 76c30fa4ffa3 | 585c3e7813b2 |

- **Gate.** ALL27 (2 + 24 + 1, 11 of them generated); std3; owned and transitive safety; closure 35929. The target is SUPPLIED twice with the exact frozen type.
- **USES (11 direct suppliers).**
  - Root: `originalSourceCollar`, `originalSourceCollar_det`, `originalBoundarySpeed_pos`, `originalBoundaryCurve_exp`, `sourcePlaneDet`, `outerRadius_pos`.
  - Mathlib: `ContDiffAt.toOpenPartialHomeomorph`, `mem_toOpenPartialHomeomorph_source`, `OpenPartialHomeomorph.contDiffAt_symm`, `restrOpen`, `LinearMap.linearEquivOfInjective`.
- **Pins.** Root's `OriginalSourceCollar*` and `OriginalBoundaryOrientation*` oleans equal their committed receipts (`SUPPLIER_PINS.json`).
- **Probes.** Run `002` failed: a bogus `rw` line, and `ext` on a product domain does not introduce `v`. Run `003` passed and is byte-identical to the official source.

## Scope (NOT claimed)

- This is local smooth compatibility in the ORIGINAL source plane only.
- Not claimed: a global disk immersion, boundary or time-zero seam smoothing, Whitney/DET, the theorem.
- Not done here: root's native source-subtype embedding and compact-support gluing, and Codex-3's generic continuous gluing.
