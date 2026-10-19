# DS-011 trumpet — concrete construction design (no proof claimed)

Follow-up to `DS-011-MODEL-LAYER-FEASIBILITY-NOTE.md`.  This note fixes a concrete, checkable
construction for the trumpet part, so an implementation attempt does not have to rediscover the map.

## Setting

```lean
abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev Model := ℝ × E3
def Umodel (r : ℝ → ℝ) : Set Model := {p | -2 < p.1 ∧ ‖p.2‖ < 2 * r p.1}
```
with `r` continuous on `(-2, ∞)` and strictly positive there.

## The construction

Axially use the explicit homeomorphism `φ : (-2, ∞) ≃ₜ ℝ`, `φ s = Real.log (s + 2)`, inverse
`φ⁻¹ t = Real.exp t - 2`.  In the fibre, use the standard ball-to-space radial homeomorphism
`ψ : {w // ‖w‖ < 1} ≃ₜ E3`, `ψ w = w / (1 - ‖w‖)`, inverse `ψ⁻¹ u = u / (1 + ‖u‖)` (so
`‖ψ⁻¹ u‖ = ‖u‖ / (1 + ‖u‖) < 1`).  Then

```
trumpet r hr hpos (s, v) = (Real.log (s + 2), (v / (2 * r s)) / (1 - ‖v / (2 * r s)‖))
trumpet⁻¹ (t, u)         = (Real.exp t - 2, 2 * r (Real.exp t - 2) * (u / (1 + ‖u‖)))
```

## Obligations for an actual proof

1. **Domain/codomain**: `s > -2` gives `s + 2 > 0`, so `log (s + 2)` is defined; `hpos s hs` gives
   `2 * r s > 0`, and `‖v / (2 * r s)‖ < 1` follows from `‖v‖ < 2 * r s`, so the radial factor is
   defined and `1 - ‖…‖ > 0`.
2. **Continuity** of `trumpet` and its displayed inverse: products, division by the strictly positive
   continuous `1 - ‖…‖`, `Real.continuous_log` composed with `s + 2`, `Real.continuous_exp`, and the
   norm (Lipschitz) on `E3`.
3. **Round trips**: `ψ (ψ⁻¹ u) = u` and `ψ⁻¹ (ψ w) = w` are rational identities in `‖·‖`
   (`field_simp` after `‖u‖ ≥ 0` and `1 + ‖u‖ ≠ 0`, respectively), and `φ (φ⁻¹ t) = t`,
   `φ⁻¹ (φ s) = s` follow from `Real.log_exp` and `Real.exp_log (by linarith)`.
4. **The requested lemmas**: `trumpet_preimage` reduces to `0 ≤ log (s + 2) ↔ s ≥ -1` (i.e. the
   half-space `{p | -1 ≤ p.1}` in the model coordinates), and `trumpet_zero` evaluates to
   `(0, 0)`-fibre data; both are direct evaluations once 1–3 are available.

## Status

Design only; no source, no compile, no claim.  The remaining risk is bookkeeping in step 3 (norms
and positivity side conditions), which is routine `field_simp`/`linarith` work rather than a
mathematical obstacle.

## Environment obstacle found while attempting the implementation (round 18)

A first implementation attempt (`research/git_deepseek/DS-011-slide-trumpet/TrumpetModel.lean`,
definitions only: `E3`, `Model`, `halfSpace`, `Umodel`, `axial`, `radial`, `radialInv`, `trumpetFun`,
`trumpetInv`) fails at the **import** stage, not at any proof step:

```
error: object file '…/git_codex/formal_spatial_germs/build-sset/union/Mathlib/Analysis/NormedSpace/Basic.olean'
  of module Mathlib.Analysis.NormedSpace.Basic does not exist
```

Both inherited LEAN_PATHs tried (the DS-040 compact-null-image environment and the
manifold_equivalence environment) front a **partial** Mathlib build (`build-sset/union`) that does not
contain `Mathlib.Analysis.NormedSpace.Basic` or `Mathlib.Analysis.SpecialFunctions.Log.Basic`, and no
full Mathlib olean build exists under the shared stable435 tree or the toolchain `lib/lean`.

So the trumpet implementation is **environment-blocked**: it needs `Real.log`/`Real.exp`, norms on
Euclidean space and their continuity lemmas, which require a **full Mathlib object build**.  The
definitions and the concrete map are recorded in the design note above, and the file is preserved
under the DS-011 scope; switching the contract to an environment that carries the full Mathlib build
is the prerequisite before any compile can succeed.

## Round 19: candidate overlay checked and ruled out

A partial Mathlib object overlay exists at
`deepseek-4/research/git_deepseek/DS-022-perforated-source-transfer/overlay/Mathlib` (read-only; it
does contain `Mathlib/Analysis/SpecialFunctions/Log/Basic.olean`).  Prepending it to LEAN_PATH still
fails identically at

```
error: object file '…/overlay/Mathlib/Analysis/NormedSpace/Basic.olean'
  of module Mathlib.Analysis.NormedSpace.Basic does not exist
```

so that overlay does not unblock the trumpet file either: it is missing the normed-space layer.  The
environment conclusion stands — a full Mathlib object build is the prerequisite — and no other
overlay/build containing it was found under the shared tree in the searched roots.

## Round 22: broader search for a full Mathlib build

A broader `find /Users/zeng -name Basic.olean -path "*Mathlib/Analysis/NormedSpace/Basic.olean"`
(bounded to 120 s) returned **nothing**.  Combined with rounds 18–19, this confirms that no full
Mathlib object build exists anywhere on this machine's accessible tree; the DS-011 trumpet
implementation therefore needs either a full Mathlib build to be produced (hours-scale, outside any
bounded task) or an environment that already carries one.  The definitions and the concrete map stay
preserved in `research/git_deepseek/DS-011-slide-trumpet/TrumpetModel.lean` and the design note above.
