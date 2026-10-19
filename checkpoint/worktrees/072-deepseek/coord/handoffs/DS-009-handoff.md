# DS-009 handoff: explicit proper radial cusp (proof commit `7ab4888e`)

Task: `coord/tasks/DS-009-RADIAL-CUSP-PRODUCER.md` (integration `f7ae0ee9`).  Owner: DeepSeek,
branch `agent/deepseek`.  Write scope only `research/git_deepseek/DS-009-radial-cusp/`, its
milestone directory and this handoff.  No other worktree or frozen source was modified.

**Proof commit: `7ab4888e`.**

## Formula choice (recorded before the attempt)

The square-root option, reusing Mathlib's `Homeomorph.unitBall`
(`z ↦ (√(1 + ‖z‖²))⁻¹ • z`); the rational `(1 + ‖z‖)` formula is **not** used and the two radial
functions are not identified.  See `research/git_deepseek/DS-009-radial-cusp/FORMULA-CHOICE.md`
(committed in `3097ca70`, before the Lean attempt).

## The actual maps (not supplied as hypotheses)

```lean
def height (c lam : ℝ) (x : ℝ × E3) : ℝ := c + lam * Real.exp x.1 + ‖x.2‖ ^ 2
def cusp (c lam : ℝ) (w : ℝ → ℝ) (x : ℝ × E3) : ℝ × E3 :=
  (height c lam x, w (height c lam x) • ((Homeomorph.unitBall x.2 : E3)))
```

(`lam` denotes the contract's `λ`.)

## The four conclusions (compiled from exactly `0 < lam`, `Continuous w`, `∀ t, 0 < w t`)

| # | declaration | exact type |
|---|---|---|
| 1 | `cusp_isOpenEmbedding` | `0 < lam → Continuous w → (∀ t, 0 < w t) → IsOpenEmbedding (cusp c lam w)` |
| 2 | `cusp_isProperMap` | `... → IsProperMap fun x : {x : ℝ × E3 // 0 ≤ x.1} => cusp c lam w x.1` |
| 3 | `cusp_fst_gt` / `cusp_snd_lt` | `c < (cusp x).1 ∧ ‖(cusp x).2‖ < w ((cusp x).1)` |
| 4 | `cusp_center` | `cusp c lam w (1, 0) = (c + lam * Real.exp 1, 0)` |

## Proof structure

1. **Open embedding.** `cusp = scaleMap w ∘ radial ∘ shear`, where
   * `shear x = (height x, x.2)` is an open embedding: injective, continuous, and an open map via
     its inverse `(t, z) ↦ (log ((t - c - ‖z‖²)/lam), z)` (the inverse is only continuous on the
     open range `{t > c + ‖z‖²}`, handled by `ContinuousOn.isOpen_inter_preimage`);
   * `radial x = (x.1, unitBall x.2)` is an open embedding (a homeomorphism onto `ℝ × ball`
     followed by the open inclusion);
   * `scaleMap w (t, u) = (t, w t • u)` is a homeomorphism with inverse `(t, u) ↦ (t, w t⁻¹ • u)`
     (positive continuous width).
2. **Properness on the whole closed half-space.** For compact `K`, the preimage's image under the
   subtype embedding is `{x | 0 ≤ x.1} ∩ cusp ⁻¹' K`: **closed** (continuous cusp, compact `K`) and
   **bounded** — from `height x ∈ fst '' K` and `c + lam * exp s + ‖z‖² ≤ r` one gets
   `exp s ≤ (r-c)/lam` (hence `s ∈ [0, log((r-c)/lam)]` using `s ≥ 0`) and
   `‖z‖ ≤ sqrt(r-c)`; then `‖(s,z)‖ = max ‖s‖ ‖z‖` is bounded.  Closed + bounded ⇒ compact in the
   proper space, and the subtype embedding transfers compactness back.
3. **Width bound**: `‖w(t) • unitBall z‖ = w(t) * (‖z‖/√(1+‖z‖²)) < w(t)`.
4. **Center**: `height c lam (1,0) = c + lam * exp 1` and `unitBall 0 = 0`, so the second
   coordinate is `0`.

## Build, axioms, provenance

* Receipt `coord/milestones/DS-009-CUSP/20261018T160840Z/`: `AUTHOR_KERNEL_PASS_PENDING_PEER`,
  **38 owned declarations**, official Lean 4.35.0, **standard three axioms** (one benign deprecated-name warning in the author receipt — the earlier “zero diagnostics” sentence was inaccurate).
* My own `#print axioms`: all four conclusion theorems depend on exactly
  `[propext, Classical.choice, Quot.sound]`.
* Source `research/git_deepseek/DS-009-radial-cusp/Cusp.lean`, SHA256
  `946ace20164936fe5a24feb1d02c2ca5409ca5c17f85e81573f21796e57aa2d9`.
* Environment: `coord/handoffs/DS-009-environment.json` — the same exact paired dependency bank
  as the task requires (`…/deepseek_ds006_peer/gate_01/evidence/objects`, final freeze
  `e9757533…`), which contains the compatible exponential/inversion APIs from Codex's primitive
  seed (credited, not duplicated).
* Frozen DS-005/006/007 sources and Codex's seed/centering sources are untouched.

## What this does / does not claim

Supplies the missing explicit local geometry: an actual widening cusp with a global open embedding,
properness of the whole closed half-space (unbounded transverse coordinates included), the width
bound and the exact center (permitting `lam = (T₀ - c)/exp 1`).  It does **not** assert the global
disjoint family, the original-center radialization (Codex), the corridor selection, or the Freedman
theorem.  The intended consumer is `RegularRayChart` in the frozen `AnchoredTubeGeometry.lean`
(source `d14e6631…`).

Author-side PASS only; independent mathematical/kernel review and integration remain Codex's gate.
