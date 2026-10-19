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

## Round 25: the obstruction is avoidable — a core-only model with verified imports

The missing `NormedSpace` layer is **not needed**: the trumpet construction only requires *some*
norm and the two `Real` functions, and the latter are present in the DeepSeek-4 DS-022 overlay.  A
probe compiled successfully (elaboration only; the `-o /dev/null` write failed, not the elaboration):

```
import Mathlib.Analysis.SpecialFunctions.Log.Basic   -- via overlay/Mathlib
#check Real.log           -- Real.log (x : ℝ) : ℝ
#check Real.exp           -- Real.exp (x : ℝ) : ℝ
#check abs / abs_nonneg / continuous_abs
```

So the implementable model layer is

```lean
abbrev E3 := ℝ × ℝ × ℝ                    -- plain product, core topology
abbrev Model := ℝ × E3
def norm3 (v : E3) : ℝ := |v.1| + |v.2.1| + |v.2.2|
def Umodel (r : ℝ → ℝ) : Set Model := {p | -2 < p.1 ∧ norm3 p.2 < 2 * r p.1}
```

with the same axial `s ↦ Real.log (s + 2)` and the same radial `w ↦ w / (1 - norm3 w)` (componentwise
division), inverse `u ↦ u / (1 + norm3 u)`; `norm3` is core-continuous, `norm3 ≥ 0`, and the
triangle-type bound `norm3 (u/(1+norm3 u)) < 1` is elementary.  This keeps every proof obligation of
the design note but removes the dependency on the unbuilt analysis modules, and it is topologically
the same model (the product topology with an equivalent norm).

Recorded as a design update; the actual homeomorphism proof is the next implementation step and is
not claimed here.

## Round 26: core definitions and key norm lemma compile

`research/git_deepseek/DS-011-slide-trumpet/TrumpetCore.lean` **compiles (exit 0, olean 109128 B)** in
the overlay environment, containing:

```lean
abbrev E3 := ℝ × ℝ × ℝ
abbrev Model := ℝ × E3
def axial (s : ℝ) : ℝ := Real.log (s + 2)
def norm3 (v : E3) : ℝ := |v.1| + |v.2.1| + |v.2.2|
def Umodel (r : ℝ → ℝ) : Set Model := {p | -2 < p.1 ∧ norm3 p.2 < 2 * r p.1}
def smul3 (a : ℝ) (v : E3) : E3 := (a * v.1, a * v.2.1, a * v.2.2)
def radial3 (w : E3) : E3 := smul3 (1 / (1 - norm3 w)) w
def radial3Inv (u : E3) : E3 := smul3 (1 / (1 + norm3 u)) u
theorem norm3_nonneg (v : E3) : 0 ≤ norm3 v
theorem norm3_smul3 (a : ℝ) (ha : 0 ≤ a) (v : E3) : norm3 (smul3 a v) = a * norm3 v
theorem norm3_inv_lt_one (u : E3) : norm3 (radial3Inv u) < 1
```

The three lemmas are the arithmetic core of every later obligation: nonnegativity, homogeneity for
non-negative scalars, and the strict contraction `norm3 (u / (1 + norm3 u)) < 1` that keeps the radial
inverse inside the ball.  Remaining for the trumpet proper: the two round trips
(`radial3 (radial3Inv u) = u`, `radial3Inv (radial3 w) = w` on `norm3 w < 1`), continuity of `axial`,
`radial3` and `radial3Inv`, and assembling the `Umodel r ≃ₜ Model` homeomorphism from them.

## Round 27: the radial round trips compile

`TrumpetCore.lean` now also proves, and the file still compiles (exit 0, olean 220952 B):

```lean
theorem smul3_smul3 (a b : ℝ) (v : E3) : smul3 a (smul3 b v) = smul3 (a * b) v
theorem norm3_radial3 {w : E3} (h : norm3 w < 1) :
    norm3 (radial3 w) = norm3 w / (1 - norm3 w)
theorem radial3_radial3Inv (u : E3) : radial3 (radial3Inv u) = u
theorem radial3Inv_radial3 {w : E3} (h : norm3 w < 1) : radial3Inv (radial3 w) = w
```

So the radial ball-to-space map is a genuine two-sided inverse pair on the open unit ball of
`norm3`.  Remaining for the trumpet proper: continuity of `axial`, of `radial3` and `radial3Inv`, the
axial round trips (`Real.log`/`Real.exp`), and the assembly of `Umodel r ≃ₜ Model`.

## Round 28: continuity attempt — exact diagnostics, source preserved

An attempt to append `continuous_axial`, `continuous_norm3`, `continuous_radial3` and
`continuous_radial3Inv` did not compile.  The literal errors were:

```
TrumpetCore.lean:109:34: failed to synthesize instance Add {x // x ≠ 0}
TrumpetCore.lean:113:30: typeclass instance problem is stuck: TopologicalSpace (?m.85 × ?m.85)
TrumpetCore.lean:119:27: Application type mismatch: the argument continuous_const has type
  Continuous fun x => ?m.51
```

They come from using `ContinuousOn.div`/`Continuous.div` with unannotated `continuous_const`
arguments (the implicit domain/codomain metavariables are not inferred).  Fix direction: annotate the
constants, e.g. `(continuousOn_const : ContinuousOn (fun _ : E3 => (1 : ℝ)) s)` and
`(continuous_const : Continuous (fun _ : E3 => (1 : ℝ)))`, and keep the non-vanishing proof in the
`∀ x ∈ s, _ ≠ 0` argument.  The appended block was removed again so the committed source stays the
compiling `b1f5e1fe` state; the four lemma statements and this fix direction are the next steps.

## Round 29: exact continuity API and the next fix

The annotations alone did not suffice; a targeted probe gives the pinned signatures:

```
@ContinuousOn.div : ContinuousOn f s → ContinuousOn g s → (∀ x ∈ s, g x ≠ 0) →
  ContinuousOn (f / g) s
@Continuous.div   : Continuous f → Continuous g → (∀ x, g x ≠ 0) → Continuous (f / g)
@ContinuousOn.smul : ContinuousOn f s → ContinuousOn g s → ContinuousOn (f • g) s
@Continuous.smul   : Continuous f → Continuous g → Continuous (f • g)
```

The remaining blocker is that `radial3`/`radial3Inv` are written with the **custom** `smul3`, not the
pointwise `•`, so `ContinuousOn.smul` does not apply syntactically.  Next step, in order:
1. prove `smul3_eq_smul (a) (v) : smul3 a v = a • v` (should be `rfl` on the product `ℝ × ℝ × ℝ`);
2. restate `radial3`/`radial3Inv` (or rewite them in the proofs) as `(fun w => (1/(1 - norm3 w)) • w)`,
   then apply `ContinuousOn.div`/`Continuous.div` exactly as pinned above and `.smul` with
   `continuousOn_id`/`continuous_id`.
The committed source is again the compiling `b1f5e1fe` state; the appended block was removed.

## Round 30: exact remaining errors after smul3_eq_smul

Adding `smul3_eq_smul` (which would be `rfl`) and the four continuity lemmas still fails, at the
continuity lemmas themselves, with:

```
:111:34 failed to synthesize instance Add {x // x ≠ 0}
:115:30 typeclass instance problem is stuck: TopologicalSpace (?m.85 × ?m.85)
:126:6  linarith failed to find a contradiction
```

Diagnosis: `continuous_norm3`'s projections are not type-determined on the triple product — bare
`continuous_fst` / `continuous_fst.comp continuous_snd` / `continuous_snd.comp continuous_snd` leave
the product shape as metavariables, and the downstream `linarith` inherits the broken goal.  Fix
direction: give every projection an explicit function type, e.g.

```lean
theorem continuous_norm3 : Continuous norm3 := by
  unfold norm3
  have h1 : Continuous (fun p : E3 => p.1) := continuous_fst
  have h2 : Continuous (fun p : E3 => p.2.1) := continuous_fst.comp continuous_snd
  have h3 : Continuous (fun p : E3 => p.2.2) := continuous_snd.comp continuous_snd
  exact (continuous_abs.comp h1).add ((continuous_abs.comp h2).add (continuous_abs.comp h3))
```

and only then the div/smul-based `continuous_radial3`/`continuous_radial3Inv` (with the `smul3 = (·) • (·)`
rewrite) are expected to close.  Compiling source is again the `b1f5e1fe` state.

## Round 31: continuity sub-part handed off with exact diagnostics

The explicit-typed-projection fix was applied; the two basic lemmas still fail:

```
:109:34 failed to synthesize instance Add {x // x ≠ 0}        -- in continuous_axial
:116:2  Type mismatch: Continuous.add (Continuous.comp continuous_abs h1)
          (Continuous.add (… h2) (… h3)) has type …            -- in continuous_norm3
```

Interpretation for whoever continues: (a) `Real.continuous_log` is a **`ContinuousOn`** on `Ioi 0`
in the pinned version, so `continuous_axial` must use the `ContinuousOn` composition with the
preimage `(fun s => s + 2) ⁻¹' Ioi 0 = Ioi (-2)` (or `Real.continuousAt_log` plus a pointwise
argument), not a bare `Continuous.comp`; (b) the `Continuous.add` mismatch is the same
unfold-shape issue on `norm3`, so state the goal with `show Continuous (fun p : E3 => |p.1| +
|p.2.1| + |p.2.2|)` before applying `.add`.

Compiling source remains `b1f5e1fe`.  Since this continuity sub-part has now had four attempts
(rounds 28–31), it is handed off with these diagnostics rather than retried blindly; the core
definitions and the radial round trips are proved and preserved.
