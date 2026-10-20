# DS101 — exact piecewise smooth regular Whitney-boundary circle

Prepared 2026-10-20 for root registration/dispatch. Both prerequisites below
are actual author-compiled, host-committed candidates, immediately usable for
development. This document is not itself a claim, ACK, running process, or
semantic acceptance. Root performs registration and starts the existing
released DeepSeek slot; do not independently start a second writer.

Owner: DeepSeek in `/Users/zeng/Lean4D-worktrees/deepseek-4`.
Exclusive NEW writable scope:
`research/git_deepseek/DS-101-piecewise-smooth-whitney-circle/`.
No old-source, other-agent, Git/index, registry/state, reference-library,
atlas, package or toolchain changes.

## Actual prerequisite binding and bounded duplicate check

DS100 host commit: `0aeac42f52ff9d4f1b7afef4dd26403afd558f27`.
Actual source directory:
`/Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/DS-100-actual-whitney-corners/`.
Both mathematical modules and all-owned Audit actually compiled before host
submission; receipts are recorded by its `READY_FOR_COMMIT.json`.

| Source | SHA256 |
|---|---|
| `TransverseCurveVelocities.lean` | `1e99f14a026e53affbf8f0679dcc740aed72da698cf5e6f77af8d8e6c4c0178f` |
| `ActualWhitneyCorners.lean` | `2e988b90315b6c1a7b47f7ea0d9cc833a90ba4948cebf52118577ad1f37f4fb4` |
| `Audit.lean` | `f72495b56a293fcd16bba7e6ea0a353fe93be932953f92085d1eaeded7dca694` |

DS095 actual host pin: `fabf5f041ec6699dc71cac6e14ebd89bffafa4df`.
Actual module:
`/Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/DS-095-actual-whitney-circle/ActualWhitneyCircle.lean`.
Its source SHA256 is
`5c82ba9e3c7742badaf9c2c23322c6234e20fe8d9f919bfdb0bd45180ab9bac1`.
The full SHA above is confirmed by the shared Git repository; bind it and
the actual source hash at dispatch.

The bounded check of the actual DS095, DS099 and DS100 main sources found
no existing theorem proving smoothness and nonzero velocity of the ACTUAL
circle's real lift on its two open semicircles. DS095 already proves the
topological embedded circle/exact halves/range; DS099 proves regular ambient
pieces; DS100 adds their endpoint tangent independence. The NEW obligation
is to assemble those SAME pieces into one circle and establish the local
smoothness/regularity of that circle's own real lift. Do not count another
bare embedded-circle existence theorem as completion.

## Minimal source/API context

Read only actual DS100 `ActualWhitneyCorners.lean`, its helper/Audit as needed,
and DS095 `ActualWhitneyCircle.lean`, then directly required smoothness/chain
rule signatures for a concrete compiler error. No background survey.

Suggested imports and namespace:

```lean
import ActualWhitneyCorners
import ActualWhitneyCircle

namespace Poincare4D.PiecewiseSmoothWhitneyCircle
```

Use unchanged ambient classes:

```lean
variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X]
```

Open the original namespaces for `CellBoundary 3`, `E2`, `E3`, the normal
product, normal slices, frames and transversality. In particular open
`Poincare4D.WhitneyBoundaryCircle` for the existing half parameters:

```lean
def firstHalf (s : unitInterval) : loopCircle :=
  ((s.val / 2 : ℝ) : loopCircle)

def secondHalf (s : unitInterval) : loopCircle :=
  ((1 - s.val / 2 : ℝ) : loopCircle)
```

The exact already-proved DS095 generic API is:

```lean
Poincare4D.WhitneyBoundaryCircle.exists_embedded_circle_of_two_arcs
    {X : Type} [TopologicalSpace X] [T2Space X] {x y : X}
    (γ δ : Path x y) (hγ : Function.Injective γ) (hδ : Function.Injective δ)
    (hcross : ∀ s t, γ s = δ t ↔
      (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1)) :
    ∃ e : C(loopCircle, X), IsClosedEmbedding e ∧
      (∀ s, e (firstHalf s) = γ s) ∧
      (∀ s, e (secondHalf s) = δ s) ∧
      Set.range e = Set.range γ ∪ Set.range δ
```

Mandatory reuse: restrict the given real curves `A`, `B` to unitInterval as
Paths, use endpoint equality/casts to give the same endpoints, and apply this
generic theorem. Do NOT call DS095's original-data theorem, which would choose
different old source paths. Do NOT reconstruct `pathToCircle`, prove quotient
injectivity again, or redo its `Path.trans`/quotient case split.

## Required generic helper: full exact target

Suggested module `PiecewiseSmoothCircle.lean`. The following is the precise
new task interface, not an assertion that it already compiled:

```lean
theorem exists_piecewise_smooth_embedded_circle_of_two_curves
    {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X]
    [IsManifold (𝓡∂ 4) ∞ X]
    (A B : ℝ → X)
    (hA : ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ A)
    (hB : ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ B)
    (hAinj : Function.Injective A) (hBinj : Function.Injective B)
    (hvA : ∀ t : ℝ, mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) A t (1 : ℝ) ≠ 0)
    (hvB : ∀ t : ℝ, mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) B t (1 : ℝ) ≠ 0)
    (h0 : A 0 = B 0) (h1 : A 1 = B 1)
    (hcross : ∀ s t : unitInterval, A (s : ℝ) = B (t : ℝ) ↔
      (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1)) :
    ∃ e : C(loopCircle, X), IsClosedEmbedding e ∧
      (∀ s : unitInterval, e (firstHalf s) = A (s : ℝ)) ∧
      (∀ s : unitInterval, e (secondHalf s) = B (s : ℝ)) ∧
      Set.range e =
        Set.range (fun s : unitInterval => A (s : ℝ)) ∪
        Set.range (fun s : unitInterval => B (s : ℝ)) ∧
      (∀ t ∈ Icc (0 : ℝ) (1/2), e (t : loopCircle) = A (2*t)) ∧
      (∀ t ∈ Icc (1/2 : ℝ) 1, e (t : loopCircle) = B (2-2*t)) ∧
      ContMDiffOn 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞
        (fun t : ℝ => e (t : loopCircle)) (Ioo (0 : ℝ) (1/2)) ∧
      ContMDiffOn 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞
        (fun t : ℝ => e (t : loopCircle)) (Ioo (1/2 : ℝ) 1) ∧
      (∀ t ∈ Ioo (0 : ℝ) (1/2),
        mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4)
          (fun s : ℝ => e (s : loopCircle)) t (1 : ℝ) ≠ 0) ∧
      (∀ t ∈ Ioo (1/2 : ℝ) 1,
        mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4)
          (fun s : ℝ => e (s : loopCircle)) t (1 : ℝ) ≠ 0)
```

Short proof route:

1. Form the interval restrictions as Paths. Their injectivity follows from
   `hAinj`, `hBinj` and the subtype inclusion. Match their endpoints using
   `h0`, `h1`, and use DS095's generic API, preserving that SAME returned `e`.
2. For `0≤t≤1/2`, apply its first-half law with the interval parameter `2*t`.
   For `1/2≤t≤1`, apply the second-half law with `2-2*t`. The definitions above
   and real arithmetic give exactly the two displayed closed-half formulas.
   No additional quotient-periodicity argument is needed.
3. Compose the global smooth `A`, `B` with the real affine maps `t↦2*t` and
   `t↦2-2*t`. Transfer smoothness to the real lift on each OPEN interval using
   those pointwise equalities (for example smooth-on congruence). For a point
   in either open interval, openness supplies a neighborhood on which the
   lift equals the corresponding smooth affine composition.
4. Use local equality of derivatives and `mfderiv_comp`/`mfderiv_comp_apply`.
   The affine derivative evaluated at `1` is respectively `2` and `-2`, so
   the actual velocities are nonzero scalar multiples of `hvA (2*t)` and
   `hvB (2-2*t)`. Use linearity and `smul_eq_zero`; do not assume a new desired
   regularity certificate. Handle equality of actual target points through
   the local equality API, rather than silently identifying unrelated fibers.
5. A small affine-composition or local-equality lemma in this SAME helper
   module is allowed if it reduces repetition. Inspect only the relevant
   smoothness/derivative congruence signatures on a concrete compiler error.

The real lift is exactly `fun t : ℝ => e (t : loopCircle)`. The intervals are
`Ioo 0 (1/2)` and `Ioo (1/2) 1`; do not include either corner in a smoothness or
nonzero-derivative assertion. The closed-half value formulas DO include the
endpoints, but do not imply differentiability there. No global smoothness or
global regularity of the glued circle is required or asserted.

## Mandatory SAME-object original consumer: full target

Suggested module `ActualPiecewiseSmoothWhitneyCircle.lean`, same namespace.
Retain the following DS100 input telescope unchanged and all its preceding
outputs. The only new choice is `e` made by the generic circle helper on the
already returned actual ambient pieces.

```lean
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

theorem exists_actual_piecewise_smooth_parallel_whitney_boundary_circles
    {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X]
    [IsManifold (𝓡∂ 4) ∞ X]
    {r : ℝ} (O : Opens X)
    (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel, 𝓡∂ 4⟯ O)
    {iota : Type} [Fintype iota]
    (f : iota → CellBoundary 3 → X)
    (hf : ∀ i, ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞ (f i))
    [T2Space X]
    (hEmb : ∀ i, IsClosedEmbedding (f i))
    (hr : 0 < r) (Cf : ∀ i, ContinuousNormalFrame (f i))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a : NormalBall r, ‖a.val‖ < ε ∧
      (∀ i u v (h : normalSlice O T a u = f i v),
        MeetTransverseAt (normalSlice O T a) (f i) u v h) ∧
      (∀ i, {q : CellBoundary 3 × CellBoundary 3 |
        normalSlice O T a q.1 = f i q.2}.Finite) ∧
      (∀ i, (Set.range (normalSlice O T a) ∩ Set.range (f i)).Finite) ∧
      (∀ i (p q : CellBoundary 3 × CellBoundary 3),
        normalSlice O T a p.1 = f i p.2 →
        normalSlice O T a q.1 = f i q.2 → p ≠ q →
        ∃ Γ Δ : ℝ → CellBoundary 3,
          Γ 0 = p.1 ∧ Γ 1 = q.1 ∧ Δ 0 = p.2 ∧ Δ 1 = q.2 ∧
          Function.Injective Γ ∧ Function.Injective Δ ∧
          ContDiff ℝ ∞ (fun t => (Γ t : E3)) ∧
          ContDiff ℝ ∞ (fun t => (Δ t : E3)) ∧
          (∀ t : ℝ, deriv (fun s => (Γ s : E3)) t ≠ 0) ∧
          (∀ t : ℝ, deriv (fun s => (Δ s : E3)) t ≠ 0) ∧
          (∀ s t : unitInterval,
            normalSlice O T a (Γ (s : ℝ)) = f i (Δ (t : ℝ)) ↔
              ((s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1))) ∧
          ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞
            (fun t => normalSlice O T a (Γ t)) ∧
          ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ (fun t => f i (Δ t)) ∧
          (∀ t : ℝ, mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4)
            (fun s => normalSlice O T a (Γ s)) t (1 : ℝ) ≠ 0) ∧
          (∀ t : ℝ, mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4)
            (fun s => f i (Δ s)) t (1 : ℝ) ≠ 0) ∧
          (∀ t : ℝ, t = 0 ∨ t = 1 →
            ∃ h : normalSlice O T a (Γ t) = f i (Δ t),
              LinearIndependent ℝ ![
                mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4)
                  (fun s => normalSlice O T a (Γ s)) t (1 : ℝ),
                equalTangentFiber (𝓡∂ 4) h.symm
                  (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4)
                    (fun s => f i (Δ s)) t (1 : ℝ))]) ∧
          ∃ e : C(loopCircle, X), IsClosedEmbedding e ∧
            (∀ s : unitInterval,
              e (firstHalf s) = normalSlice O T a (Γ (s : ℝ))) ∧
            (∀ s : unitInterval,
              e (secondHalf s) = f i (Δ (s : ℝ))) ∧
            Set.range e =
              Set.range (fun s : unitInterval => normalSlice O T a (Γ (s : ℝ))) ∪
              Set.range (fun s : unitInterval => f i (Δ (s : ℝ))) ∧
            (∀ t ∈ Icc (0 : ℝ) (1/2),
              e (t : loopCircle) = normalSlice O T a (Γ (2*t))) ∧
            (∀ t ∈ Icc (1/2 : ℝ) 1,
              e (t : loopCircle) = f i (Δ (2-2*t))) ∧
            ContMDiffOn 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞
              (fun t : ℝ => e (t : loopCircle)) (Ioo (0 : ℝ) (1/2)) ∧
            ContMDiffOn 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞
              (fun t : ℝ => e (t : loopCircle)) (Ioo (1/2 : ℝ) 1) ∧
            (∀ t ∈ Ioo (0 : ℝ) (1/2),
              mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4)
                (fun s : ℝ => e (s : loopCircle)) t (1 : ℝ) ≠ 0) ∧
            (∀ t ∈ Ioo (1/2 : ℝ) 1,
              mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4)
                (fun s : ℝ => e (s : loopCircle)) t (1 : ℝ) ≠ 0))
```

Apply `Poincare4D.ActualWhitneyCorners.exists_actual_corner_regular_parallel_whitney_boundary_arcs`
ONCE to obtain its actual `a`. For each original distinct meeting pair obtain
its SAME `Γ, Δ` and preserve EVERY DS100 conjunct, especially BOTH endpoint
independence conditions with the exact `equalTangentFiber ... h.symm`.

Instantiate the generic helper with
`A := fun t => normalSlice O T a (Γ t)` and `B := fun t => f i (Δ t)`.
DS100 already provides ambient smoothness and nonzero velocities. Ambient
injectivity follows by composing the retained `Γ`/`Δ` injectivity with
`normalSlice_closedEmbedding O T a` and `hEmb i`. Obtain `h0`, `h1` from the
retained source endpoint equations and the actual meeting equalities at `p`,
`q`. Use the retained closed-unit-interval crossing law unchanged. No new
normal value, sphere arc, frame, immersion, tangent-independence, circle
regularity, or desired smoothness premise may be added.

This is a real assembly on the SAME chosen original sphere pieces. It does
not assert that DS095's old existential original-data theorem happened to
select those pieces. It does not prove a globally smooth circle at the joins,
smooth corners away, or replace a framed Whitney disk with piecewise regular
boundary data. No disk, actual common-level simple connectivity, framing,
Whitney move, DET, cancellation, product or original Poincare conclusion.

## Official 4.35 environment and object banks

Pinned executable:
`/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/toolchains/lean-4.35.0-darwin_aarch64/bin/lean`.

Inherit the exact DS100 environment:
`/Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/DS-100-actual-whitney-corners/environment.json`.
Its SHA256 is
`637ff40c5fd1854ddcc668b091127a2db8cdf4073920012809ebdde450150007`.
Prepend only the NEW DS101 objects bank and the actual DS100 objects bank if
not already present; retain all inherited banks in order. The needed DS095
bank is already present in the actual DS100 environment:
`/Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/DS-095-actual-whitney-circle/objects`.
Retain it explicitly; `ActualWhitneyCircle` is imported from this existing
compiled bank, not rebuilt. Record both prerequisite pins and actual sources
in the new environment/verification. No other atlas or model is introduced.

Use this actual executable and inherited `LEAN_PATH` to compile owned modules
to the NEW `objects/<Module>.olean`, then the all-owned Audit. Record exact
argv/absolute cwd. No unchanged-reference rebuild, full-project build,
dependency census, package update or toolchain switch is requested.

## Forty-step source-to-host handoff

Keep to the generic helper, mandatory actual consumer, Audit, and evidence.
Write mathematical source EARLY, compile the helper, and then write/compile
the actual consumer immediately; a generic theorem alone is not completion.
A fresh optional `Probe.lean` is limited to the specific smoothness-on,
eventual-equality/mfderiv congruence, affine chain-rule or Path-cast API needed
by a concrete error. No survey and no quotient reconstruction. Reserve the
final 8 tool steps of the 40-step run for Audit and the valid host manifest.

Audit EVERY owned declaration in every new mathematical module, including
private/generated helpers, allowing only propext/Classical.choice/Quot.sound
and rejecting owned axioms, sorry/admit/sorryAx, unsafe, partial and
implementedBy. Reuse the DS100 all-owned method; do not repeat unchanged
dependency audits. Completion requires the actual consumer and Audit to
compile against CURRENT source.

Write REPORT.md, verification.json and READY_FOR_COMMIT.json with actual
commands/argv, absolute cwd, current .lean SHA256 before/after, source_stable,
exit_code0, observed finished_at, real log_path and verified log_sha256 for
each mathematical module and Audit, exact relative files list and next_step.
Preserve actual successful receipts/logs and both dependency pins. Do not
fabricate timestamps, log hashes, zero-warning claims, source stability,
acceptance, or hypothetical completion. If blocked, preserve exact source and
compiler error and report before exhaustion.

Keep .gitignore OUT of READY_FOR_COMMIT.files, even if a local ignore file is
used for objects/cache. Exclude objects/cache, old or dependency sources, and
unrelated files. No Git staging/commit/index, task registry, claim, dispatch
state or acceptance edit; root performs the trusted-host submission and
records acceptance separately.
