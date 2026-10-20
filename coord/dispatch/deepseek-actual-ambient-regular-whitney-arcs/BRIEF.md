# DS099 — ACTIVE exact ambient regular Whitney boundary consumer

Root ACTUAL dispatch2026-10-20. DS098 finished and trusted host committed `e8b72364728975fb283682380ed02adf53416e19`. It is author-compiled, NOT final accepted mathematics. Its original main `ActualRegularWhitneyBoundaryArcs-002` and all-owned `Audit-001` both exited0, one owned declaration standard3. Previous PLANNED document is preserved in Git; this dispatch activates it only after the actual prerequisite exists.

Owner DeepSeek; existing `/Users/zeng/Lean4D-worktrees/deepseek-4`, branch `agent/deepseek-4`. Write ONLY NEW `research/git_deepseek/DS-099-actual-ambient-regular-whitney-arcs/`. Preserve previous WIP and other agents. No Git/index or prior math edits.

ACTUAL delivered input:
- Module `/Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/DS-098-actual-regular-whitney-arcs/ActualRegularWhitneyBoundaryArcs.lean`.
- Terminal `Poincare4D.ActualRegularWhitneyBoundaryArcs.exists_actual_regular_parallel_whitney_boundary_arcs` (compiled exact DS098 contract).
- Official environment `/Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/DS-098-actual-regular-whitney-arcs/environment.json`.
- Its actual objects bank `/Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/DS-098-actual-regular-whitney-arcs/objects`; prepend your own new objects then this DS098 objects bank to its existing environment LEAN_PATH, retaining original Codex regular-sphere and reference banks.

Actual source SHA256: `d8565aaa669a80e6c5a4b8eaa73a3f0b85b225ac291d13dad5bffb6f3520ac6b`. Manifest and real receipt/log paths are in that same DS098 folder. Use them; no new reference census.

## Existing producer: verified actual input, not a new task

The already compiled canonical source-atlas, original normal differential and
frame APIs are inherited reference dependencies. In particular, the original
normal differential producer has already proved
`normalSlice_smooth` and `normalSlice_derivative_injective`; reuse its pinned
objects through the inherited environment. Do not reconstruct its derivative,
normal frame, Sard, finite intersections or the normal tube.

The source-arc producer is already compiled at
`9f7be77ff9b1a74ef46e7488a734234c5141f065`, with bank
`/Users/zeng/Lean4D-worktrees/codex/research/git_codex/regular_sphere_arcs_takeover/objects`.
It is a TRANSITIVE prerequisite, not a task to repeat. DS099 adds actual
ambient C-infinity smoothness and everywhere nonzero tangent velocity to the
SAME source pieces already produced by the actual DS098 consumer.

**Do not reselect a, Gamma or Delta.** Obtain them once from the delivered
DS098 theorem, preserve its transversality, both finiteness statements,
endpoints, injectivity, source smoothness/regularity and endpoint-only crossing
law, and append the ambient conclusions. No new call selecting a from DS092,
no new finite forbidden sets, and no new sphere/planar arc selection belongs
to this successor. Arbitrary smooth closed embeddings need not be immersions;
the already required `ContinuousNormalFrame` supplies the derivative
injectivity for each original second sphere through `Cf i`.

## Bounded helper with the SAME canonical source atlas

Suggested mathematical helper module: `RegularAmbientArcComposition.lean`.
Use a fresh namespace `Poincare4D.ActualAmbientRegularWhitneyBoundaryArcs`.
Open `DifferentialGeometry.Topology` and
`Poincare4D.ActualSmoothMorseNormalProducts`; `E2` and `E3` below are the
existing EuclideanSpace R (Fin 2)/(Fin 3) aliases and the unchanged canonical
`CellBoundary 3` atlas. Do not install an unrelated atlas or substitute a
charted-space instance.

```lean
theorem sphere_curve_comp_regular
    {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X]
    [IsManifold (𝓡∂ 4) ∞ X]
    (e : CellBoundary 3 → X)
    (he : ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞ e)
    (hde : ∀ u, Function.Injective
      (mfderiv 𝓘(ℝ,E2) (𝓡∂ 4) e u))
    (Γ : ℝ → CellBoundary 3)
    (hΓ : ContDiff ℝ ∞ (fun t => (Γ t : E3)))
    (hΓreg : ∀ t, deriv (fun s => (Γ s : E3)) t ≠ 0) :
    ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ (fun t => e (Γ t)) ∧
      ∀ t, mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4)
        (fun s => e (Γ s)) t (1 : ℝ) ≠ 0
```

Exact compiled APIs and proof route:

1. `ActualSmoothMorseNormalProducts.cellBoundary3_factor_smooth` in
   `SmoothNormalInverseCoordinates.lean:31` takes `a : Z → E3`,
   `ContMDiff J 𝓘(ℝ,E3) ∞ a`, and `∀z, ‖a z‖ = 1`, and proves smoothness of
   its actual `CellBoundary 3` factor in model `𝓘(ℝ,E2)`. Apply it to the
   coefficient map of Gamma, using `ContDiff.contMDiff` and `(Γ t).property`.
   This proves genuine source-manifold smoothness, rather than inferring it
   backwards from the sphere inclusion without a factor theorem.
2. `ActualSmoothMorseNormalProducts.cellBoundary3_val_smooth` is the smooth
   original inclusion into E3. If the source-manifold derivative evaluated
   at `1 : ℝ` were zero, compose it with this inclusion using `mfderiv_comp`.
   The resulting derivative of the coefficient map would vanish at 1.
   `mfderiv_eq_fderiv` and `fderiv_apply_one_eq_deriv`
   (`Mathlib/Analysis/Calculus/Deriv/Basic.lean:455`) contradict hΓreg.
3. `ContMDiff.comp`, `mfderiv_comp`,
   `ContinuousLinearMap.comp_apply`, `map_zero`, and hde then give the
   stated ambient smoothness and nonzero tangent velocity at 1. Use explicit
   intermediate types if coercion/typeclass elaboration is expensive.
4. The actual first application uses
   `NormalTubeParallelTransversality.normalSlice_smooth O T a` and
   `normalSlice_derivative_injective O T a u`
   (`ParallelSliceDifferentials.lean:60`). The second uses `hf i` and
   `(Cf i).injective_derivative`. `ContinuousNormalFrame` includes this
   derivative injectivity in its actual definition; add no immersion input.

A separate small source-regularity helper is allowed if useful, but the actual
consumer below is mandatory. A fresh local `Probe.lean` is optional ONLY for
these named imports, source factorization, chain-rule signatures and the
single derivative-at-1 bridge. No broad source/environment inventory, old
lemma rewriting, whole-project survey or repeated unchanged-library build.

## Mandatory actual original-data consumer

Suggested module: `ActualAmbientRegularWhitneyBoundaryArcs.lean` and theorem
`exists_actual_ambient_regular_parallel_whitney_boundary_arcs` in the fresh
namespace above. Retain the delivered DS098 input telescope VERBATIM. Under
the same ambient typeclass variables and local Opens instance, the intended
full interface is:

```lean
variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X]
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

theorem exists_actual_ambient_regular_parallel_whitney_boundary_arcs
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
            (fun s => f i (Δ s)) t (1 : ℝ) ≠ 0))
```

Ambient typeclass variables are EXACTLY DS098's original X with
`[TopologicalSpace X]`, `[ChartedSpace (EuclideanHalfSpace 4) X]`, and
`[IsManifold (𝓡∂ 4) ∞ X]`; open the same namespaces for the original normal
product, transversality and frame types. No globally boundaryless X, supplied
smooth arc, derivative-rank condition beyond Cf, or desired ambient
regularity certificate may be added.

This is a real consumer of the actual selected translate and original second
sphere. It is not another sphere-arc construction or an arbitrary-path-only
lemma. Endpoint-only crossings are asserted on the CLOSED unit interval,
as in DS098; do not incorrectly extend that crossing law to all real times.
Global smoothness/regularity concerns each real-parameter piece separately,
not a claim that their glued cornered loop is globally smooth at both joins.

DS095's already compiled
`Poincare4D.WhitneyBoundaryCircle.exists_embedded_circle_of_two_arcs` can later
consume the interval restrictions of THESE same pieces. If a small circle
corollary is included after the mandatory consumer passes, reuse this exact
generic theorem through `ActualWhitneyCircle`; do not redo quotient-circle
infrastructure or its injectivity case split. No circle smoothing, surface
switch, actual orientation/sign-pair supplier, nullhomotopy, locally flat or
framed disk, Whitney move, DET, cancellation or Poincare conclusion is claimed.

## Official 4.35 environment and object banks

Use pinned official executable
`/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/toolchains/lean-4.35.0-darwin_aarch64/bin/lean`.
After root supplies the actual source-bound DS098 candidate, inherit its exact
environment/banks. Prepend only your NEW DS099 objects bank and the actual
DS098 objects bank, retaining all inherited original/reference dependencies.
The PLANNED DS098 bank path is
`/Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/DS-098-actual-regular-whitney-arcs/objects`;
its existence and module availability MUST be verified from the delivered
candidate before use. This document does not assert that it is ready now.

Already compiled dependencies to retain include:

- Codex regular source-arc bank stated above (RegularSphereArcs and
  RegularPlanarArcs), plus its inherited ComplexFiniteArc bank.
- `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/normal_tube_parallel_transversality/objects`
  and the inherited canonical smooth normal-product/original-frame banks.
- Existing DS094/DS095 banks through the inherited DS098 environment; optional
  DS095 circle reuse must use its existing `ActualWhitneyCircle.olean`.

Imports should use the ACTUAL delivered DS098 module, plus the existing
`SmoothNormalInverseCoordinates` and `ParallelSliceDifferentials` modules as
needed to expose the exact APIs. Do not invent a DS098 module name before
reading its delivered source. No reference-library rebuild or environment
replacement is authorized.

## Bounded execution and trusted host handoff

Once actually dispatched, write the helper source early, compile it, then
write/compile the mandatory actual original-data consumer immediately.
Completion requires that consumer, not only the abstract bridge. Compile an
all-owned Audit covering every mathematical module and private/generated
declaration. Allow only propext, Classical.choice and Quot.sound; reject owned
axioms, sorry/admit, unsafe, partial and implementedBy. Repeat a check only
after a relevant source change, concrete compiler error or unresolved issue.

Keep successful build receipts and exact logs tied to CURRENT source hashes.
The trusted host READY_FOR_COMMIT manifest must include the actual command
argv, absolute cwd, exit_code=0, real finished_at timestamp, actual log_path
and verified log_sha256, all changed .lean hashes, exact relative files list
and next_step. Do not fabricate completion times, hashes, zero-warning claims
or source stability; record only observed values from actual commands. The
mathematical main and all-owned Audit both need real successful evidence.

A local .gitignore may exclude objects/cache and permit build logs/JSON, but
**DO NOT include .gitignore in READY_FOR_COMMIT.files**. The trusted host
manifest accepts only its allowed code/document/log suffixes. Include actual
source, document and receipt/log paths; exclude objects/cache and unrelated
files. Do not use Git, stage, commit, modify the shared index, task registry,
dispatch state or any old source. Root performs registration/claim and host
candidate acceptance after the real prerequisite and candidate exist.
