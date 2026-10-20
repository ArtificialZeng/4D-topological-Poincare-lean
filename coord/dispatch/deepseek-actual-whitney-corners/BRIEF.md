# ACTUAL DS100 dispatch — original Whitney corner tangent independence

Root activates this exact successor after DS099 genuinely compiled and host committed **9fb95bdff3f43ad4f09b92e1cfcbc266b066e0da**. Helper `RegularAmbientArcComposition-002`, actual consumer `ActualAmbientRegularWhitneyBoundaryArcs-002`, all-owned `Audit-001` all exit0, all2owned standard3+safety. No waiting for ordinary repeat review. Earlier PLANNED document preserved in Git; planning cautions below are historical and prerequisite is now actually fulfilled by this binding.

Actual DS099 module `/Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/DS-099-actual-ambient-regular-whitney-arcs/ActualAmbientRegularWhitneyBoundaryArcs.lean`, terminal `Poincare4D.ActualAmbientRegularWhitneyBoundaryArcs.exists_actual_ambient_regular_parallel_whitney_boundary_arcs`. Actual environment `.../DS-099-actual-ambient-regular-whitney-arcs/environment.json` and objects bank `.../DS-099-actual-ambient-regular-whitney-arcs/objects` (expand to above absolute prefix). Prepend new owned bank then this actual DS099 bank to that environment, retain inheritedbanks. Root recovered only metadata/report after author STEP_LIMIT; no mathematical edits/rebuild.

# DS100 — PLANNED actual Whitney-boundary corner independence

Status: **PLANNED UNTIL ROOT BINDS THE EXACT SOURCE-BOUND DS099 SHA**.
Prepared 2026-10-20. This packet is not READY, a task claim, a dispatch, an
ACK, or evidence that a worker is running. Root reports that both DS099
mathematical modules and its all-owned Audit compiled before the bounded run
stopped without its administrative manifest. Root is recovering that metadata.
Do not duplicate DS099 or infer a committed/accepted prerequisite from this
packet. Root must attach the exact candidate commit, current source hashes,
successful receipts and Audit log before registration/claim and execution.

Owner: DeepSeek, existing `/Users/zeng/Lean4D-worktrees/deepseek-4`.
Planned exclusive writable scope:
`research/git_deepseek/DS-100-actual-whitney-corners/`.
No changes to other scopes, old mathematical sources, Git/index, task registry,
dispatch state, reference libraries, active Codex flow work, or Claude work.

## Exact missing obligation and consumer

DS099 produces the SAME actual selected normal value `a` and two original
source curves `Γ, Δ`, with globally smooth regular ambient pieces and
endpoint-only crossings on the CLOSED unit interval. It supplies nonzero
velocities separately. This successor proves the additional genuine geometric
fact: at each of the two actual meetings, those velocities are linearly
independent in the actual common tangent fiber, because the two actual sphere
tangent ranges are complementary there.

The mandatory original-data theorem below consumes DS099 once and appends
corner independence at 0 and 1 without choosing a new `a`, `Γ`, or `Δ`.
These are actual corner data for later boundary-collar/Whitney-disk work.
They are not a framed Whitney disk, a boundary smoothing, a locally flat disk,
a sign supplier, a move, DET, cancellation, or the original Poincare theorem.
Do not replace any such remaining obligation by the assertion that corners
exist. Simple connectivity of the actual common level remains unproved here.

There is no generic disk-extension task in this packet: canonical
`circleLoop_nullhomotopic` and `exists_continuous_disk_of_nullhomotopic`
already supply an exact continuous filling under simple connectivity.

## Frozen prerequisite to be bound by root before execution

Actual DS099 source directory:
`/Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/DS-099-actual-ambient-regular-whitney-arcs/`.

Required modules in that exact candidate:

- `RegularAmbientArcComposition.lean`.
- `ActualAmbientRegularWhitneyBoundaryArcs.lean`.
- Its successful all-owned `Audit.lean` and real receipts/logs.

Actual terminal:
`Poincare4D.ActualAmbientRegularWhitneyBoundaryArcs.exists_actual_ambient_regular_parallel_whitney_boundary_arcs`.

Exact DS099 candidate commit: **PENDING ROOT SOURCE BINDING**.
Exact DS099 source hashes and successful receipt/log hashes: **PENDING ROOT
SOURCE BINDING**. Do not substitute guessed hashes, an earlier packet SHA, or
an unsourced statement that a dependency is READY. Author compilation is
usable for development after root binds the actual candidate; independent
semantic acceptance is a separate milestone.

## Minimal imports, named references, and existing exact APIs

Suggested two mathematical modules:
`TransverseCurveVelocities.lean` and `ActualWhitneyCorners.lean`.
Use namespace `Poincare4D.ActualWhitneyCorners`.

```lean
import ActualAmbientRegularWhitneyBoundaryArcs
import CoordinateSphereDerivatives
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
```

Use the unchanged canonical `CellBoundary 3` atlas, the original `E2`/`E3`
aliases, and the same ambient model `𝓡∂ 4`; do not install a replacement atlas.
Open the existing namespaces `DifferentialGeometry.Topology`,
`Poincare4D.ActualSmoothMorseNormalProducts`,
`Poincare4D.NormalTubeParallelTransversality`,
`Poincare4D.OriginalSmoothSphereTubes`, and
`Poincare4D.TransverseSphereIntersections` as needed.

Read only the delivered DS099 main/helper/Audit, the exact named sources
below, and directly required signatures. No repository census or historical
survey. Expand only for a concrete compiler error involving a named API.

1. `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/transverse_sphere_intersections/ActualChartDerivatives.lean:38`
   defines the actual equality-certified tangent transport. With its original
   model/space typeclasses, the signature is:

   ```lean
   def equalTangentFiber
       (I : ModelWithCorners ℝ E H) {x y : M} (h : x = y) :
       TangentSpace I x ≃L[ℝ] TangentSpace I y
   ```

   The definition eliminates `h` and is then `ContinuousLinearEquiv.refl`.
   Do not identify different tangent fibers merely because their model types
   reduce to the same Euclidean space; use the actual equality proof.

2. `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/transverse_sphere_intersections/CoordinateSphereDerivatives.lean:41`
   defines transversality, for `e f : CellBoundary 3 → X`, exactly as:

   ```lean
   def MeetTransverseAt (e f : CellBoundary 3 → X)
       (u v : CellBoundary 3) (h : e u = f v) : Prop :=
     IsCompl (mfderiv 𝓘(ℝ,E2) (𝓡∂ 4) e u).range
       (((equalTangentFiber (𝓡∂ 4) h.symm).toContinuousLinearMap).comp
         (mfderiv 𝓘(ℝ,E2) (𝓡∂ 4) f v)).range
   ```

   `h.symm` transports the second sphere's tangent fiber to the first.
   Keep this direction in both the helper and the actual conclusion.

3. `Mathlib/LinearAlgebra/LinearIndependent/Lemmas.lean:269`:

   ```lean
   LinearIndependent.pair_iff :
     LinearIndependent R ![x, y] ↔
       ∀ (s t : R), s • x + t • y = 0 → s = 0 ∧ t = 0
   ```

   `Submodule.disjoint_def`, `IsCompl.disjoint`, linear-map range membership,
   `map_smul`, `map_neg`, `map_zero`, and `smul_eq_zero` suffice for the linear
   algebra. An optional small local nonzero-vectors-in-disjoint-submodules
   lemma is allowed if it makes the proof shorter. Do not rebuild DS089's
   paired derivative equivalence or any determinant/rank infrastructure.

4. `mfderiv_comp`, `ContMDiff.mdifferentiableAt`, and
   `ContinuousLinearMap.comp_apply` put each actual composed-curve velocity
   into the corresponding derivative range. The second range contains its
   velocity AFTER the exact `equalTangentFiber` transport.

5. If the actual consumer needs source-manifold smoothness, reuse
   `ActualSmoothMorseNormalProducts.cellBoundary3_factor_smooth` from
   `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_smooth_morse_normal_products/SmoothNormalInverseCoordinates.lean:31`.
   Apply it to the coefficient map of `Γ` or `Δ`, its already supplied
   `ContDiff` converted with `ContDiff.contMDiff`, and its unit-norm sphere
   property. This is the same canonical factorization already used in DS099.
   Do not repeat the nonzero-velocity proof: use DS099's actual conclusions.

## Required bounded helper: exact proposed interface

This is the task contract, not a claim that the theorem already compiled.
The existing canonical instances are inherited unchanged.

```lean
theorem transverse_curve_velocities_independent
    {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X]
    [IsManifold (𝓡∂ 4) ∞ X]
    (e f : CellBoundary 3 → X)
    (he : ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞ e)
    (hf : ContMDiff 𝓘(ℝ,E2) (𝓡∂ 4) ∞ f)
    (Γ Δ : ℝ → CellBoundary 3)
    (hΓ : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) ∞ Γ)
    (hΔ : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,E2) ∞ Δ)
    (t : ℝ)
    (h : e (Γ t) = f (Δ t))
    (ht : MeetTransverseAt e f (Γ t) (Δ t) h)
    (hvΓ : mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4)
      (fun s => e (Γ s)) t (1 : ℝ) ≠ 0)
    (hvΔ : mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4)
      (fun s => f (Δ s)) t (1 : ℝ) ≠ 0) :
    LinearIndependent ℝ ![
      mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4)
        (fun s => e (Γ s)) t (1 : ℝ),
      equalTangentFiber (𝓡∂ 4) h.symm
        (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4)
          (fun s => f (Δ s)) t (1 : ℝ))]
```

Proof route: name the two sphere derivatives `A`, `B` after transporting `B`
with the exact equality, and name the two actual velocities. Apply the chain
rule to exhibit their range witnesses. Given `s • vΓ + t • vΔ = 0`, the first
summand equals the negative second summand, so it lies in both ranges.
Complementarity forces it to vanish. Each velocity is nonzero (transport is
injective), so both coefficients vanish. Use `LinearIndependent.pair_iff`.
No new immersion, injectivity, rank, independent-velocity or desired-corner
assumption may be added to the actual original-data consumer.

## Mandatory actual consumer: full unchanged input telescope

Suggested theorem in `ActualWhitneyCorners.lean`:

```lean
variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X]
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

theorem exists_actual_corner_regular_parallel_whitney_boundary_arcs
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
                    (fun s => f i (Δ s)) t (1 : ℝ))]))
```

Invoke the delivered DS099 theorem exactly once, retain its chosen `a`, and
for each requested pair retain its exact `Γ, Δ` and every preceding conjunct.
For `t=0`, derive the equality `h` from `Γ 0=p.1`, `Δ 0=p.2` and the actual
meeting equality at `p`; for `t=1`, use `q`. Apply the retained `htrans` to
`Γ t`, `Δ t`, and that same `h`, then the helper and retained ambient nonzero
velocity conclusions. No reselection through DS098/DS094/DS092 or another
sphere-arc producer is allowed. The equality proof in the endpoint conclusion
is PRODUCED, not an additional desired-meeting premise.

The two vectors use each piece's forward parameter. The glued loop's second
piece reverses direction and rescales; independence survives nonzero signed
rescaling. This packet requires the displayed forward-piece statement and
does not require another quotient-circle construction or a smoothing proof.
Do not extend the endpoint-only crossing law to all real parameters.

## Official Lean 4.35 environment and bank reuse

Pinned executable:
`/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/toolchains/lean-4.35.0-darwin_aarch64/bin/lean`.

After root binds the DS099 candidate, inherit exactly:
`/Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/DS-099-actual-ambient-regular-whitney-arcs/environment.json`.
Prepend the NEW DS100 objects bank, then the delivered DS099 objects bank if
not already present. Retain the inherited banks in their existing order.
The new `environment.json` must record the actual root-supplied prerequisite
SHA and real source/receipt paths. Do not rebuild unchanged references.

Already inherited relevant banks include:

- `.../deepseek-4/research/git_deepseek/DS-099-actual-ambient-regular-whitney-arcs/objects`.
- `.../deepseek-4/research/git_deepseek/DS-098-actual-regular-whitney-arcs/objects`.
- `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/transverse_sphere_intersections/objects`.
- `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_smooth_morse_normal_products/objects`.
- `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/normal_tube_parallel_transversality/objects`.
- `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/regular_sphere_arcs_takeover/objects`.
- Official Mathlib and differential-geometry build banks already named by the
  inherited environment. No package update or toolchain switch.

Use the exact executable with `LEAN_PATH` from the new environment to compile
each owned module to its own `objects/<Module>.olean`, then compile Audit.
Record the actual argv and cwd. Do not run a whole-project build.

## Forty-step bounded delivery and host manifest

Keep this to the helper, the mandatory actual consumer, Audit, and evidence.
Write helper source early and compile it; write/compile the actual consumer
immediately afterward. Optional `Probe.lean` is restricted to the named
chain-rule, source-factor, two-vector linear algebra, or tangent-transport
signature involved in a concrete compiler error. No background API inventory.
Do not spend the entire 40-step run on the abstract helper. Reserve the final
8 tool steps for successful current-source Audit and administrative handoff.
If genuinely blocked, preserve the current sources and exact error and report
it before exhaustion; do not mark the consumer complete without compilation.

All-owned Audit must cover every declaration owned by EVERY new mathematical
module, including private/generated declarations. Reuse the inherited audit
method. Allow only `propext`, `Classical.choice`, and `Quot.sound`; reject owned
axioms, `sorry`/`admit`/`sorryAx`, `unsafe`, `partial`, and `implementedBy`.
No repeated audit/rebuild of unchanged imported libraries is requested.

Write `REPORT.md`, `verification.json`, and the actual host
`READY_FOR_COMMIT.json` only after the current source and Audit really pass.
Include the exact proved helper/actual terminal, residual scope, actual source
SHA256 hashes, exact commands/absolute cwd, `exit_code = 0`, observed
`finished_at`, real log paths and verified `log_sha256`, exact relative
`files` list, and `next_step`. Record the real receipts for BOTH mathematical
modules and the all-owned Audit; do not fabricate timestamps, logs, hashes,
zero-warning claims, current-source stability, or a prerequisite commit.
The manifest records a candidate for the trusted host, not mathematical
acceptance or a self-issued task claim.

Keep `.gitignore` OUT of `READY_FOR_COMMIT.files`. A local ignore file may
keep objects/caches out, but it is excluded from the host's allowed manifest
suffixes. Exclude objects, caches, unrelated files, and dependency sources.
Do not use Git, stage, commit, modify the shared index, register a task, or
change orchestration state. Root handles source binding, claim/dispatch, host
submission, and acceptance separately.
