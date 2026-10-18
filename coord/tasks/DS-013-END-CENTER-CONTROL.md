# DS013 — original end-center control

READY mathematical task; not a proof or acceptance. Root owns publication and launch. Designated worktree `/Users/zeng/Lean4D-worktrees/deepseek-4`, branch `agent/deepseek-4`; this worktree was not present during this specification read, so root must prepare it before launch. Mathematical write scope ONLY `research/git_deepseek/DS-013-end-center-control/`. Do not start another agent, edit other scopes, modify shared state, or update libraries. This task is disjoint from DS012 ambient radialization, DS014 family review, and DS015 Countable-index adaptation.

## Exact original inputs and required outputs

Use E4 := EuclideanSpace ℝ (Fin 4). Let M be a compact Hausdorff topological space, let u:E4→M be an ORIGINAL open embedding, put p=u(0), P=({p}ᶜ:Set M), and P0=({0}ᶜ:Set E4). No manifold, PL, smooth, contraction, or properness hypothesis on u is needed. The original family f:ι→P is injective and `LocallyFinite (fun i => ({f i} : Set P))`. The index ι is arbitrary Type*; neither Countable nor Infinite is needed for these elementary conclusions. Include empty and finite indices.

It is permitted to define in the NEW DS013 namespace the elementary map

```lean
punctureMap (u : E4 → M) (hu : Topology.IsOpenEmbedding u) :
    P0 → ({u 0}ᶜ : Set M) :=
  fun x => ⟨u x, fun h => x.property (hu.isEmbedding.injective h)⟩
```

This is a local definition from injectivity, not a dependency on the currently developed root `PunctureClosedMargin` module. Preserve the original topology and u. The following signatures are specifications to implement and elaborate, not already verified declarations.

First prove the compact-complement statement and its finite-bad-center consequence:

```lean
{M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
(u : E4 → M) (hu : Topology.IsOpenEmbedding u)
(r : ℝ) (hr : 0 < r)
:
IsCompact {x : ({u 0}ᶜ : Set M) | (x : M) ∉ u '' Metric.ball 0 r}
```

```lean
{ι : Type*}
(f : ι → ({u 0}ᶜ : Set M))
(hinj : Function.Injective f)
(hLF : LocallyFinite (fun i => ({f i} : Set ({u 0}ᶜ : Set M))))
(r : ℝ) (hr : 0 < r)
:
{i : ι | (f i : M) ∉ u '' Metric.ball 0 r}.Finite
```

The finite-bad-center theorem may omit hinj because it is unnecessary for this conclusion; do not silently drop injectivity from the input/output of the coordinate-lifting terminal below.

Second, if ALL original centers lie in the original bounded end, construct their actual coordinates:

```lean
(R : ℝ) (hR : 0 < R)
(hinside : ∀ i, (f i : M) ∈ u '' Metric.ball 0 R)
:
∃ q : ι → P0,
  (∀ i, punctureMap u hu (q i) = f i) ∧
  Function.Injective q ∧
  LocallyFinite (fun i => ({q i} : Set P0)) ∧
  (∀ i, ‖(q i : E4)‖ < R) ∧
  (∀ ε : ℝ, 0 < ε → {i : ι | ε ≤ ‖(q i : E4)‖}.Finite)
```

Do not take q, its threshold condition, its local finiteness, a desired homeomorphism or a desired family as input. Exact pointwise equality retains the original f and its original index. This task does NOT construct the center-compressing homeomorphism, choose radial directions, construct a tube family, or prove S2.

## Source-supported proof route

1. u(ball(0,r)) is open, contains p, and its complement is a closed subset of compact M. Transfer that compact set into P by its inclusion, since it misses p; equivalently show the corresponding P-subtype is homeomorphic to the compact complement. Do not assert that every closed subset of noncompact P is compact.
2. Apply the actual `LocallyFinite.finite_nonempty_inter_compact` to the singleton family f and this actual compact subset of P. Reduce the nonempty-intersection predicate to membership. This gives the bad indices, not merely a finite image of center values.
3. Choose the UNIQUE original preimage of each fᵢ under u using hinside and hu.injective. It is nonzero because fᵢ≠p, and its norm is <R. Injectivity of f gives injectivity of q. Prove punctureMap continuous/injective directly from u. Its preimage of the singleton {fᵢ} is exactly {qᵢ}; `hLF.preimage_continuous` then gives local finiteness of q in P0. Neither u nor punctureMap is assumed proper.
4. For ε>0, the closed Euclidean annulus `{x:E4 | ε≤‖x‖ ∧ ‖x‖≤R}` is compact and misses zero. Transfer it into P0 and apply the same compact/LF theorem. The strict bound norm(qᵢ)<R places all threshold centers in that annulus. Treat ε>R without artificial assumptions; the set may simply be empty. One may alternatively map the compact annulus continuously into P and apply the original f-family local finiteness. Do not claim local finiteness in all E4 including zero.

Actual local references, read-only:

- `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/formal/.lake/packages/mathlib/Mathlib/Topology/Compactness/LocallyFinite.lean:26`: `LocallyFinite.finite_nonempty_inter_compact`.
- Same Mathlib root, `Mathlib/Topology/LocallyFinite.lean:182`: `LocallyFinite.preimage_continuous`.
- Same Mathlib root: elementary IsCompact/image/subtype, Euclidean closed-ball compactness, IsOpenEmbedding interfaces. Inspect actual imported source APIs rather than inventing theorem names.

This is an elementary compactness/local-finiteness corollary serving original-center compression and the later radial consumer. Lashof pp307–309 motivate that consumer; no claim is made that Lashof states this exact lemma. Do not add fabricated literature attribution.

## Nonvacuity

Supply a compiled two-center calibration relative to any original u as above: f₀=u((1/2)e₀), f₁=u(2e₀), in the original puncture. Prove these are nonzero/distinct via u's injectivity. With r=1, the second original center is outside the small end, so the finite-bad-center statement is not only an empty-case test; with R=3 both lie in the bounded end and the terminal produces their actual q and all conditions. Explicitly identify this as a genuine original-chart-parametric fixture, not an independently constructed compact-manifold chart. Empty/finite index behavior must remain valid. No new sphere-chart reconstruction is required.

## Deterministic tool and read-only bank

Official Lean: `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/toolchains/lean-4.35.0-darwin_aarch64/bin/lean` (4.35.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc).

Only existing bank prefix: `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/centered_fresh_reference_gate/fresh_gate_02/objects`.

Exact metadata: same fresh_gate_02 directory's `environment.json`, `fresh-source-object-pairs.json`, `inherited-source-object-pairs.json`, `native-family-bindings.json`; parent directory `FINAL_FREEZE.json` SHA `f897ab2101b1f2c43da136985982d81af26d8596ae6184c2f66a2462097aa51b`. The already published DS010 contract records this bank's L1 integration acceptance `0e544e73f135e87b82d25130f48448df817f2b45`. Its reference disposition remains `06bb278bd2cff40305d0102037e7661876865b5c`; do not relabel the inherited 277 strict-safety failure as universally strict-safe. Bind the actual native closure and its true source/object roles, not all 6376 entries by assumption.

Use only Mathlib imports plus any already accepted elementary chart interface actually necessary. NO import of root's moving `PunctureClosedMargin`, DS006 development farms, unbound live caches or other moving new modules. Minimal elementary imports should not need the disputed 277 rows; actually compare the native closure. If a required module is missing, preserve the exact diagnostic and report it rather than rebuilding a broad library. No lake updates, downloads, shared-cache edits or toolchain substitution.

## Proof submission and formal gate

Recommended module/namespace: `EndCenterControl` / `DSEndCenterControl`. Keep all new source, development snapshots, failures, logs and gate evidence in the designated DS013 scope. First freeze a stable whole source; then compile its full unchanged source into a NEW EMPTY owned target prefix with the official tool and only the frozen bank behind it. Never use an old development target as fallback. Audit EVERY target-owned stored/indexed declaration including private/generated names: only propext, Classical.choice and Quot.sound transitively; no sorry/admit/own unproved axiom, unsafe, partial or implemented_by. Include the actual two-center calibration. Record exact actual loader, source/main/native companions, tool/version, source SHA, command, diagnostics and before/after input hashes. Retain failures and reference warnings honestly. No recompile of untouched unrelated libraries.

Commit ONLY the DS013 scope on agent/deepseek-4: first a proof/evidence commit named `DS013: prove original end-center coordinate control`; then a separate handoff commit named `DS013: hand off frozen end-center control`, adding a scope-local HANDOFF.md with the actual first commit hash, exact source and FINAL hashes, prefix and remaining conditions. Do not mutate shared task registries or publish a guessed hash. Root arranges independent fresh review and integration; AUTHOR_VERIFIED is not PEER_VERIFIED or ACCEPTED. At a real blocker, preserve the exact source line, goal, command and failure; do not replace the target by a conditional wrapper or a finite-only theorem.

## Shared execution and acceptance contract

The full goal remains unconditional Freedman topological 4D Poincare, not smooth Poincare. This scoped task does not complete that theorem. No sorry/admit/sorryAx/custom unproved mathematical axiom, unsafe/partial/implemented_by shortcuts or weakened output. All original centers and literal chart definitions must be preserved.

Do not write into another worktree, shared task state, reference source or cached bank. No agents or recursive model calls, downloads, credentials changes, public push, reset/clean/history replacement. Own-worktree temporary build output may be under the assigned scope or own .lake; commit only scoped source/evidence and scope-local HANDOFF.md. Work is bounded to 20 minutes / 40 steps / 80,000 output tokens, with no automatic retry. Preserve meaningful partial proofs and exact remaining goals on a bound; a runtime limit is not a mathematical refutation. Existing Desktop tasks remain independently owned.

Official tool is /Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/toolchains/lean-4.35.0-darwin_aarch64/bin/lean (4.35.0, executable SHA d1d9c26a539f54fe839d2aa7760bf1ac1dd76a30b26e2c9684bebf2900038fcf). The actual immutable compiler/source/native closure must be recorded. Freeze and compile complete new sources into EMPTY own target prefixes, with only frozen accepted old prefixes behind them; inspect the actual loader. Audit every new owned stored/indexed declaration, including private/generated names, for standard-three transitive axioms and strict safe flags. Do not call a development compile independent acceptance. Reuse the repo tools/lean_check.py with an explicit scope-owned environment JSON where useful; retain its actual warnings and provenance limitations, and do not substitute its PASS label for missing evidence. For richer source/native manifests see the frozen author/peer gate scripts referenced by the task. Root supplies independent review and actual integration after handoff; do not self-mark MERGED.

Use explicit local commit identity DeepSeek proof engineer <deepseek@local.invalid>. First commit the scoped result/evidence, then a separate handoff commit recording the actual first SHA, exact theorem scope, source hashes, compile/axiom outcomes and open obligations. No guessed SHAs or git add -A. A reviewer commits its review rather than claiming authorship of copied input proofs.
