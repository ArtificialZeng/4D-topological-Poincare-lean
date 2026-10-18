# DS-010-FINITE-POINT-CELL — proposed exact contract

- **Owner:** current DeepSeek Desktop proof engineer, with independent implementation judgment; await its explicit DS010 claim.
- **Status:** PREPARED / awaiting root publication and the current Desktop owner's explicit claim. No new CLI/model task or worktree will be launched for this dispatch.
- **Existing worktree/branch:** `/Users/zeng/Lean4D-worktrees/deepseek`, `agent/deepseek`. The current Desktop resumed independently and has DS009 claim commit `3097ca70`; root synchronization handoffs are `085bc712` (root) and `1040262b` (integration). Preserve every DS009 draft; CX009/CX010 are already accepted. This task is a unique new scope, not another DS009 implementation. Do not infer that the earlier reported 256-round ceiling still blocks the Desktop (root observed 265→266). Do not change its goal, permissions or session.
- **Mathematical write scope:** `research/git_deepseek/DS-010-finite-point-cell/` only. Proposed target `FinitePointCell.lean`; logs/audit readers/development evidence remain in this same scope. If the final lease permits coordination outputs, restrict them to this task's own `coord/milestones/DS-010-FINITE-POINT-CELL/` and `coord/handoffs/DS-010-*.md`. The shared task registry, other worktrees and all old sources/caches are read-only.
- **Proof commit / handoff commit:** null (not run). **Author compile / all-owned / peer:** NOT_RUN. This file is a specification, not proof evidence or acceptance.

## Exact terminal statement

Use the existing literal Euclidean model and original topology. A permitted spelling is:

```lean
namespace DSFinitePointCell
abbrev E4 := EuclideanSpace ℝ (Fin 4)

theorem exists_precompact_open_cell_containing_finite
    {M : Type*} [MetricSpace M] [ChartedSpace E4 M] [ContractibleSpace M]
    (a : M) (S : Finset M) :
    ∃ u : E4 → M, Topology.IsOpenEmbedding u ∧
      ((S : Set M) ∪ {a}) ⊆ Set.range u ∧
      IsCompact (closure (Set.range u))
```

Prove the statement. Do not introduce a supplied cell covering S, a desired engulfer/homeomorphism, relative-Newman/connectivity certificate, arbitrary-compact engulfing premise, global chart/PL/smooth structure, homotopy-sphere or compactness of M. No extra injectivity requirement on an input family exists: S is the actual original finite subset, and a is an actual original point. No namespace/model redefinition may change the existing E4 contract.

## Concrete mathematical source and consumer

The direct geometric input is the **already proved one-dimensional cell-engulfing theorem at n=4, p=1**,
`DSCellEngulfing.exists_contractible_cell_engulfing_retaining_compact` in `DS005.lean`. It constructs a genuine H, fixes the previous compact set, engulfs the original charted finite complex and retains compact moved closure. Its code actually supplies the relative Newman input via `DifferentialGeometry.Topology.Engulfing.relative_newman_at (↑Cᶜ) 4 1 2`; the application has 1+3≤4. This is not a p=2,n=4 engulfing assertion. Exact source/object bindings and source hashes are in `INPUTS.json`.

Lashof, *Embedding Theory and the Classification of Topological Manifolds*, Aarhus 1970, printed pp307–309 (local text form-feed pages25–27), motivates the original-center problem: the points remain the original centers, and later locally flat escaping paths/tubes must be constructed. It is **not** cited as a verbatim statement of this finite-cell corollary. The exact local primary text is `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/parallel_codex/open_smoothing_source/sources/lashof_aarhus1970_pp282_355.txt`.

The immediate downstream consumer is `end_center_compression_review/{TARGET,REPORT}.md`: finitely many original exceptional centers plus an anchor must be placed in ONE relatively compact open Euclidean cell, so later bounded coordinate point moves can be extended with compact support. This task does **not** prove those configuration moves, a full center compression, arbitrary compact engulfing, a locally finite tube family, whole fixed-hole containment or S2.

## Verified source APIs and finite proof route

Initial imports should be only:

```lean
import DS005
import Nonvac
import PunctureRaySeedPrimitive
```

These are the single flat identities in the supplied frozen bank. Their transitive Mathlib imports include the ball APIs below. Do not substitute a same-named source from an older DS bank.

1. `Poincare4D.PunctureRaySeedPrimitive.exists_point_chart (p : M)` gives `∃ j : E4 → M, IsOpenEmbedding j ∧ j 0 = p`. It is constructed from `chartAt` and `OpenPartialHomeomorph.univBall`; T2 is omitted in its statement and MetricSpace M already supplies the needed Hausdorff properties elsewhere. Obtain the first u centered at the ORIGINAL anchor a; obtain j centered at each ORIGINAL new point x. No fitted chart is an input.
2. Do a real `Finset.induction` retaining the invariant `(↑s ∪ {a}) ⊆ range u`. The current protected `B = ↑s ∪ {a}` is finite and hence compact. The DS005 theorem requires precisely this compactness and old-range containment.
3. Reuse `DSInteriorGrowth.edgeComplexAt hv`, `edgeComplexAt_faces_finite hv`, `edgeComplexAt_card_le_two hv`, `left_mem_edgeComplexAt_space hv`. Choose the actual vertices 0 and `WithLp.toLp 2 (fun _ : Fin 4 => (1 : ℝ))`; inequality is witnessed by coordinate0. Thus the original new point x=j0 lies in j''K.space. Do not merely claim a zero/singleton complex is already available without its actual API.
4. Apply **the public DS005 producer** to old u, the actual new j, protected B and this actual K. Define the next full cell map as **H ∘ u**. Retain the old points using H b=b, and include the original x from `j''K.space ⊆ H''range u`. Do not replace the original finite points by their H-images or invoke only one/two-stage DS007 as if arbitrary finite induction were already proved.
5. Only after the finite induction, shrink in coordinates. The actual finite inverse image of `T=↑S ∪ {a}` under the injective u is finite. `Set.Finite.preimage` takes an `InjOn`; `Bornology.IsBounded.subset_ball_lt` gives R>0 with that finite set in ball(0,R). One may equivalently choose finitely many actual preimages and bound their norms.
6. Define q=`OpenPartialHomeomorph.univBall (0:E4) R` and final map v=u∘q. Actual APIs: `univBall_source`, `univBall_target` (requires R>0), `image_source_eq_target`, and `q.isOpenEmbedding` after proving source=univ. These prove **range q = ball(0,R)**, so all original points remain in range v.
7. The image `u '' closedBall 0 R` is compact by `isCompact_closedBall` and continuity of u, hence closed in the original metric M. It contains range v; use `closure_minimal` to put closure(range v) inside it and take the closed subset. Do **not** infer precompactness merely from u being an open embedding, nor use boundedness in M as a substitute for compactness.

A helper giving only the finite-containing (possibly non-precompact) cell is useful internally but is not the terminal task. It must be followed by the actual coordinate-ball shrink.

## Required nonempty original-point calibration

In addition to the terminal theorem, give a real compiled instance with M=E4, a=0 and S={2e₀}, where `2e₀` is the actual E4 vector with coordinate0=2 and all other coordinates0. Prove this point differs from0 and apply the theorem to obtain a cell containing **both original points** with compact closure. This is not an empty S fixture and not a supplied fitted cell. No nonidentity H assertion is required by this final existential theorem.

## Deterministic source/build inputs

Official tool: `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/toolchains/lean-4.35.0-darwin_aarch64/bin/lean`.

Single readonly bank: `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/centered_fresh_reference_gate/fresh_gate_02/objects`.

This bank is fully frozen and now **L1 accepted at integration `0e544e73f135e87b82d25130f48448df817f2b45`** (terminal fresh5 and independent fresh12/all71). See `INPUTS.json` for its exact freeze SHA and inherited reference-production disposition `06bb278bd2cff40305d0102037e7661876865b5c`. This acceptance does not relabel the original 277 strict-safety failure or claim the original global theorem. No old DS006 development prefix, newly discovered unbound native object, shared rebuild, lake update or download is authorized. If an actual missing module appears, preserve its exact diagnostic and ask the coordinator rather than spending the task on a library rebuild.

Minimal actual compile command, to execute only after the existing Desktop owner claims this unique scope:

```sh
mkdir -p /Users/zeng/Lean4D-worktrees/deepseek/research/git_deepseek/DS-010-finite-point-cell/development/objects
LEAN_PATH=/Users/zeng/Lean4D-worktrees/codex/research/git_codex/centered_fresh_reference_gate/fresh_gate_02/objects \
/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/toolchains/lean-4.35.0-darwin_aarch64/bin/lean \
-DautoImplicit=false -DmaxHeartbeats=2000000 \
--root=/Users/zeng/Lean4D-worktrees/deepseek/research/git_deepseek/DS-010-finite-point-cell \
/Users/zeng/Lean4D-worktrees/deepseek/research/git_deepseek/DS-010-finite-point-cell/FinitePointCell.lean \
-o /Users/zeng/Lean4D-worktrees/deepseek/research/git_deepseek/DS-010-finite-point-cell/development/objects/FinitePointCell.olean \
-i /Users/zeng/Lean4D-worktrees/deepseek/research/git_deepseek/DS-010-finite-point-cell/development/objects/FinitePointCell.ilean
```

Formal author audit later: a NEW empty target prefix, whole-source official compile, all target-owned stored declarations including private/generated names, only propext/Classical.choice/Quot.sound, no own axiom/sorry/unsafe/partial/implemented_by, exact real loader/source/main/native-family hashes before/after. The literal nonempty calibration must compile. Any previous reference-generation disposition stays separately attributed; do not label the entire 277-reference bank uniformly strict-safe. Compile, all-owned gate, independent review and integration are separate states.

## Bounded scope and no duplicate dispatch

**No new CLI call or worktree is currently authorized for this task.** The current Desktop owner may claim this new mathematical scope after reading root's synchronization handoff. Its existing session/goal/round setting is unchanged. The separate `CLI_PROMPT.md` is only an **unlaunched fallback**, usable after root explicitly resolves/releases Desktop ownership; its proposed budget is **600 seconds / 25 steps**, no existing session ID, no model/account/payment/permission switch or automatic retry. Read only exact source signatures, then implement; do not scan huge state/loader dumps. At an API obstacle, return the exact goal, module, command and preserved failure. After two failed substantive proof approaches, hand off the precise obstruction; routine typed elaboration fixes do not license endless retry. Stop at the budget, preserve all WIP and actual logs. No silent tree cleanup or claiming acceptance.

## Publication and updated submission facts

Published by Codex for DeepSeek Desktop claim on 2026-10-19 (+08). The exact input manifest is `research/git_codex/deepseek_finite_cell_dispatch/INPUTS.json` in integration. DS009 now has actual proof7ab4888e and handoff9135ecd3, status SUBMITTED; its original runtime block is historical. Preserve its new source and compare with already accepted CX009. No second CLI may claim DS010 while this Desktop reservation is in force.
