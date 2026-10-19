# Cross-batch S2: one finite annular-buffer producer

Status: **SPECIFICATION ONLY — NOT A PROVED THEOREM.** The exact proposition in `TypeSmoke.lean` has been elaborated by official Lean 4.35.0. No new axiom, `sorry`, proof of the proposition, partial globalizer, or mathematical source modification is included. This is a bounded successor contract, not an S2 acceptance record.

## Exact next target

Prove the single proposition `CrossBatchS2Contract.OriginalAnnularBufferSpec` under the theorem name `exists_original_annular_buffer` in an independently assigned proof scope. The type-checked specification is the authoritative signature. It uses the **supplied original** old chart family and radii, a compact chart piece, an actual compact exhaustion, and prior-stage coverage facts. It does not pick replacement holes.

For a finite old family `old i : OpenPartialHomeomorph Euclidean4 M` and `0 < ρ i < 1/2`, let

* `H = ⋃ i, old i '' ball 0 (ρ i)` — the original open holes;
* `F = ⋃ i, old i '' closedBall 0 (2*ρ i)` — their original doubled closed carriers;
* `β i = (1 + 2*ρ i)/2`, so `2*ρ i < β i < 1`;
* `O = ⋃ i, old i '' ball 0 (β i)` — an open buffer around the doubled carriers.

For one new chart `χ`, its compact coordinate piece `C₀ ⊆ χ.source`, and `χ '' C₀ ⊆ interior (K (n+3))`, use the **specified** compact remainder

`C = C₀ \ χ ⁻¹' (interior (K (n+1)) ∪ O)`.

The output must prove `IsCompact C` and construct `U,B` with

```
IsOpen U ∧ IsCompact B ∧ C ⊆ U ∧ U ⊆ B ∧ B ⊆ χ.source ∧
χ '' B ⊆ interior (K (n+3)) \ (K n ∪ F) ∧
((χ '' C₀) \ H) ⊆ D ∪ χ '' C
```

Only two prior coverage facts are assumed:

1. `K (n+1) \ H ⊆ D`;
2. `∀ i, old i '' (closedBall 0 1 \ ball 0 (ρ i)) ⊆ D`.

These are **inductive inputs that the actual previous stages must supply**. The first is not asserted to follow merely from a formal seed. The second is the whole old shell already attached around each old hole. The additional elementary source condition is `closedBall 0 1 ⊆ (old i).source`. No new-stage separation, local finiteness, stationarity, global regular map or desired covering conclusion is assumed.

## Why this is feasible and why the buffers matter

The strict radius inequalities imply `F ⊆ O`, with `O` open and `F` compact/closed. Finiteness is essential to the compact/closed-union argument here. The chart is only continuous **on its source**: use `χ.continuousOn` restricted to `C₀`, not a fictitious global continuity premise. Do not claim that the bare set `χ ⁻¹' (interior (K (n+1)) ∪ O)` is globally open. First prove `χ.source ∩ χ ⁻¹' (interior (K (n+1)) ∪ O)` open using `ContinuousOn.isOpen_inter_preimage`; then use `C₀ ⊆ χ.source` to rewrite the specified remainder as `C₀ \ (χ.source ∩ χ ⁻¹' (interior (K (n+1)) ∪ O))`. A compact set minus this genuinely open set is compact.

Every point of `χ '' C` avoids `F` and avoids `K n` because `K n ⊆ interior (K (n+1))`. It belongs to `interior (K (n+3))` by the input compact-piece containment. Therefore it lies in the open admissible region

`χ.source ∩ χ ⁻¹' (interior (K (n+3)) \ (K n ∪ F))`.

Apply the existing Mathlib `exists_compact_between` to this compact `C` and open coordinate region. Take `U = interior B`. **Do not reprove the general compact-neighborhood theorem.**

For coverage, take a point of `χ '' C₀` outside the original holes. If it lies in `interior (K (n+1))`, prior-core coverage puts it in `D`. If it lies in an old `β`-ball, its original chart coordinate has norm below `β<1` and it is outside that original `ρ`-hole, hence belongs to the old whole shell and therefore to `D`. Otherwise it belongs to `χ '' C`. This accounts explicitly for the collar discarded around the old doubled carriers.

Deleting only old closed doubled balls would not by itself preserve compactness of the new remainder. Deleting a neighborhood without accounting for its shell would lose coverage. Both issues are resolved by the fixed intermediate radii and the actual prior shell invariant.

## Immediate real consumer

DS055, proof `2133b71a`,
`/Users/zeng/Lean4D-worktrees/deepseek/research/git_deepseek/DS-055-buffered-manifold-selection/BufferedManifoldSelection.lean`,
`DS055BufferedManifoldSelection.exists_buffered_manifold_cell_selection`, takes exactly the new compact `C`, open `U`, compact `B`, and their containment statements. Its other inputs are the current original closed carrier `D`, open regular neighborhood `VM`, and `D ⊆ VM`.

It returns actual finite derived cells contained in `χ.source ∩ B`. Thus their **whole images**, and the new doubled-hole carriers subsequently contained in those images by DS056 (`28c35827bafda2793b1ea4ad7f6fe1890f5694d9`), avoid all prior doubled carriers `F` and `K n`. This is genuine cross-batch separation, proved by placement; it is not an extra premise of the new buffer contract. Within-batch separation remains the already proved DS056 geometry. The original hole sets are never rescaled into different sets: DS056's normalization is used only through its exact image equalities.

The source-level consumer check was restricted to DS055, the prior `global_s2_consumer_map`, the actual partial-globalizer signature, and the relevant Mathlib compact-neighborhood/exhaustion APIs. No exact existing annular-buffer theorem was identified in that bounded scope; this is not an exhaustive full-repository nonexistence claim.

## Existing APIs to reuse

* Pinned Mathlib `Topology/Compactness/LocallyCompact.lean`, `exists_compact_between`: compact `C ⊆ V` with `V` open in a locally compact space gives compact `B`, `C ⊆ interior B`, `B ⊆ V`.
* Pinned Mathlib `Topology/Compactness/SigmaCompact.lean`, `CompactExhaustion.subset_interior_succ`, `subset_interior`, `exists_superset_of_isCompact`, `exists_mem_nhds`.
* `ContinuousOn.isOpen_inter_preimage` is already used by DS055 to pull an open manifold region back through the chart source. Analogous relative closed-preimage/compactness tools are available there; no globally continuous extension of `χ` is needed.
* `research/git_codex/partial_stage_globalization/PartialStageGlobalization.lean`: `LashofSpatialPasting.exists_partial_limit_of_locally_finite_changes` and `exists_partial_limit_of_protected_exhaustion` are existing **downstream** consumers, not producers of the required stages.

The root source motivation remains the Lashof chartwise countable construction recorded in `global_s2_consumer_map/REPORT.md` and the local Lashof Aarhus text, pp.304–306 (locally finite coordinate neighborhoods and preservation outside the current chart). The particular `β` formula is an elementary buffer construction for the present exact original-hole interface; it is not claimed to be a verbatim theorem of Lashof.

## What remains after this finite lemma

A single chart is not assumed to cover a general compact exhaustion band. The stage construction must select an actual **finite chart cover** and iterate this operation, maintaining previous shells and coverage as new holes are added. Choosing the source compact pieces and fitting them inside `interior K(n+3)` is an actual finite-cover construction, not an output of this contract.

Finitely many carriers at stage `n`, all outside `K n`, can support the later all-stage local-finiteness proof using neighborhoods inside exhaustion cores. That proof and the correct dependent indexing must still be supplied. No finite-family local-finiteness statement here is substituted for the all-stage condition.

Most importantly, geometry alone does not supply the partial-globalizer's map conditions. Existing finite adjoining gives representative agreement on a neighborhood of a protected closed carrier. Shrinking that neighborhood repeatedly does not by itself give one open neighborhood preserved at every later stage. The stage producer must provide actual domain persistence and exact value equality outside its locally finite changes, or an equivalent direct local-stationarity witness. This contract deliberately does not assume or claim those conditions. It also does not construct the final puncture open immersion, smoothing, DET or Freedman theorem.

## Reproduction and scope

Run only the specification type check:

```
python3 /Users/zeng/Lean4D-worktrees/codex/research/git_codex/cross_batch_s2_contract/compile.py /Users/zeng/Lean4D-worktrees/codex/research/git_codex/cross_batch_s2_contract/TypeSmoke.lean TypeSmoke
```

The prepared environment reuses the DS057 packet's read-only dependency banks, prepending only this scope's own objects. It imports no DS057 mathematical module. No dependency rebuild was performed. The receipt records official Lean 4.35.0, exit 0, 3.22 seconds, no warnings/errors, and source SHA-256 `8f014671f6528939f279218f3b427c47039a86fc35a0af9c1d9125275da23694`.

`#print axioms OriginalAnnularBufferSpec` reports the standard three axioms for the **definition of the proposition**; this is explicitly not an axiom audit of a proof of that proposition. The proposed theorem remains unproved. No task state, another author's source, GUI session, or mathematical acceptance status was changed.
