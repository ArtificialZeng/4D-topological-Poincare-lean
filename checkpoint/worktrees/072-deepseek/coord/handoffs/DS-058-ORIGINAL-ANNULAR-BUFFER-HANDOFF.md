# DS-058 COMPLETE — original annular buffer for the next actual finite batch

**Scope**: `research/git_deepseek/DS-058-original-annular-buffer/OriginalAnnularBuffer.lean`,
namespace `DS058OriginalAnnularBuffer`, terminal `exists_original_annular_buffer`, with the packet's
`environment.json`/`compile.py` and own objects/evidence.  DS057 is frozen; its remainder belongs to
Codex in the separate scope recorded by handoff `a679b2c3`, and its existing proofs were not touched.

## Actual compiler result

```
python3 …/DS-058-original-annular-buffer/compile.py …/OriginalAnnularBuffer.lean OriginalAnnularBuffer
→ exit_code 0, source SHA256 ffb927f9d30018188a9db0c065aa3bc408631372205cb92ef1670bf91027e5e7
```
No errors, no warnings.

## Delivered

`exists_original_annular_buffer` has the exact `CrossBatchS2Contract.OriginalAnnularBufferSpec`
statement (same binders, same four `let`s, same seven conclusions):

```lean
let H : Set M := ⋃ i, old i '' ball 0 (ρ i)
let F : Set M := ⋃ i, old i '' closedBall 0 (2 * ρ i)
let O : Set M := ⋃ i, old i '' ball 0 ((1 + 2 * ρ i) / 2)
let C : Set Euclidean4 := C₀ \ χ ⁻¹' (interior (K (n + 1)) ∪ O)
IsCompact C ∧
∃ U B : Set Euclidean4,
  IsOpen U ∧ IsCompact B ∧ C ⊆ U ∧ U ⊆ B ∧ B ⊆ χ.source ∧
  χ '' B ⊆ interior (K (n + 3)) \ (K n ∪ F) ∧
  ((χ '' C₀) \ H) ⊆ D ∪ χ '' C
```

## Axiom audit

`DS058OriginalAnnularBuffer.exists_original_annular_buffer` depends on
`[propext, Classical.choice, Quot.sound]` — no sorry/admit/sorryAx, no custom axiom, no extra premise.

## Proof method

* The strict radii give `2 * ρ i < (1 + 2 * ρ i) / 2 < 1`, hence `F ⊆ O` and both closed balls used
  below lie in `(old i).source` via the supplied `closedBall 0 1 ⊆ (old i).source`.
* `O` is open by `isOpen_iUnion` and `OpenPartialHomeomorph.isOpen_image_of_subset_source`;
  `F` is compact by `isCompact_iUnion` + `IsCompact.image_of_continuousOn` applied to the *actual*
  `(old i).continuousOn` restricted to its source.
* The genuinely open set is `χ.source ∩ χ ⁻¹' (interior (K (n + 1)) ∪ O)`
  (`ContinuousOn.isOpen_inter_preimage`, never a bare preimage), and because `C₀ ⊆ χ.source` the
  specified remainder equals `C₀ \` that open set; it is compact as a closed subset of the compact
  `C₀` (`IsCompact.of_isClosed_subset` with `IsClosed.inter`/`IsOpen.isClosed_compl`).
* `C` lies in the admissible open coordinate region
  `W = χ.source ∩ χ ⁻¹' (interior (K (n + 3)) \ (K n ∪ F))`: the piece sits in `interior (K (n+3))` by
  hypothesis, avoids `K n` because `K n ⊆ interior (K (n + 1))`
  (`CompactExhaustion.subset_interior_succ`), and avoids `F` because `F ⊆ O` and it is outside
  `χ ⁻¹' (interior (K (n+1)) ∪ O)`.  `W` is open since `interior (K (n+3))` is open and `K n ∪ F` is
  closed (compact in `T2Space`).
* `exists_compact_between` is applied in the coordinate space `Euclidean4` (no re-proof of the
  compact-neighbourhood theorem) to get compact `B` with `C ⊆ interior B` and `B ⊆ W`; then
  `U := interior B` gives all the containments and `χ '' B ⊆ interior (K (n+3)) \ (K n ∪ F)`.
* Coverage `(χ '' C₀) \ H ⊆ D ∪ χ '' C`: a point of the piece outside the old holes is (i) in
  `interior (K (n+1))`, so in `K (n+1) \ H ⊆ D`; or (ii) in `O`, say in `old i '' ball 0 (β i)` with
  `β i < 1`; being outside `H` it is outside `old i '' ball 0 (ρ i)`, so its coordinate lies in
  `closedBall 0 1 \ ball 0 (ρ i)` and the point lies in the old whole shell ⊆ `D`; or (iii) in neither,
  in which case it is exactly in `χ '' C`.  This is the explicit accounting for the discarded collar.

## Consumer and boundaries

Feeds DS055 `exists_buffered_manifold_cell_selection` (`2133b71a`) with the new compact `C`, open `U`
and compact `B` together with their containments, so the next actual finite batch is placed away from
all old doubled carriers `F` and from `K n`.  No separation/local-finiteness/stationarity/global
regularity premise was inserted; nothing was rescaled or reselected.  Whole global stationarity and
all-stage local finiteness remain later obligations, and the original four-dimensional topological
Poincaré theorem remains incomplete.

## Attribution

`CompactExhaustion`, `exists_compact_between`, `ContinuousOn.isOpen_inter_preimage`,
`isOpen_interior.sdiff`, `IsCompact.image_of_continuousOn`: pinned Mathlib.
`OpenPartialHomeomorph.isOpen_image_of_subset_source`: pinned Mathlib used by DS055.
DS055 `2133b71a` supplied the environment/consumer interface.
