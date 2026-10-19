# DS-070 COMPLETE — compact collapse properness and the actual levelwise quotient

**Scope**: `research/git_deepseek/DS-070-compact-collapse-quotient/CompactCollapseQuotient.lean`,
namespace `DS070CompactCollapseQuotient`, importing the fixed contract `CompactCollapseQuotientContract`
(C specification `8b967582`).  Packet: integration `39ac2ed3`.  DS069 (`22dd5059`) is preserved; Claude
`DesignProperQuotient` closedness is consumed, not reproved.

## Actual compiler result (official Lean 4.35)

```
python3 …/DS-070-compact-collapse-quotient/compile.py CompactCollapseQuotient
→ CompactCollapseQuotient EXIT 0
→ build/CompactCollapseQuotient-001.json: exit_code 0,
  source_sha256 = 088dbb69521ed0ee4b649218ff46e6aa23ccad18a850575a46d66241fd7b6e92
```

## Delivered terminals (both on `[propext, Classical.choice, Quot.sound]` only)

1. **`compact_collapse_checkpoint : CompactCollapseCheckpoint.{u}`** — for every `X : Type u` with
   `MetricSpace X` and nonempty compact `K : Set X`:
   `IsProperMap (collapseMap K) ∧ IsQuotientMap (collapseMap K)`, with **no** `ProperSpace X`,
   `CompactSpace X` or other input added.
   * properness: `isProperMap_iff_isClosedMap_and_compact_fibers`; continuity is
     `continuous_collapseMap`, closedness is Claude's existing
     `isClosedMap_collapseMap hK hne` (commit `063f21a3…`, still in `6a29c34a…`) — not reproved; each
     fibre lies in `{x} ∪ K` by `collapseMap_eq_iff`, hence is a closed subset of a compact set
     (`isCompact_singleton.union hK |>.of_isClosed_subset`);
   * quotient: `IsClosedMap.isQuotientMap` with the same continuity and `surjective_collapseMap`.

2. **`actual_level_collapse_checkpoint : ActualLevelCollapseCheckpoint`** — the same two properties for
   the literal `PrototypeLimitQuotientContract.levelCollapse`, with the exact equality proved:
```lean
PrototypeLimitQuotientContract.levelCollapse
  = (Prod.map (collapseMap whSpatial) id) ∘ φ
```
   where `φ : Ambient ≃ₜ (Real.Angle × ℂ) × ℝ` is the coordinate permutation
   `(Homeomorph.prodCongr (refl _) (Homeomorph.prodComm ℝ ℂ)).trans
   (Homeomorph.prodAssoc _ _ _).symm`.  Properness comes from
   `(hproper.prodMap isProperMap_id).comp φ.isProperMap`; surjectivity is obtained from
   `surjective_collapseMap` and the permutation; closedness is `hproper_level.isClosedMap`; continuity is
   the original `continuous_levelCollapse`.

## Honest limits

`Collapse`, `collapseMap`, `whSpatial`, `levelCollapse` and their metrics are unchanged.  The theorem
supplies the missing quotient-topology justification for the existing decomposition targets; it does not
turn compact injective images into locally flat disks, and does not prove a near-homeomorphism,
signed/ramified `α`, Casson standardness, DET or Poincaré.  DS069 (`22dd5059`) remains the shared generic
estimate and is not duplicated here; no new unclaimed module was started.
