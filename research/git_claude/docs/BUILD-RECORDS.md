# Build records (milestone policy, docs/MILESTONE_VALIDATION.md)

## 2026-10-18 UTC — LocalLevelUnclasp.lean (Theorem 7.4 Addendum D for level-type stages)

- Source: `research/git_claude/shrinking/LocalLevelUnclasp.lean` (432 lines, sha256 prefix `153489cb05cdd18b`), on top of
  LevelUnclasp (CL-003-LEVELUNCLASP `8b768b45`, submitted).
- Command: author compile with the pinned toolchain and caches (`leancheck.sh`, same LEAN_PATH policy as
  `tools/lean_check.py`): exit 0, zero errors, zero warnings. Axiom check (`#print axioms`):
  `shrinksInside_of_localLevelStages`, `shrinksInside_of_chartedTubeMove`, `nearHomeomorphism_of_standardLevelStages`,
  `exists_levelMove` depend only on `propext`, `Classical.choice`, `Quot.sound`.
- Theorems: `shrinksInside_of_chartedTubeMove` (stage criterion for any charted tube with a box move);
  `bHook_refined_of_mem_levelTube`; `localBump`, `localTwist`, `localTube`, `boxNorm_localTwist_localLift_le` (the
  moved local tube avoids the arc (-23/64, -9/64) and fits in the box of norm ≤ locR₀ < 1); `localMove`,
  `exists_localMove_le_half`; `shrinksInside_of_localLevelStages` (stages whose next components lie in charted
  `localTube`s shrink).
- Unresolved premises: the stage charts (the design datum, interface in THEOREM81-MODEL.md); the disk-fixing (relative)
  version for Lemma 8.1 is next. Pending review: LEVELCRIT, LEVELMOVES, LEVELUNCLASP, ASSEMBLY81 (unreviewed).

## 2026-10-18 UTC — LocalLevelRelUnclasp.lean (Lemma 8.1 for level-type stages)

- Source: `research/git_claude/shrinking/LocalLevelRelUnclasp.lean` (806 lines, sha256 prefix `188413001144d608`). Dependencies:
  LocalLevelUnclasp (`85e34396`), LevelUnclasp (CL-003-LEVELUNCLASP `8b768b45`), CircleContraction/FibreContraction
  (CL-003-CONTRACT, merged).
- Command: author compile (`leancheck.sh`): exit 0, zero errors, zero warnings. `#print axioms`: `exists_localRel`,
  `shrinksInside_rel_of_localLevelStages` depend only on `propext`, `Classical.choice`, `Quot.sound`.
- Theorems: `isCompact_levelLoop`, `isCompact_levelTube`, `isCompact_localTube`; configuration `relPlane`
  (`θ = locθ₀`, `y₁ = cz = -1/64`), `Dz`, `shiftMap`, `relLocalTube`; `norm_sub_lq_le_of_mem_relLocalTube_of_mem_relPlane`
  (the plane meets the child only in the first strand's meridional disk); `moved_relLocalTube_bounds`; `exists_deltaZ`;
  the contractions `relZH₁`, `relZH₂Iter`; `exists_localRel` (disk-fixing local unclasping: fixes `relPlane`, carries the
  child within `s` of `Dz`); `shrinksInside_rel_of_localLevelStages` (relative stage criterion with the stage chosen
  before the precision; hypothesis `hthin`: charted `Dz` small at deep stages).
- Unresolved premises: the design's charts (straightened threading disks, children as `relLocalTube`), i.e. the design
  datum; not yet a theorem about Freedman's actual `Wh`/disks.

## 2026-10-19 UTC — TubeCharts.lean (explicit tube charts with explicit inverses)

- Source: `research/git_claude/shrinking/TubeCharts.lean` (683 lines, sha256 prefix `3f74077b089a5a7c`). Dependency: LevelLoop
  (part of CL-003-LEVELUNCLASP `8b768b45`).
- Command: author compile (`leancheck.sh`): exit 0, zero errors, zero warnings. `#print axioms`:
  `GraphTubeData.chart`, `PolarData.chart` and both `right_inv''` depend only on `propext`, `Classical.choice`,
  `Quot.sound`.
- Theorems: cross-section frames `frameMap`/`frameInv` (isometries, continuous, mutually inverse);
  `GraphTubeData.chart`: open partial homeomorphism for the tube around a graph `t ↦ (u₀ + λt, w_c t)` with
  cross-sections in `{θ = const}`; `PolarData.chart`: open partial homeomorphism for a polar piece (centre `(θc, wc)`,
  circle direction scaled by `ε`, angle range below `2π`), inverse through `Complex.arg` on the slit plane. Purpose:
  Mathlib has no invariance of domain, so the stage charts of the concrete Whitehead decomposition need explicit
  inverses; with `|ε|` small one polar piece is a whole flattened hook.
- Unresolved premises: the six pieces of the standard Whitehead tube, the four wall junctions, the gluing and the
  image/plane conditions (next); then the 4D self-similar stage chart.
