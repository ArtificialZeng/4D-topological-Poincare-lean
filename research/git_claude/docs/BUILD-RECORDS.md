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
