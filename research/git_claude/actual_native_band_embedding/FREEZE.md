# Freeze — CL-ACTUAL-NATIVE-BAND-EMBEDDING

Built by `environment/build.py`: Target-001 and Raw-001, exit 0, zero warnings, std3.
- Command: `TARGET_FREEZE.json`. Generator: `spec/gen_target.py`.
- The official Target is byte-identical to probe run `001-TargetProbe`.
- Only import: root's sealed `TerminalCompactChartTarget` (`b8153fb6f`), which holds the literal `nativeBand`. No new
  definitions.

## The target `nativeBandEmbeddingTarget`

1. `∀ n sign k (r s : I), 0 < r → r < s → IsClosedEmbedding (nativeBand sign k r s)`. This is on the whole
   `loopCircle × I`, endpoints included, and `s = 1` is allowed.
2. `∀ n sign k k' r s r' s', k ≠ k' → 0 < r → r < s → 0 < r' → r' < s' →
   Disjoint (range (nativeBand sign k r s)) (range (nativeBand sign k' r' s'))`.

There is no injection, embedding or disjointness input. The zero height is excluded.
