# Freeze — CL-ACTUAL-NATIVE-ANNULAR-FULL-DISK

Built by `environment/build.py`: Target-001 and Raw-001, exit 0, zero warnings, std3.
- Command: `TARGET_FREEZE.json`. Generator: `spec/gen_target.py`.
- The official Target is byte-identical to probe run `001-TargetProbe`.
- Only import: root's sealed `TerminalCompactChartTarget` (`b8153fb6f`).

**ONE new definition, the contract's literal object:**
`fullBand sign k r s p = FiniteKinkRetraction.homotopyFun sign (symm (Icc.convexComb r s p.1.2),
ExplicitFiniteGeneratorTubes.tube sign k (p.1.1, p.2))`, on
`(loopCircle × I) × closedBall (0:Plane) (ExplicitFiniteGeneratorTubes.radius sign k)`.

## The target `nativeAnnularFullDiskTarget`

1. For `0 < r < s`: `Continuous (fullBand sign k r s) ∧ IsClosedEmbedding (fullBand sign k r s)`.
2. `(w : Plane) = 0 → fullBand (q, w) = nativeBand sign k r s q`, for every `q`.
3. For every `z` and EVERY `w` in the closed disk:
   - `fullBand ((z,0),w) = homotopyFun (symm r, tube (z,w))`;
   - `fullBand ((z,1),w) = homotopyFun (symm s, tube (z,w))`.
4. `k ≠ k'`, `0 < r < s`, `0 < r' < s'` → `Disjoint (range (fullBand k r s)) (range (fullBand k' r' s'))`.

There is no injection, tubular-neighbourhood or recognition input. Height 0 is excluded. There is no open-image,
local-flatness or framing claim.
