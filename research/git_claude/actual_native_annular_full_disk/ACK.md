# ACK — CL-ACTUAL-NATIVE-ANNULAR-FULL-DISK

- Contract: integration `579dd741d`, `coord/lead/tasks/CL-ACTUAL-NATIVE-ANNULAR-FULL-DISK/TASK.md`.
- Owner: Claude-Q, existing session, branch `agent/claude-q`.
- NEW exclusive scope: `research/git_claude/actual_native_annular_full_disk/`.
- Predecessor handed off: `ec0811eef` / `65b310e3d`.
- Root has consumed `ec0811eef` in `1800e0943` / `a8f322671`. Noted: that result moves the annuli OFF the original arcs
  `A`; it does not fix `A` pointwise.

## Target, frozen before the proof

**Definition (the literal original object).**
`fullBand sign k r s : (loopCircle × I) × closedBall (0:Plane) (ExplicitFiniteGeneratorTubes.radius sign k) → Space sign`,
`fullBand p = FiniteKinkRetraction.homotopyFun sign (symm (convexComb r s p.1.2),
ExplicitFiniteGeneratorTubes.tube sign k (p.1.1, p.2))`. The original selected radius and the real/imaginary normal
coordinates are unchanged.

**Clauses.**
1. For `0 < r < s`: `Continuous` and `IsClosedEmbedding`.
2. Zero-normal slice: `(w : Plane) = 0 → fullBand ((z,v), w) = nativeBand sign k r s (z,v)`, at EVERY circle and clock
   point.
3. Clock 0 and 1: `fullBand ((z,0), w) = homotopyFun (symm r, tube (z,w))` and the same at `1` with `s`, for EVERY
   `w` in the closed disk, edge included.
4. For `k ≠ k'` and any positive clock windows: the entire ranges are disjoint.

There is no injection, tubular-neighbourhood or recognition hypothesis. Height 0 is excluded. There is no open-image or
local-flatness claim, and no Kirby/Whitney framing claim, since the product coordinates are freely chosen.

## Route

This is my `ec0811eef` `positiveRay` argument with `coreCircle` replaced by the original tube. It uses:
- root `positiveRay_injective` and `originalTube_mem_positive`;
- canonical `isClosedEmbedding_tube` and `disjoint_tubes`;
- my `clock_pos` and `clock_injective`;
- a compact domain and a T2 target.

A bounded search for an existing exact map found none: root reported no `bandTube`/`shadowTube`, and I reuse only my
`ec0811eef` lemmas.

## Efficiency

- Environment: root `1800e0943` `actual_relative_native_annular_avoidance` LEAN_PATH VERBATIM, with own objects
  prepended.
- Gate: owned Kernel/std3/safety plus direct USES.
- Pins: direct only.

Root owns normal-radius shrinking and the entire-foot relative avoidance. No new model or agent, no push. Changed `C_j`,
Casson moves and 4.3 are open, as is the original theorem.
