# Freeze — CL-ACTUAL-TERMINAL-ATTACHING-CIRCLES (first package)

Built by `environment/build.py`: Target-001 and Raw-001, exit 0, zero warnings, std3 axioms. Hashes are in
`TARGET_FREEZE.json`; the generator is `spec/gen_target.py`.

`terminalAttachingCirclesTarget` holds for every `T`, `N`; its clauses, stated together:
1. For every `v : Vertex T N` and `k`, some `γ : C(loopCircle, PositiveBoundary T N)` satisfies:
   - `(γ z).val = stageBlock T N N le_rfl v (coreCircle (T.sign N v) k z)` for every `z`;
   - `IsClosedEmbedding γ`;
   - `(γ z).val ∉ negativeFace T N` for every `z`.
2. Ports `k ≠ k'` of the same `v` have disjoint literal Stage circles.
3. Ports of different vertices `v ≠ v'` have disjoint literal Stage circles.

Since (1) fixes the values of `γ`, `γ` is unique, and the disjointness of the literal circles is the disjointness of the
ranges of the `γ`s.

**Name resolution.** The contract's `GlobalSelfPlumbing.loopCircle` does not exist: probe `build/probes/001-N` reports
"Unknown identifier". The frozen target uses the domain of the original `coreCircle`,
`DifferentialGeometry.Topology.loopCircle` (= `UnitAddCircle`). The statement is otherwise as given.

No new definition, premise or supplied circle. The raw consumer is `exactRaw`.

## Second step: the zero-time curve (frozen after the first proof commit `b543a9ca8`)

Built by `environment/build.py`: TerminalZeroTimeTarget-001 and TerminalZeroTimeRaw-001, exit 0, zero warnings. The
generator is `spec/gen_target_zero.py`.

The plain `Injective (fun z => actualProjection T N (γ z))` is FALSE as stated for every NEGATIVE-sign terminal port,
by the literal canonical definitions:
- `localCoordinates true (s,0,0) = shear (s,0,0)`, and `shear (s,0,0) = (0,s,s)` on the middle phase
  `π/2 ≤ s ≤ 3π/2`. So the center arc runs along the corner torus `‖z‖ = ‖w‖ = normalRadius`.
- There the actual time-1 axes retraction is exactly `0` (`polar_equal_retraction_zero`).

So, per the contract, the frozen statement is the PRECISE collision. For `T.sign N v k = true` and the same literal
`γ`:
- the points `(1/8 : loopCircle) ≠ (1/4 : loopCircle)`, i.e. `t = 1/4` and `t = 1/2` of the local half, both in the
  middle phase;
- `actualProjection (γ (1/8)) = actualProjection (γ (1/4))`;
- hence `¬ Injective`.

The sign hypothesis is a case restriction, not a geometric success input. Positive-sign ports are NOT covered and
remain OPEN.
