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
