# Freeze — CL-ACTUAL-TERMINAL-OPEN-TUBES

Built by `environment/build.py`: Target-001 and Raw-001, exit 0, zero warnings, std3 axioms. Hashes are in
`TARGET_FREEZE.json`; the generator is `spec/gen_target.py`.

`terminalOpenTubesTarget` holds for every `T`, `N`; its clauses, stated together:
1. For every `v : Vertex T N` and `k`, some
   `E : C(loopCircle × ball (0:Plane) (radius (T.sign N v) k), PositiveBoundary T N)` satisfies:
   - `(E p).val = stageBlock T N N le_rfl v (tube (T.sign N v) k (p.1, ⟨p.2.val, ball_subset_closedBall p.2.property⟩))`
     for every `p`;
   - `IsOpenEmbedding E`;
   - `(E p).val ∉ negativeFace T N` for every `p`;
   - `E (z, ⟨0, mem_ball_self (radius_pos _ k)⟩) = terminalCircle T N v k z` for every `z`.
2. For all `i j : Σ v : Vertex T N, Fin (T.kinkCount N v)` with `i ≠ j`, the literal tube images are disjoint.

`loopCircle` is `DifferentialGeometry.Topology.loopCircle`, as resolved in the previous scope. No new definition,
premise or supplied chart. The raw consumer is `exactRaw`.
