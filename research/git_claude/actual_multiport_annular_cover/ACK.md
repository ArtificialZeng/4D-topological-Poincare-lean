# ACK — CL-ACTUAL-MULTIPORT-ANNULAR-COVER

- Contract: integration `9be6c8075`, `coord/lead/tasks/CL-ACTUAL-MULTIPORT-ANNULAR-COVER/TASK.md`, as relayed by the
  user.
- Predecessor: CL-PORT-POSITIVE-RETIMING is delivered (proof `35ac5dce3`, handoff `fe0e6af2d`) and is not redone.
- Owner: Claude-Q, same session, branch `agent/claude-q`. NEW exclusive scope
  `research/git_claude/actual_multiport_annular_cover/`.
- Suppliers are read-only, from root's EXISTING MC environment (37 entries):
  - `actual_stage_spine_relative_collapse`: `widePositiveChart`, `isOpenEmbedding_widePositiveChart`,
    `widePositiveChart_restrict`, `exists_original_larger_radius`;
  - `actual_multiport_core_ndr`: `MultiportNDRGeometry.wideCharts_disjoint`, REUSED as is;
  - `actual_attaching_core_ndr`: `originalPositiveTube`.
- Root's live `OriginalPortRayEnds` is NOT imported. No root writes and no rays.

## Target (to freeze FIRST, full raw)
For every `n`, original `sign`, and scalar families `W R : Fin n → ℝ` with `r_k < R k < W k` and
`hscope k : univ ×ˢ closedBall 0 (W k) ⊆ originalOpenCoordinates sign k`. Here `B = PositiveBoundary sign` and
`e_k = widePositiveChart sign k (W k) (hscope k)`; the literal sets inner/wideOpen/annulus/rim/exterior/cut are as in
the contract. The clauses, stated together:
1. openness of `inner` and `wideOpen`; `annulus` compact and closed; `cut` and `exterior` closed;
2. `cut = exterior ∪ ⋃ annulus`;
3. `annulus k ∩ exterior = rim k`, and distinct annuli are disjoint;
4. an actual homeomorphism `loopCircle × (sphere 1 × I) ≃ₜ annulus k` with EVERY forward value
   `e_k (z, ⟨(r_k + (R k − r_k)·u) • θ, _⟩)`;
5. admissible `W`, `R` exist for every original `sign`, from `exists_original_larger_radius` and the midpoint.

All topology, disjointness and the homeomorphism are outputs; the only inputs are `sign` and admissible radii.

Not claimed: rays, full Stage MC, smooth/Kirby structure, 4.3–5.1, infinite Casson, DET, the product. No push, no agents
or models.
