# REPORT — CL-ACTUAL-TERMINAL-OPEN-TUBES

Contract: integration `9703e6031`, `coord/lead/tasks/CL-ACTUAL-TERMINAL-OPEN-TUBES/TASK.md`. Author: Claude-Q, branch
`agent/claude-q`, exclusive scope `research/git_claude/actual_terminal_open_tubes/`.
Commits: ACK `d13a6d752`, freeze `bcc8b3232`, proof `0022c78f8`, then this report/handoff.

## Result

The frozen target `Poincare4D.ActualTerminalOpenTubesNext.terminalOpenTubesTarget` (sha `0a39492f`) is PROVED:
`Poincare4D.ActualTerminalOpenTubesProof.terminalOpenTubesTarget_holds`. Its axioms are
`[propext, Classical.choice, Quot.sound]`, and it is compiled through the frozen `@exactRaw` (raw sha `9d5972d6`).

For EVERY original `T`, `N`, `v : Vertex T N` and `k : Fin (T.kinkCount N v)` (zero-kink vertices make the port
quantifier empty):
- `openTube T N v k : C(loopCircle × ball (0:Plane) (radius (T.sign N v) k), PositiveBoundary T N)` has
  `(E p).val = stageBlock T N N le_rfl v (tube (T.sign N v) k (p.1, ⟨p.2.val, ball_subset_closedBall p.2.property⟩))`
  for EVERY `p`, by `rfl` (all normal parameters);
- `IsOpenEmbedding E` into the closure-defined Stage `PositiveBoundary T N`;
- every `(E p).val ∉ negativeFace T N`, the WHOLE root solid torus;
- `E (z, ⟨0, mem_ball_self (radius_pos _ k)⟩) = terminalCircle T N v k z`, my SAME literal circle from `b543a9ca8`
  (`rfl`);
- distinct dependent ports `i ≠ j : Σ v, Fin (T.kinkCount N v)` have disjoint literal tube images.

No supplied chart, open image, embedding, collar or separation input. Original circles and rays are unchanged.
`loopCircle` is `DifferentialGeometry.Topology.loopCircle`, as resolved in the previous scope.

## Route

- **Embedding.** `Subtype.val ∘ E = stageBlock ∘ Subtype.val ∘ interiorBoundaryTube` (`rfl`). The canonical
  `isOpenEmbedding_interiorBoundaryTube`, the subtype inclusion and the closed `stageBlock` are embeddings; then
  `IsEmbedding.of_comp_iff`.
- **Open range** (`isOpen_range_openTube`). Openness is TRANSPORTED from the canonical open boundary tube, not inferred
  from a closed embedding.
  1. The whole closed terminal tube lies on no other block (`terminal_tube_not_other`):
     - same level: `same_level`;
     - the incoming parent: `adjacent_block_equal_iff` makes the tube point a child `correctedMark`, contradicting
       root's `originalTube_not_negative`;
     - far levels: `far_levels`.

     The terminal level has no outgoing children. Hence the tube lies in my open `offSeamSet T N N v`.
  2. The canonical open boundary tube's range is `Subtype.val ⁻¹' V` for an open `V` in the block.
  3. Push `{x | x ∈ V}` through my open restriction `isOpenEmbedding_restrict` of `stageBlock` over `offSeamSet`. This
     gives an open Stage set `O`.
  4. `range E = Subtype.val ⁻¹' O`:
     - a point of `O ∩ PositiveBoundary T N` lies in `retainedStageBoundary`, by my `positiveBoundary_eq`;
     - off the seam, `offSeam_boundary_iff` turns that into block-boundary membership, so the point is in `V ∩ boundary`
       = the canonical tube image.
- **Avoidance.** My `tube_ne_rootMark` (`b543a9ca8`) applies to every point of the closed tube.
- **Disjointness.** `same_level`, an injective `stageBlock`, then canonical `disjoint_tubes`.

## Evidence

| module | receipt | source sha | olean sha |
|---|---|---|---|
| TerminalOpenTubesTarget | -001 exit 0, 0 warnings | 0a39492f | ba6e0f91 |
| TerminalOpenTubesRaw | -001 exit 0, 0 warnings | 9d5972d6 | 47d6463c |
| TerminalOpenTubes | -001 exit 0, 0 warnings | c590e216 | 83d582b2 |
| GateTerminalOpenTubes | -001 exit 0, 0 warnings | d14defc4 | ea2e07f9 |

- Environment sha `4f250a90…`: own objects, then root's COMMITTED sealed terminal-annuli environment (`083d11666`)
  verbatim, which equals its working copy.
- `SUPPLIER_PINS.json` pins 14 supplier objects. Each research-scope supplier object matches the olean sha of a
  committed receipt.

Gate results:
- **ALL25** (private 0, generated 7): every owned declaration has TRANSITIVE std3 axioms. No owned axiom; no unsafe,
  partial or implementedBy declaration.
- Producer closure: 82,243 constants.
- **USES**:
  - the canonical `isOpenEmbedding_interiorBoundaryTube`, `interiorBoundaryTube`, `tube` and `disjoint_tubes`;
  - `stageBlock` (closed), `originalTube_mem_positive`, and root's `localIn` and `originalTube_not_negative`;
  - my `offSeamSet`, `isOpen_offSeamSet`, `offSeam_subset_range`, `isOpenEmbedding_restrict` and
    `offSeam_boundary_iff`, and the level classification;
  - my `positiveBoundary_eq`, `tube_ne_rootMark` and `terminalCircle`;
  - the frozen `negativeFace` and `positiveBoundary`.
- The gate THROWS on any imported `PositiveStageCollar*` (root's live collar) or boundary-layer module; none is
  imported.
- Collaring-type names: 168 in both the target and producer closures, all via canonical `nodeBlock`; owned direct
  references 0.

Development: 3 probe runs, all archived (see `PROBE_PROVENANCE.md`).

## Next consumer and OPEN

- Next: root composes this exact boundary tube with its positive Stage collar (`actual_positive_stage_collar`) into the
  topological normal product neighbourhood of the positive-time annuli (p.389).
- OPEN: smooth/Kirby/prescribed framing, general position and Casson moves, 4.3, CH and DET.

The original theorem is incomplete. There is no completion percentage.
