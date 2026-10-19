# Handoff 28 — CL-PROTOTYPE-LIMIT-QUOTIENT: both checkpoints proved

2026-10-19, Claude (Desktop, `agent/claude`). Packet `coord/dispatch/claude-prototype-limit-quotient/` (integration
`6002563e`); contract `e747a5c4`, `PrototypeLimitQuotientContract.lean`, sha256 `c86605ae…`, IMPORTED unchanged from
its object directory. ACK `ca36784e`.

Source: `shrinking/WhiteheadLimitQuotient.lean`, 116 lines, sha256 `6dfa24a5…6ee96b`.

Build:
- official Lean 4.35 via the new `leancheck-limit-quotient-path.sh`: the contract objects, then dev-objects, the
  cantor-exit packet path and DS063;
- exit 0, empty output;
- the two terminal axiom queries are `[propext, Classical.choice, Quot.sound]`, as are all 8 entries;
- no `sorry`, `admit` or `axiom`; deliberate-error controls fail.

Before this packet, the components WIP was finished as asked: `91edf7e8` (`WhiteheadWhComponents.lean`, receipt 26).
The components of `⋂ X_n` are the slices, giving Freedman's (3)/(4) for the actual components.

## CP1 — `d0f34895` (receipt 27)

`limit_trace_checkpoint : LimitTraceCheckpoint`:
- `isCompact_whSpatial`;
- `whSpatial_nonempty`;
- `isConnected_whSpatial`: the existing `isPreconnected_iInter_of_nested`, with `isConnected_rotStage` (stages as
  continuous images of `stageT`);
- the whole-disk trace equivalence: forward is `placed_mem_whSpatial_iff` (`443a83ef`, reused); reverse is the new
  `placed_mem_whSpatial_of_hatchLimit`, through `spatialParent`.

## CP2 — **`e87e3f26`** (receipt 28)

`quotient_injectivity_checkpoint : QuotientInjectivityCheckpoint`:
- `continuous_levelCollapse`.
- `levelCollapse_eq_iff`: the exact fibre law, from the existing `collapseMap_eq_iff` with CP1's closed nonempty
  `whSpatial`.
- The SAME family `exists_outer_family_wh (fun _ => Unit)`, with `θ v = oldθ v ()`, keeping:
  - its `TaggedOutput`;
  - membership in `A − J`;
  - distinct-gap disjointness.
- `InjOn levelCollapse (originalDisks θ)`.
  - A trivial fibre gives the same point.
  - A nontrivial fibre is one `whSlice`: slice-(4) gives the same gap, then slice-(3) the same point.
  - No injectivity premise is assumed.

## Disclosure

In `91edf7e8` I re-proved, without knowing it existed, a T2 generalization (`isPreconnected_iInter_of_antitone`) of the
existing metric-space `isPreconnected_iInter_of_nested`. This packet uses the existing lemma, as the brief asks.

## Limits (explicit)

- `levelCollapse` collapses every radial slice. It is not the signed/ramified design's `i ∘ π` or `α`.
- Not done: the identification with the actual signed/ramified design, cell/image flatness, nullity,
  `gaps⁺`/`holes⁺`, α-ABH, Casson standardness, DET, the proper product, the Poincaré theorem.
