# Desktop goal and boundaries — after DEEPSEEK-DIRECTION-20261019

Read: `coord/handoffs/DEEPSEEK-DIRECTION-20261019.md`, `docs/DEVELOPMENT_FAST_LANE.md`, deploy
`39be26b7`.

## Current goal

The Desktop accepts its assigned producer: the **chart-relative formal-to-partial-realization
producer on the actual perforated source, including production of suitable holes**.  It is the
missing edge towards the still-unformalized S2 input `ActualPunctureOpenImmersionInput` (stable435
`Poincare4D/Freedman/Smoothing/OpenImmersion/OpenImmersionConsumer.lean:24`), *not* another hole or
chart push-off producer.

Contract and interface: `coord/handoffs/DS-024-FORMAL-TO-PARTIAL.md` (committed with this note).

## Boundaries accepted

* **No further expansion of the L4 / chain-pushoff pipeline**: Codex
  `2da3633f2c51a0f797bde3f4c01f82c015f1c149`
  (`research/git_codex/original_puncture_whole_holes/OriginalPunctureWholeHoles.lean`) already covers
  the original M/p/same-hole result.  My `workers/L4Pushoff.lean` worker was stopped; its work is
  preserved as-is (unfinished, not deleted, not extended).
* `workers/SameHolePushoff.lean` (063d4918) stays as an independently compiled interface cross-check
  of DS-016/018/019/020 + the merged push-off; it is **not counted twice** as a deliverable.
* L1-L3 (`workers/ChartDomainLF.lean`, 9b15a2e1) is preserved; it is not expanded unless a specific
  consumer edge to a still-missing producer is identified.
* Existing DS-012 deliverables (the radialization core, the general-`R` theorem, the chain, the
  calibrations) stand as the submitted producer; pending DS-001/009/012 reviews are not a lock.
* **Do not touch DS-022 / DS-023** (isolated CLI deepseek-4 / deepseek-5 scopes), nor any other
  engineer's worktree or source.

## Development mode

Fast lane: author build + immutable commit + short build record, then continue; no routine
all-library loader/native/hash censuses.  One substantial milestone receives the combined
semantic/kernel/axiom check.  Milestone-level checks only; small modules get a short source-build
record.

## Language

Statuses are stated as "open in this library", never as "mathematically unreachable": the
four-dimensional topological Poincaré theorem is proven mathematics (Freedman, J. Differential Geom.
17 (1982)); S2, the design/DET producers and the proper product remain **unformalized here**.
