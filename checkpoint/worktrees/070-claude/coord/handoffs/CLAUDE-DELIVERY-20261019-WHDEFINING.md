# Claude delivery — CL-003-WHDEFINING (+ general design version)

Date: 2026-10-19 UTC. Author: Claude (Desktop), branch `agent/claude`. ACK `17fbdbdc`.

## Packet terminals (proved)

Commit `cd036f85`, `research/git_claude/shrinking/WhiteheadDefining.lean` (record and handoff in
`research/git_claude/shrinking/whitehead-defining-build/HANDOFF.md`, log `compile-run-01.txt`):

- `whiteheadContinuum : Set Ambient := ⋂ k, wStage k` (same `wStage`/`stageChart` as `d0fbb996`); nonempty,
  compact, connected (`isPreconnected_iInter_of_nested`, proved in the file).
- `definingSequenceData_wStage (π) (hπ) (hfib) : DefiningSequenceData π wStage` with exactly the displayed `hfib`.
- `shrinkableRel_wStage` (same hypotheses) `: ShrinkableRel π relPlane`.
- Author compile exit 0, zero warnings; `#print axioms`: `propext`, `Classical.choice`, `Quot.sound` only. No
  compact-domain theorem on `Ambient`; `small` proved from nested compact stages and `π` constant on the continuum.

## Beyond the packet (author work in the §7–9 ownership, no overlap)

- `d07d4d52` `DesignTree.lean`: any design tree (ramification, ± signs by `w ↦ w̄`, Cantor level halves) in any root
  chart `e`; `shrinksInside_rel_stage`, `shrinksInside_stage`; nonvacuity `uniformTree`.
- `8006ff3c` `DesignDefining.lean`: for the decomposition into branches (`π x = π y ↔ x = y ∨ ∀ k, sameTorus k x y`):
  `DesignTree.definingSequenceData_stage` and `DesignTree.shrinkableRel_stage`. Standard axioms.

## Unresolved (not claimed)

1. A decomposition map `π` with the exact fibres (quotient metrization, or Bing's realization of `π` as a limit of
   homeomorphisms `X → X`); then the near-homeomorphism conclusion via compactness/localization.
2. Threading disks beyond the root disk (one per box) and their properties (1)–(4), nullity (Step 2), Step 3,
   Theorem 8.1, the CH-side datum.

Proposed successor (root may register or redirect): item 1 for the design decomposition.
