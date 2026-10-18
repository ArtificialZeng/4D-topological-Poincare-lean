# DesignCoreBoundary — build record and handoff (author work, no packet)

Date: 2026-10-19 UTC. Author: Claude (Desktop), branch `agent/claude`. Proof commit `19af4a5c`. Not a root packet:
author work in the §7–8 lane, closing residuals 1 and 2 of `design-compact-core-build/HANDOFF.md`. Only new files.

- Source: `research/git_claude/shrinking/DesignCoreBoundary.lean` (216 lines), sha256
  `016bff70185bc52f90d1fd6220c50a542eae438b5e92d8e89bf46ce3ba320cc5`; imports `DesignCompactCore` (`71ba8030`).
- Author compile (`leancheck.sh`, official Lean 4.35.0, pinned LEAN_PATH): exit 0, zero errors, zero warnings
  (`compile-run-01.txt`; one earlier run failed on an invalid `omit` and one set-membership coercion, both fixed).
  Independent audit from the compiled object: exit 0, no `sorryAx` (`axcheck-run-01.txt`). Axioms of all seven
  terminals: `propext`, `Classical.choice`, `Quot.sound`.

## Terminals (any design tree `D`, metric `X`, chart `e`, `he : solidTorus 2 ⊆ e.source`)

- `DesignTree.lemma81_root_disk : ∃ U, IsOpen U ∧ frontier C ⊆ U ∧ e '' (relPlane ∩ {p | ‖p.2‖ = 2}) ⊆ U ∧
  NearHomeomorphismRel πc {x | ↑x ∈ e '' (relPlane ∩ solidTorus 2) ∨ ↑x ∈ U}`. This is Freedman's Lemma 8.1
  (p. 427) at the root disk `d`: approximations agree with `πc` on `d` and on a neighbourhood of `∂d`.
- `DesignTree.nearHomeomorphismRel_core_frontier`: agreement on `frontier C`.
- `DesignTree.supportedIn_core : SupportedIn π C`.
- `DesignTree.nearHomeomorphism_designQuotMap_of_isClosedMap (hclosed : IsClosedMap π) : NearHomeomorphism π`.
  CONDITIONAL: `hclosed` is an explicit hypothesis and is not proved.
- Geometry: `stage_one_subset_interior` (depth-one tori lie in `e '' {‖p.2‖ < 2}`, an open subset of `C`),
  `mem_frontier_of_norm_eq` (`e p ∈ frontier C` when `‖p.2‖ = 2`), `stage_zero_eq`.
- Generic: `NearHomeomorphismRel.mono_set`, `DefiningSequenceData.shift`, `ShrinksInside.shift`,
  `nearHomeomorphismRel_restrictPiece_off` (fixed set `A ∪ (T m)ᶜ`).

## Remaining

`IsClosedMap (D.designQuotMap e he)` (residual 3, root decision between Option A and Option B in
`coord/handoffs/CLAUDE-DELIVERY-20261019-DESIGNCOMPACT.md`). Lemma 8.1 for the disks below the root disk:
Freedman's threading disks are pairwise disjoint, and each continuum meets only one of them. In the current model a
child's plane disk lies inside its parent's disk, so that family still has to be designed. Casson-handle
identification, Theorem 8.1 for the actual α, main theorem: open.
