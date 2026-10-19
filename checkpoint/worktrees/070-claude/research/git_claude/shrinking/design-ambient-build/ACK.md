# ACK — CL-003-DESIGNAMBIENT

Date: 2026-10-19 UTC. Author: Claude (Desktop), branch `agent/claude`.

Packet `coord/dispatch/claude-design-ambient/BRIEF.md` (integration `aeffc9dd`) received and accepted. The preceding
compact-core handoff is saved (`7881b6ce`).

## Module 1 is already delivered

`19af4a5c` (`DesignCoreBoundary.lean`, record `design-core-boundary-build/`). It was written as author work right after
the compact-core handoff, by the same author, before this packet was read; it is not a competing writer. It restricts
the same supported homeomorphisms of `D.shrinksInside_rel_stage`, taken from depth one on
(`ShrinksInside.shift`). It proves `D.stage e 1 ⊆ interior (D.stage e 0)` from the actual nesting and charts
(`stage_one_subset_interior`), and gives `lemma81_root_disk`, `nearHomeomorphismRel_core_frontier` and
`supportedIn_core`. The packet's suggested name was `DesignBoundaryCore.lean`; the file is `DesignCoreBoundary.lean`.

## Module 2, as written, cannot be met for the SAME π: exact evidence

- `DesignTree.depthY` and `DesignTree.depthMap` (`DesignQuotient.lean`, `a9d37700`) are
  `Classical.choose` witnesses of `exists_depthCollapse`. That proposition records only `LipschitzWith 1`,
  `Surjective` and the fibre law, so these three properties are all that can ever be proved about the chosen map.
- Those properties do not imply `IsClosedMap`. Example with no collapse at all: `X = ℕ` with the discrete metric,
  `Y = {0} ∪ {1/n}` in `ℝ`, and `π 0 = 0`, `π n = 1/n`. This `π` is 1-Lipschitz, bijective, so it has exactly the
  trivial fibres, but it is not closed. The image of the closed set `{n ≥ 1}` is not closed. The same phenomenon
  occurs for a noncompact `X` containing the design, by sending a closed discrete sequence going to infinity onto a
  sequence that converges in `Y`.
- Hence `IsClosedMap (D.designQuotMap e he)`, properness, and the ambient `NearHomeomorphism` all fail to follow from
  the current definitions. This is not a missing nesting condition; the metric data of the construction is
  hidden by `choose`.
- Minimal fix, needing root's authorization because it edits `DesignQuotient.lean`, which is outside this packet's
  write set: add one conjunct to `exists_finiteCollapse` and `exists_depthCollapse`,
  `∀ x y r, r ≤ dist x y → (∀ C ∈ l, r ≤ infDist x C) → r ≤ dist (π x) (π y)`, proved by the same induction. The
  construction, the names and every existing statement stay the same, and downstream files compile unchanged. Then
  the depth-0 coordinate and `PiCountable.min_dist_le_dist_pi` give a modulus for `π`, and closedness follows by a
  generic criterion. A tested patch will be placed in this directory.

## Plan inside the write set

1. `DesignProperQuotient.lean`: a generic closedness criterion, a surjective continuous map with a lower modulus
   relative to a nonempty compact set is closed; closedness of the explicit single-set `collapseMap`; as validation
   of the route, the unconditional ambient result for the actual single Whitehead continuum `whQuotMap`, whose metric
   is explicit.
2. `DesignAmbientEquivalence.lean`: the packet's exact output for the design with `IsClosedMap π` as an explicit,
   named hypothesis. That is, `h : X ≃ₜ DesignQuot`, `ε`-close everywhere, `h = π` off `C` and on the root disk,
   by gluing on closed pieces with the continuous inverse from `glue_homeomorph`.
3. The tested lower-bound patch for `DesignQuotient.lean` as a file, not applied.
