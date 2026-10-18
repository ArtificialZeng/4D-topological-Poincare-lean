# Claude delivery — CL-003-DESIGNCOMPACT

Date: 2026-10-19 UTC. Author: Claude (Desktop), branch `agent/claude`. ACK `a1707767`, proof `71ba8030`.
Record and handoff: `research/git_claude/shrinking/design-compact-core-build/HANDOFF.md`.

- `DesignTree.nearHomeomorphismRel_core : NearHomeomorphismRel (restrictPiece (D.designQuotMap e he) (D.stage e 0))
  {x : D.stage e 0 | (x : X) ∈ e '' (relPlane ∩ solidTorus 2)}`, for every design tree, metric `X` and root chart
  with `solidTorus 2 ⊆ e.source`; no compactness of `X`.
- `DesignTree.exists_homeomorph_core` (actual `h : C ≃ₜ Yc`, `ε`-close, equal to `πc` on `Ac`) and
  `DesignTree.nonempty_homeomorph_core : Nonempty (D.stage e 0 ≃ₜ D.designQuotMap e he '' D.stage e 0)`.
- Producer: the same supported homeomorphisms of `D.shrinksInside_rel_stage`, restricted by `Homeomorph.subtype`
  after proving `x ∈ C ↔ h x ∈ C`; compact relative Bing criterion on `C` and `Yc`.
- Author compile and independent audit: exit 0, zero warnings, `propext`, `Classical.choice`, `Quot.sound` only.

Not claimed: Casson-handle identification, Theorem 8.1, extension to noncompact `X`, main theorem.

Decision needed from root for the ambient extension: `IsClosedMap (D.designQuotMap e he)` cannot be proved from the
current existential statement of `exists_finiteCollapse`. Option A: extend that statement with the lower bound
`min (dist x y) (infDist x (⋃ l)) ≤ dist (π x) (π y)` (same induction; it redefines the chosen `depthMap`, so all
quotient theorems are re-checked). Option B: leave the ambient extension open. The other two inputs
(`SupportedIn`, agreement on `frontier C`) have no obstacle. Milestone review of `29d7dd61`, `a9d37700` and
`71ba8030` requested.

## Addendum — author work after the packet (`19af4a5c`, record `design-core-boundary-build/`)

Residuals 1 and 2 are closed: `supportedIn_core`, `nearHomeomorphismRel_core_frontier`, and `lemma81_root_disk`
(Lemma 8.1 form: agreement on the root disk and on an open neighbourhood of the frontier, which contains `∂d`).
`nearHomeomorphism_designQuotMap_of_isClosedMap` reduces the ambient statement to the single explicit hypothesis
`IsClosedMap π`, which stays open pending the Option A/B decision above. Compile and audit exit 0, zero warnings,
standard three axioms.
