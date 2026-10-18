# Arbitrary finite marked pair — implementation handoff

The requested full n-pair target is stated concretely in `FiniteMarkedPairBase.lean`, with actual n=0/1 witnesses. The arbitrary-n final quotient descent is root-owned `FiniteMarkedPair.lean`; it must not be called proved merely from this handoff.

## Frozen and author verified

* Six decomposition sources: `decomposition-source-freeze.json`; fresh6/all107 compiled declarations, 65 public, zero complete-source diagnostics, standard three axioms. Evidence `decomposition-author-evidence/verification.json`; detailed mathematics `DECOMPOSITION_REPORT.md`.
* `FiniteTargetGeometry.lean`: `FiniteTargetGeometry-source-freeze.json`; fresh1/all40 compiled declarations, 17 public, zero complete-source diagnostics, standard three axioms. Evidence `target-geometry-evidence/verification.json`; details `TARGET_GEOMETRY_REPORT.md`.
* Separately authored and root independently accepted: `ArbitraryRadiusMarkedPair` (genuine arbitrary generator radius) and `HostNormalPhase` (whole host phase and whole-disk inner extensions). Their proofs were not authored by this agent.

The official tool is Lean 4.35.0. Both new gates have terminated exit0. No live author compile remains. The final target gate reuses exactly root's independent phase/radius objects, not geometry's development target objects. Frozen source files were not edited after their gates began.

## Final descent inputs, actually produced

The common compact parameter space is `hostSet n ⊕ Σ k, LocalFilled sign k`.

Source map: host points go via `parentIn sign ∘ hostIn sign`; block points via `filledBlock sign k`. Source coverage is `filledHost_blocks_cover`, same-piece injection is proved, different blocks are disjoint by `disjoint_filledBlocks`, and all mixed fibers are exactly `filledHost_interface`.

Target map: rotate host normal by `hostPhase`, rotate each actual local pair's normal by `innerPhaseExtension`, then use `hostTarget`/`targetBlock`. The rotations are homeomorphisms, so ranges, injection, and coverage follow from `target_host_blocks_cover`/`disjoint_targetBlocks`. All mixed target fibers reduce to `target_interface_iff` and boundary matching.

The local raw outer normal exponent is the inverse of the single-kink corrected marking, namely `if sign k then -2 else 2`. The host outer exponent is the inverse of total correction. `smallRadial_outer_three` and the radius-eight linear scaling supply the exact physical base equality; treating the raw boundary as pointwise fixed would be incorrect.

This agent has independently read root's developing localPair, phaseDiskHomeomorph, source_boundary_coordinates, boundary_maps_agree, and localPair_boundary_preimage proofs and found no semantic issue. This is a focused pre-review, not a completed independent gate or acceptance of the unfinished final consumer.

## Remaining global scope

Even a completed arbitrary-finite relative pair supplies only one concrete finite cancellation ingredient. The published Casson-handle theorem additionally needs the real ramified Whitehead model certification, coherent actual tower/design realization, relative reembedding/engulfing, and shrinking arguments. Raw infinite tower limits must still be trimmed/marked correctly; branch intersections are not assumed to be singletons.
