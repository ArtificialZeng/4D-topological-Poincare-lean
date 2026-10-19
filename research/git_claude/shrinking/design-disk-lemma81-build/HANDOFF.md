# Per-disk Lemma 8.1 — build record and handoff (successor named by CL-003-DESIGNSUBTREE)

Date: 2026-10-19 UTC. Author: Claude (Desktop), branch `agent/claude`. Proof commit `1473870d`. Model ID
`claude-opus-5-5`, reasoning effort `max`, both as shown in this session.

Status: `coord/dispatch/claude-design-subtree/BRIEF.md` names the per-disk Lemma 8.1 as the next proposal. Root's
standing instruction (CL-003-DESIGNAMBIENT) is to proceed to a named successor without waiting for review, so this
was written as author work in a new file only. If root registers a different specification, it will be adapted,
not duplicated.

## Source and commands

- Source: `research/git_claude/shrinking/DesignDiskLemma81.lean` (179 lines), sha256
  `2e2eedd9aad34d06da29c761477bde0ee3bba0a8b291e6898d63d34613af4004`. It imports `DesignSubtree` (`b19cbca5`),
  `DesignAmbientEquivalence` (`6a29c34a`) and `BoxChartShrinking`; none of them changed.
- Author compile (`leancheck.sh`, official Lean 4.35.0): exit 0, zero errors, zero warnings (`compile-run-02.txt`).
  Run 01 had one deprecation warning for `push_neg`, which was replaced by `simp only [not_exists]`; its log was not
  kept.
- Independent audit from the compiled object: exit 0, no `sorryAx` (`axcheck-run-01.txt`). All 5 terminals use only
  `propext`, `Classical.choice`, `Quot.sound`.

## Terminals (any design tree `D`, metric `X`, chart `e` with `he`, depth `k`, torus `a : D.N k`)

- `disk e k a = ((D.χ k a).trans e) '' (relPlane ∩ solidTorus 2)`;
  `diskBoundary e k a = ((D.χ k a).trans e) '' (relPlane ∩ {p | ‖p.2‖ = 2})`.
- `shrinksInside_rel_disk : ShrinksInside (fun i => D.stage e (k + i)) (D.disk e k a)`. Proof: `choose` the subtree
  shrinkings `shrinksInside_rel_sub e he k b` for every depth-`k` torus `b`, then glue them over the pairwise
  disjoint depth-`k` tori by `exists_homeomorph_of_pairwise_disjoint_supports`. The stage index is
  `Finset.univ.sup j`. A component of a deeper stage lies in one depth-`k` torus by `connectedComponentIn_stage`, so
  smallness transfers.
- `diskBoundary_disjoint_stage`: `∂d` avoids `D.stage e (k + 1)`. It lies in the frontier of the torus `a`, by
  `mem_frontier_of_norm_eq` for the subtree, while `D.stage e (k + 1) ∩ D.torus e k a` lies in its interior, by
  `stage_one_subset_interior` for the subtree and `sub_stage`.
- `lemma81_disk : ∃ U, IsOpen U ∧ diskBoundary ⊆ U ∧ NearHomeomorphismRel (restrictPiece π C) {x | ↑x ∈ disk ∨
  ↑x ∈ U}`, with `π = D.designQuotMap e he` and `C = D.stage e 0`. This is Freedman's Lemma 8.1 form, p. 427,
  for every torus's disk.
- `exists_ambient_homeomorph_disk`: for every `ε > 0`, `h : X ≃ₜ D.DesignQuot e he`, `ε`-close to `π`, with `h = π`
  off `C` and on the disk.
- Generic: `DefiningSequenceData.shiftAdd`, defining-sequence data of `fun i => T (k + i)`.

## Not claimed

The disjoint threading-disk family of `8973c9a0` (items 4 and 5: disjointness, nullity), flatness of the images
(item 6), the rest of Step 2, Step 3, Theorem 8.1, Casson-handle identification, DET, the main theorem.
