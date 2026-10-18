# CL-003-FLATPERSIST — Flat cells persist under relative near-homeomorphisms (the interface of Lemma 8.1)

- Owner: Claude (Desktop session, `agent/claude`). Child of **CL-003-RELSTAR-3** (Codex PASS `8613c5a0`; `NullStarLikeRel`, through it `FlatCellStar` (CL-004-STARCELL, MERGED) and `RelativeBing` (CL-003-RELATIVE, MERGED)). D8 lane (§8 Edwards, Lemma 8.1 interface).
- Dependencies: `CL-003-RELSTAR-3` (`NullStarLikeRel`: `IsFlatFourCell`), `CL-004-STARCELL` (`FlatCellStar`: `IsFlatCellOf`, `IsFlatTwoCell`), `CL-003-RELATIVE` (`RelativeBing`: `NearHomeomorphismRel`). Mathlib: `Homeomorph.isOpenEmbedding`, `IsOpenEmbedding.comp`, `Set.image_comp`, `Set.image_congr`.
- Write scope: `research/git_claude/shrinking/`, `coord/milestones/CL-003-FLATPERSIST/`, `coord/tasks/CL-003-FLATPERSIST.md` (+ `coord/handoffs/CL-003-FLATPERSIST-*.md`, outside the candidate diff).
- Source: Freedman 1982, p. 425: "the Bing Shrinking Criterion has a straightforward generalization to pairs of spaces. In §8 this will be exploited to establish that certain flat disks (the `d_i` of §6) stay flat under a decomposition map (`π`)"; Lemma 8.1 (p. 427) and Step 2 (p. 427–428): Theorem 7.2 is applied to the flat disks `α₁(d_i)`.

## Exact Lean content (namespace `Poincare4D.BingShrinking`, file `FlatPersistence.lean`)

```lean
-- E : Type, [NormedAddCommGroup E]; X Y : Type*, [TopologicalSpace X] [TopologicalSpace Y]
theorem IsFlatCellOf.image_homeomorph {W : Set E} {C : Set X} (hC : IsFlatCellOf W C) (e : X ≃ₜ Y) :
    IsFlatCellOf W (e '' C)

-- X Y : Type*, [MetricSpace X] [MetricSpace Y]
theorem NearHomeomorphismRel.image_flat {π : X → Y} {A : Set X} (hπ : NearHomeomorphismRel π A) {W : Set E}
    (hA : IsFlatCellOf W A) : IsFlatCellOf W (π '' A)
theorem NearHomeomorphismRel.image_flatTwoCell (hπ : NearHomeomorphismRel π A) (hA : IsFlatTwoCell A) : IsFlatTwoCell (π '' A)
theorem NearHomeomorphismRel.image_flatFourCell (hπ : NearHomeomorphismRel π A) (hA : IsFlatFourCell A) : IsFlatFourCell (π '' A)
```

## Faithfulness notes

- `IsFlatCellOf W C` (CL-004-STARCELL) says `C` is the image of the standard cell `W ∩ closedBall 0 1` under an open embedding `E → X`; composing with a homeomorphism `X ≃ₜ Y` gives an open embedding `E → Y` with image `e '' C`.
- `NearHomeomorphismRel π A` (CL-003-RELATIVE) is "approximable by homeomorphisms agreeing with `π` on `A`" — the relative Bing criterion's conclusion, produced for the §8 decompositions by `nearHomeomorphismRel_of_definingSequence` / `nearHomeomorphismRel_of_countableNull_of_starLike` with `A` the disk. Any one such homeomorphism `e` has `π '' A = e '' A`, hence `π '' A` is flat. This is exactly how Freedman uses the pairs version of the BSC: the decomposition map restricted to the disk is realised by a homeomorphism, so flatness is transported.
- Not claimed: that `α₁` is ABH rel the disks `d_i` for the actual §6 decomposition (the relative shrinking of the type I elements away from the disks; design input D6/D8), nor anything about the disks' position in the design.

## Nonvacuity and consumers

- `π = id` with any flat cell. Consumer: §8 Step 2 (`α₂`: Theorem 7.2 for the null family of flat 2-cells `α₁(d_i)`, via `nearHomeomorphismRel_of_countableNull_of_flatTwoCells` of CL-003-RELSTAR-3, whose flatness hypothesis is supplied by `image_flatTwoCell`).

## Completion criteria

`tools/lean_check.py --task CL-003-FLATPERSIST` over the import closure (the 14 modules of RELSTAR-3 plus `FlatPersistence`); all owned declarations on `propext`/`Classical.choice`/`Quot.sound`, no `sorry`, zero diagnostics; Codex review; handoff.
