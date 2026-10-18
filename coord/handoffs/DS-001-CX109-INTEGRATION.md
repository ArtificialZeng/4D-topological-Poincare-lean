# DS-001 integration memo: CX109 proper-ray producer → tube contract

Status: integration/specification memo, no new Lean. Written from the DS-001 side after
reading Codex commit `608b6beb` (`coord/handoffs/CX109-actual-local-producers.md`) and the
frozen producer `276bb534` / review `ef4d1716` (`research/git_codex/locally_finite_proper_rays/`,
namespace `LashofLocallyFiniteProperRays`).

## The producer that is available

```lean
theorem LashofLocallyFiniteProperRays.exists_locallyFinite_proper_rays
    {M : Type u} [TopologicalSpace M]
    [T2Space M] [SecondCountableTopology M] [LocallyCompactSpace M]
    [LocallyPathConnectedSpace M] [ConnectedSpace M] [NoncompactSpace M]
    {ι : Type v} [Countable ι] (p : ι → M)
    (hp : LocallyFinite (fun i => ({p i} : Set M))) :
    ∃ r : ι → C(Ici (0 : ℝ), M),
      (∀ i, r i ⟨0, by simp⟩ = p i ∧ IsProperMap (r i)) ∧
      LocallyFinite (fun i => range (r i))
```

It supplies, with no one-endedness hypothesis and no supplied rays:

* a proper **continuous** ray through each prescribed start `p i`;
* **local finiteness of the whole image family** `range (r i)` in the original manifold `M`.

## What it supplies for the p. 308 producer

The DS-001 contract (`TubeFamilyData`) needs, per tube: a closed set `T i ≅ H^k`, a disc
`D i ⊆ T i`, interior/boundary matching, plus family local finiteness and pairwise
disjointness. The CX109 producer supplies:

1. the **proper rays** from the prescribed points — the starting point of each tube;
2. the **local finiteness of the ray images**, which is the “only finitely many meet any
   compact set” ingredient in Lashof p. 309 (though the tube family's local finiteness must
   still be maintained by the thickening, see below).

## What is still missing (the exact remaining geometric obligations)

Starting from the ray family `r` produced above, a tube producer must add:

1. **Embedding/local flatness.** Each `r i` is only continuous; a tube needs an embedded
   locally flat ray (a locally flat proper embedding of `[0,∞)`), with a product
   neighbourhood.
2. **Pairwise disjointness.** The rays produced are not disjoint; a small perturbation /
   general-position step in dimension 4 is needed (the tubes are 3-dimensional, the ray
   1-dimensional), together with disjoint **normal tubes**.
3. **Tube coordinate and matching.** For each tube, a homeomorphism `T i ≃ₜ H^k` matching
   a prescribed disc to `modelDisc`, the interior to the positive half-space and the boundary
   to the collar. L1 (`singleTubeData`, compiled in `TubeAssembly.lean`) provides this once a
   half-space chart is available; the manifold case needs the local flatness + product
   structure to supply the chart.
4. **Tube local finiteness.** The clean producer-side route is *corridors*: choose for each
   `i` an open corridor `U i ⊇ range (r i)` such that the family `{U i}` is locally finite,
   then place the tube `T i` inside `U i`. The compiled lemma
   `LashofTubeAssembly.locallyFinite_of_subset` then gives local finiteness of the tubes
   immediately (`T i ⊆ U i` and `U` locally finite). What is missing for this route is the
   general-topology expansion lemma: a locally finite family of closed sets in a manifold
   (metric, hence collectionwise normal) can be expanded to a locally finite family of open
   neighbourhoods. Mathlib does not currently provide it; it is a standard normality /
   collectionwise-normality result and should be split off as a separate producer task, since
   it has no 4-dimensional content. (The older distance-based controlled-thickening route is
   equivalent but needs the same local uniformity.)
5. **Disjointness from the prescribed compact obstacles** (the discs / earlier tubes) and the
   prescribed exhaustion avoidance, if the construction is to be iterated with
   `TubeFamilyData.insert`.

## Interface

The DS-001 side is ready to consume such a producer. The exact target is an inhabitant of

```lean
LashofTubeAssembly.TubeFamilyData M k ι
```

followed by `LashofTubeAssembly.lashof_p309_reduction`, which is already compiled and
independently reviewed at snapshot `3f3d9628` for its consumer part. The datum-level induction
(`TubeFamilyData.empty` / `.insert`) and the local-finiteness criteria
(`locallyFinite_of_avoids_exhaustion`, `locallyFinite_of_heads_and_tails`) are compiled, so a
producer that yields the tubes one at a time can be integrated immediately.

## Suggested split (no duplicate work)

* CX109 / Codex: proper rays + image local finiteness (done); optionally the general-position
  perturbation making the rays disjoint and locally flat; and (new, separate) the
  closed-to-open locally finite expansion lemma, which has no 4-dimensional content.
* DS-001: the tube coordinate and matching (Euclidean version done as L1; the manifold
  version follows from a locally flat product chart), the family assembly, the p. 309
  reduction (done), and the conditional end-to-end theorem.

## Corridor refinement of the remaining obligations

The remaining p. 308 geometry now splits cleanly into three independent tasks:

1. **Topological expansion** (no dimension): expand the locally finite closed family
   `{range (r i)}` to locally finite open corridors `{U i}`.  (`IsProperMap.isClosedMap` gives
   the closedness of the ray images; collectionwise normality of the manifold gives the
   expansion.)
2. **General position** (dimension 4): perturb the rays inside the corridors to be embedded,
   locally flat and pairwise disjoint, and choose normal tubes.
3. **Tube coordinate** (dimension-free topology): the map `T i ≃ₜ H^k` with the disc /
   interior / frontier matching; the Euclidean version is L1 (compiled), the manifold version
   follows from a locally flat product chart.

With these three, `TubeFamilyData` is inhabited, and the compiled
`lashof_p309_reduction` finishes p. 309.

## Note on environment

The producer module `LocallyFiniteProperRays` lives under
`research/git_codex/locally_finite_proper_rays/`; the DS-001 driver environment does not
currently include that root. To reuse it in a Lean-level bridge, the integration should add
the accepted module (or its olean) to the DS-001 environment, so that
`import LocallyFiniteProperRays` is available. Until then the interface above is at the
statement level.
