# DS-001 remaining gap: the p. 308 single-tube existence step

Status: specification/audit note, not a proof. Everything cited as proved here is compiled in
`TubeAssembly.lean` (202 owned declarations, standard three axioms). This note isolates the
one remaining mathematical obligation and stages it.

## The gap in one sentence

At each stage of Lashof's p. 308 induction, produce **one** new tube: a closed set
`T ≅ H^k` containing a prescribed disc around a point `pᵢ`, disjoint from the current family,
with a half-space coordinate `e` matching disc, interior and boundary, and with its **tail**
avoiding the exhaustion set. Everything else (contract, conjugation, assembly, reduction,
transport, induction bookkeeping, local-finiteness criteria) is proved.

## Why the obvious shortcuts fail (recorded audit findings)

1. **No global chart.** A tube lying inside one chart's source is closed only in the chart
   target, not in the ambient manifold; the contract requires `T` closed in `M`. Hence the
   tube must escape every chart, i.e. it is a global (proper) object.
2. **No fixed exhaustion avoidance for the whole tube.** A tube starts at `pᵢ`; if
   `pᵢ ∈ K n`, the tube meets `K n`. If a compact set separates `pᵢ` from infinity, *every*
   tube from `pᵢ` meets it. The applicable criterion is therefore the heads/tails one
   (`locallyFinite_of_heads_and_tails`, compiled): locally finite heads (the discs) plus
   tails avoiding the exhaustion.
3. **Slab models are too rigid.** In `ℝ × ℝ^k`, disjoint closed *half-space* tubes are at
   most two (opposite parallel slabs). The real tubes are thin neighbourhoods of rays in
   different directions. The compiled two-slab inhabitant is a model test, not the general
   construction.
4. **Local flatness and disjointness are genuine geometry.** The source asserts local
   finiteness of the tube family; it does not follow from pairwise disjointness alone
   (`parallel-ray` counterexample in `REPORT.md` §8).

## Staged sub-lemmas (proposed exact Lean statements)

### L1. Euclidean compact-obstacle tube (COMPLETE)

For `p` outside the **closed convex hull** of a nonempty `K` (the sharp hypothesis: if `p` is
inside the hull, no half-space through it avoids `K`), there is a half-space tube containing a
ball around `p` and disjoint from `K`.  Compiled (commits with the GAP note):
`exists_separating_functional` (nearest point of the closed convex hull via the projection
theorem, unit normal `n = (q - p)/‖q - p‖`, `d = ‖q - p‖/2` with `d ≤ ⟪x - p, n⟫` on `K`),
`halfspace_contains_ball`, `halfspace_disjoint_obstacle`, and the combined
`exists_halfspace_tube_avoiding` (the half-space `{⟪x - p, n⟫ ≤ r}` contains `B(p, r)` and
avoids `K`).  What remains for a full `TubeFamilyData` entry is only the half-space coordinate
`e : T ≃ₜ H^k`, not the set geometry. The whole coordinate is now compiled:
`orthonormalSplitHomeomorph` (orthogonal decomposition `E ≃ₜ ℝ × (ℝ ∙ n)ᗮ`),
`orthComplementHomeomorph` (`(ℝ ∙ n)ᗮ ≃ₜ ℝ^k` when `finrank E = k+1`), the ambient composite
`halfspaceCoordinateAmbient : E ≃ₜ ℝ × ℝ^k` (translate by `-p`, split, flip by `r`), and its
restriction `halfspaceCoordinate : ↥{⟪x - p, n⟫ ≤ r} ≃ₜ ↥(HalfSpace k)`. The remaining L1
step was only the datum assembly, and it is now compiled too:
`singleTubeData` is the single-tube `TubeFamilyData` (tube `{⟪x - p, n⟫ ≤ r}`, disc the
coordinate preimage of `modelDisc`, interior matching and boundary collar transferred from
the model half-space), and `exists_singleTubeData_avoiding` combines it with the separating
functional so that the tube avoids the obstacle. **L1 is complete.**

### L2. Axis-aligned Voronoi step (proved)

The two elementary facts are now **compiled** (commit with the GAP note):
`ball_subset_slab` (a ball lies in a slab when its centre plus radius stays below the
boundary) and `slab_disjoint_of_subset` (a slab avoids an obstacle lying strictly beyond it).
Together with the compiled slab data and half-space coordinates they give the axis-aligned
version of L1. The general L1 still needs the rotation, hence the orthonormal-basis cost.

### L3. Proper product tube ⇒ contract entry

If `T` is closed, `e : T ≃ₜ H^k` with `InteriorMatching e`, a disc `D ⊆ T` with
`e '' (T ∩ D) = modelDisc`, and boundary collar, then `(T, D, e)` is a `TubeFamilyData`
entry. This is **already the contract**; the content of L3 is producing `(T, e)`.

### L4. General-position existence (research-level), corridor refinement

The tube-local-finiteness part of L4 has a clean corridor route: a tube family contained
pointwise in a locally finite corridor family is locally finite (Mathlib's
`LocallyFinite.subset`), and the corridors can now be obtained: compiled
`exists_locallyFinite_open_superset` expands a **pairwise disjoint** locally finite family of
closed sets in a paracompact space to a locally finite family of open neighbourhoods (derived
from Mathlib's paracompact `precise_refinement` applied to the cover
`u i = M \ ⋃_{j ≠ i} S j`). Pseudo-emetric spaces are paracompact by a Mathlib instance, so a
metrizable 4-manifold qualifies. With that, L4 splits into (1) the topological expansion lemma
(DONE, `exists_locallyFinite_open_superset`), (2) the 4-dimensional general-position
perturbation (embedded, locally flat, pairwise disjoint rays and normal tubes), and (3) the
tube coordinate/matching (L1 gives the Euclidean version).

In the original four-manifold: a proper ray/tube from `pᵢ` to infinity, disjoint from a
locally finite family of closed tubes, with a product neighbourhood (normal disc bundle), and
with tail avoiding the exhaustion. Dimension four is used because the tubes are
three-dimensional and a one-dimensional ray can be pushed off them; the properness/tail
behaviour is the hard part. Candidate ingredients: a proper ray (CX107 producer), a
general-position perturbation lemma for compact families of tubes, and the topological
tubular-neighbourhood theorem for a locally flat proper ray.

## On the isotopy class of the slices (corrected)

The p. 309 conclusion is a family of open embeddings, and this is **by design**: it asserts
that the time-one image of the whole manifold misses the discs, which is incompatible with
surjective slices. A surjective model push cannot satisfy `lashof_p309_reduction`'s
`hΦdisc : Disjoint (range (Φ 1)) (modelDisc k)`. A genuinely surjective bump push *is*
compiled (`bumpPush`, `bumpPushHalfSpaceHomeomorph`), but it serves an ambient-isotopy
conclusion of a different form (image of the discs vs union of tubes), not this one. The
earlier "limitation" framing is corrected in `DS-001-FINAL-HANDOFF.md` §4b.

## Task proposal

The remaining producer obligation is written as an actionable task proposal in
`coord/handoffs/DS-001-DS002-PRODUCER-PROPOSAL.md` (specification only; the integration may
register it). It states the exact target (`ChartFamilyData M 3 ι`), the already-compiled
consumer, the required geometric inputs (CX109 proper rays, general position, locally flat
product charts, discs), the compiled non-vacuity shapes, and a bounded decomposition whose
first two steps are formal.

## What is already compiled and usable

- `TubeFamilyData` (contract), `lashof_p309_reduction` (whole p. 309), `exists_tube_push_of_model_push`
  (conjugation), `exists_simultaneous_isotopy` (assembly, independently reviewed);
- `TubeFamilyData.insert` / `.empty` (datum-level induction);
- `locallyFinite_of_heads_and_tails` (the applicable local-finiteness criterion);
- `TubeFamilyData.mapHomeomorph` (transport to homeomorphic models);
- `slabTubeData`, `twoSlabTubeData`, `slab_p309_instance`, `twoSlab_p309_instance`
  (compiled non-vacuity through the whole chain);
- `flipLeftHalfSpace`, `shiftRightHalfSpace`, `interior_slab`, `interior_right_slab`;
- `ball_subset_slab`, `slab_disjoint_of_subset` (axis-aligned Euclidean tube geometry);
- `exists_locallyFinite_open_superset` (closed-to-open locally finite expansion; L4-a);
- `exists_separating_functional`, `halfspace_contains_ball`, `halfspace_disjoint_obstacle`,
  `exists_halfspace_tube_avoiding` (Euclidean compact-obstacle tube set geometry);
- `orthonormalSplitHomeomorph`, `orthComplementHomeomorph`, `halfspaceCoordinateAmbient`,
  `halfspaceCoordinate` (full L1 half-space coordinate);
- `interior_halfSpace`, `frontier_halfSpace`, `tube_eq_preimage_halfSpace`, `interior_tube`,
  `frontier_tube`, `singleTubeData`, `tube_disjoint_obstacle`,
  `exists_singleTubeData_avoiding` (L1 complete).

## Literature anchors

Lashof, Aarhus 1970, printed pp. 307–309 (steps 6–7: locally finite chart cover and counting;
inductive construction of locally flat disjoint paths and normal tubes; p. 309 uses “only a
finite number of tubes meet any compact set”); printed pp. 313–314 case 2 for the later local
factorization. The dimension-four general-position and topological tubular-neighbourhood
inputs are standard but not yet formalized in this project.

## Bottom line

The p. 308 geometry is the only remaining mathematical input to the conditional p. 309 chain.
L1/L2 are realistic near-term Lean targets; L4 is the research-level core and should be
attacked only with a dedicated general-position/tubular-neighbourhood effort.
