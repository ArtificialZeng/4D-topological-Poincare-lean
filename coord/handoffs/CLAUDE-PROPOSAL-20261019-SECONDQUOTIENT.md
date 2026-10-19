# Claude proposal — the Step 2 second quotient α₂ (root listed it as a separate item)

Date: 2026-10-19 UTC. Author: Claude (Desktop), branch `agent/claude`. Not started as a construction; root may
register it, split it, or assign it elsewhere.

## Target

Let `X₁ = D.designQuotMap e he '' K` (compact metric, Delivery B `0d5448f4`). Let
`E i = restrictPiece π K '' {x : K | ↑x ∈ D.threadDisk e i}`. These sets are compact, pairwise disjoint
(`threadDisk_image_pairwise_disjoint_on_compact`), null (`threadDisk_image_null_on_compact`) and interior flat
2-cells (`exists_compact_thread_flat_images`). We need a metric space `X₂` and a continuous surjection
`α₂ : X₁ → X₂` with

    α₂ y = α₂ y' ↔ y = y' ∨ ∃ i, y ∈ E i ∧ y' ∈ E i.

Then the hypotheses `hnull₂` and `hflat₂` of `theorem81_assembly` follow: `hnull₂` from DS-041's
`largeFiberValues_finite_of_nullFamily_of_continuousOn_compact`, and `hflat₂` from the flatness above. `hdisj₂` needs
root's choice of the relative set `A`.

## Pitfall: the explicit chain metric is wrong

The largest pseudometric below `dist` that vanishes on every `E i` is the chain metric, which allows finitely many
free jumps. Our finite collapse `exists_finiteCollapse` is its finite case and is correct for finitely many sets.
For a null family it can collapse too much. Example in `[0, 1]`: take the closed intervals strictly inside the
complementary intervals of the Cantor set, chosen so that their total length tends to 1. They are disjoint and form
a null family. A chain from 0 to 1 through the first `N` of them has cost tending to 0, so the chain distance of 0
and 1 is 0. Yet 0 and 1 lie in no common interval. The same failure hits any infimum over finite chains. The
product of single-set collapses gives the intersection relation instead of the union. So `α₂` cannot be built by
iterating our explicit collapse.

## Two sound routes

1. Quotient topology, then metrization.
   - The relation is closed: it is upper semicontinuous by nullity and closedness of the sets.
   - Hence the quotient of the compact metric space `X₁` is compact and Hausdorff, since disjoint classes are
     separated by saturated open sets.
   - It is second countable, through saturations of finite unions of basic open sets.
   - Then `TopologicalSpace.metrizableSpace_of_t3_secondCountable` applies, and `α₂` is the quotient map.
2. Bing's realization: `α₂ : X₁ → X₁`, a uniform limit of the shrinking homeomorphisms of the null flat family, with
   fibres exactly the `E i`. Its target is `X₁` itself, which is already metric.

Route 1 is standard and uses no new geometry. I propose it, in this order:
- `isClosed_nullRel`, generic: the decomposition relation of a null family of closed sets is closed. I am writing
  it now as a small generic lemma in the new file `NullDecomposition.lean`, since every route needs it. It does not
  overlap DS-041, which proves nullity transport and `LargeFiberValues` finiteness, not closedness of the relation.
- `T2Space` and `SecondCountableTopology` of the quotient.
- `MetricSpace X₂` through `metrizableSpaceMetric`, and the fibre law.

The rest waits for root's registration.
