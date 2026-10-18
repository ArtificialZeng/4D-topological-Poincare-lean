# DS-006 finite stages → countable assembly: why the limit needs a different argument

Design note (no new claim).  The finite-stage machinery is compiled
(`Stages.lean`, receipt `DS-006-STAGES/20261018T142418Z`; two-step `DS-006-TWOSTEP/20261018T141938Z`).
This note records precisely what blocks the naive countable limit and the candidate routes.

## What the finite theorem does

`exists_interior_tube_growth_stages`: for `n` stages, nested compact collars
`C 0 ⊇ C 1 ⊇ … ⊇ C n` (every target image inside the innermost `C n`), the composition of the `n`
growth homeomorphisms fixes `C n`, puts all `n+1` targets into the tube of the `n`-fold extended
chart, and has compact moved closure.  The proof is an induction; the composition is finite.

## Why the naive limit fails

1. **The supports nest, they are not disjoint.**  Stage `k`'s homeomorphism `H k` has compact
   support, but it may move points anywhere in the ambient space — in particular inside the
   previous tube (it fixes only the collar `C k`).  So `{H k ≠ id}` and `{H j ≠ id}` for
   `j > k` are not disjoint, and the finite "pairwise-disjoint supports" gluing
   (`exists_homeomorph_of_pairwise_disjoint_supports`, used in CL-003) does **not** apply.
2. **The region moved is not confined to an annulus.**  The growth's support includes the
   engulfed finite spine, which may lie outside the old tube (that is the whole point of
   growing the tube); so there is no a priori locally finite family of support sets.
3. **The collars cannot all contain the targets.**  For the finite `n`-step theorem every target
   image must lie in the innermost collar `C n`.  For infinitely many targets with a shrinking
   collar sequence, this would require all targets to lie in the (possibly empty) intersection.
   The two-step/n-step design is therefore intrinsically finite.

## Candidate routes (not attempted; each is a research-level construction)

* **Escaping supports.**  If the stage moves are supported in a locally finite family of
  compact annuli escaping to infinity (e.g. the tube grows by attaching disjoint handles, with
  each move confined to its own handle), then a pointwise limit of the homeomorphisms is a
  well-defined homeomorphism (the infinite composition with locally finite disjoint supports).
  A general lemma — *locally finite pairwise-disjoint closed supports ⇒ the pointwise-composed
  map is a homeomorphism* — would be the formal core; it is a self-contained topology result
  worth proving for the project, but the tube growth as currently stated does **not** provide
  the disjointness/escaping hypothesis.
* **Direct limit of charts.**  Keep the charts `r n` and their compatibility on the nested
  collars; build the global chart as the direct limit of the parametrizations and the global
  homeomorphism as the direct limit of the finite compositions.  The DS-001 layer already has a
  countable assembly for **parametrizations** (`CoherentOpenStages` + `assemble`), so the chart
  side has a home; the homeomorphism side needs the direct-limit construction (an inverse limit
  of homeomorphisms, not a composition).
* **Reformulate the assembly.**  State the countable theorem with an explicit locally-finite
  family of *disjoint* stages (handles) rather than nested collars; this matches the CL-003
  shrinking pattern (finitely many disjoint charted tori per stage) more closely.

## Consequence for the project

The finite-stage machinery (contract, two-step, n-step, p.309 bridge) is the complete finite
part.  The countable limit is a genuinely separate construction; it should be specified with an
escaping/disjointness hypothesis or as a direct limit, not obtained by iterating the finite
theorem.  This note is the boundary record for the DS-006 scope; nothing here claims the
countable case.
