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

## Update (round 206): the composition core is now compiled

`research/git_deepseek/DS-007-retained-new-target-growth/LocallyFiniteComposition.lean`
(`supportHomeomorph`, 14 owned declarations, receipt `DS-007-LF/20261018T144716Z`): *pairwise
disjoint supports + locally finite ⇒ the pointwise composition is a homeomorphism agreeing with
each move on its support.*  The "escaping supports" route's formal core is therefore discharged.

What remains for the countable tube assembly (still open, and outside the DS-007 contract):

1. **Provide the escaping/disjointness structure** for the tube growth: the DS-007 growth's moved
   sets are *not* disjoint (the supports nest inside the growing tube).  A countable assembly on
   this lemma needs the stages to be supported in a locally finite family of disjoint regions
   (e.g. disjoint handles), or an additional argument that the composite's failure to be
   pointwise-defined is harmless.
2. **Transport the target retention** through the pointwise composition: each target must be
   fixed by all later moves, which under the disjoint-support hypothesis holds exactly when the
   target lies outside the later supports.
3. The direct-limit alternative (charts), using the DS-001 `CoherentOpenStages` for the
   parametrization side.

So the note's earlier "candidate route (a)" is now half-done: the general composition lemma exists;
the geometric escaping hypothesis is the remaining gap.

## COMPILED (round 208): the countable retained-target assembly (composition side)

`research/git_deepseek/DS-007-retained-new-target-growth/CountableAssembly.lean`
(`exists_countable_retained_growth`, 1 owned declaration, receipt
`coord/milestones/DS-007-COUNTABLE/20261018T145017Z`, standard three axioms):

```lean
theorem exists_countable_retained_growth (r : RegularRayChart M 3) (C : Set M)
    (H : ℕ → M ≃ₜ M)
    (hdisj : Pairwise fun i j => Disjoint (support (H i)) (support (H j)))
    (hlf : LocallyFinite fun n => support (H n))
    (j : ℕ → E4 → M) (K : ℕ → SimplicialComplex ℝ E4)
    (hengulf : ∀ n, j n '' (K n).space ⊆ H n '' (r.F '' {q | 0 < q.1}))
    (hsep : ∀ n i, i ≠ n → ∀ y ∈ j n '' (K n).space, y ∉ support (H i))
    (hfixC : ∀ n x, x ∈ C → H n x = x) :
    ∃ G : M ≃ₜ M,
      (∀ x ∈ C, G x = x) ∧
      (⋃ n, j n '' (K n).space) ⊆ (r.ambientExtend G).F '' {q | 0 < q.1} ∧
      support G = ⋃ n, support (H n)
```

So the countable assembly's **composition side is discharged**: countably many stages with
pairwise-disjoint locally finite supports, each engulfing its ORIGINAL target into the old chart's
interior, with the targets separated from the other stages' supports (the handle structure), give
one homeomorphism fixing `C` and retaining **all** target images in the final interior.  The
`hsep` hypothesis is needed (without it the statement is false: a target already in the old
interior could be moved by another stage whose support covers it).

What remains for the *geometric* countable assembly: producing such a stage family from the
tube geometry (disjoint handles / escaping supports).  That is the explicit remaining gap; no
compact-support conclusion is claimed (the union of infinitely many supports need not have compact
closure).

## Handle-structure corollary (round 209)

`exists_countable_retained_growth_of_handles` (same file, receipt
`DS-007-COUNTABLE/20261018T145046Z`, 2 owned declarations total): if each stage is **supported
inside its own handle** (`support (H n) ⊆ D n`), the handles are pairwise disjoint, and each target
lies in its own handle (`j n '' K n.space ⊆ D n`), then the separation hypothesis is automatic and
the countable retained-target conclusion follows.  So the geometric handle structure is a
sufficient form of the escaping hypothesis.

## General-index form (round 215)

`exists_retained_growth_of_index` (same file, receipt `DS-007-COUNTABLE/20261018T145456Z`, 3 owned
declarations): the retained-target assembly holds for an **arbitrary index type** — the proof never
uses countability, only the pairwise-disjoint locally-finite support structure.  The ℕ (countable)
and `Fin n` (finite handles) forms are instances; the contract's finite-n theorem is the
nested-collar method, complementary to this disjoint-handle method.

## Assembly from the protection mechanism (round 218)

`exists_retained_growth_of_index_of_fixes` (same file, receipt
`DS-007-COUNTABLE/20261018T145633Z`, 4 owned declarations): instead of the separation hypothesis,
it suffices that **every stage fixes all other stages' target images** — the finite-n's
*increasing-protection* mechanism carried to the countable setting.  This is the natural
geometric form: later moves avoid the earlier targets by fixing them, exactly as in the finite-n
induction.
