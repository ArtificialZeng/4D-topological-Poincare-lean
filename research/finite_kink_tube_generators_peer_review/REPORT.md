# Independent review: finite actual tube-center circle comparison

**PASS. No mathematical defect or repair requirement found.**

Reviewer: `supported_avoidance`, independently reading all four complete sources;
not their author. No reviewed, dependency, canonical, or frozen source was edited.

## Frozen sources and independent kernel checks

| Source | SHA256 | Public queries |
|---|---|---:|
| `FiniteKinkCoreCircles.lean` | `5092dfd8a118dc92c1dacbf0f4eb59cdf5498eda64a9275150485a1a947305a3` | 15 |
| `FiniteCoreGraphCollapse.lean` | `fedabefe46a24cab1f98f879c7fa52713c637b85dfd310289e6205cd7b3fbe49` | 9 |
| `FiniteOutsideArcProjection.lean` | `82c337119a54f6e16109991cdad1cf1b998277746cc30a20c4216e46619e7958` | 9 |
| `FiniteTubeGeneratorHomotopy.lean` | `704ce1bfbe4bc7dc4d1d8ccaa67c8d6d5da2ab4352f23324610dbfb42f164a0b` | 9 |

Official Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`.
All four whole sources were recompiled independently into this review's
`objects/`, with exit 0, empty diagnostics, and zero warnings. All 42 public
axiom queries passed, using only `propext`, `Classical.choice`, `Quot.sound`.
The reviewed sources contain no forbidden proof tokens after comment stripping.
No imports were unresolved. All freeze hashes matched.

Actual import-header closure: **5087 source files**. Before/after tracking also
included package/project configurations, the seven independent dependency
objects, and their peer verification record: **5128 hashes**, all unchanged.
Exact source lists, object hashes, commands, search paths, and logs are in
`evidence/verification.json`, `evidence/environment.json`, and the adjacent files.

## Dependency independence

The seven raw generator-tube dependencies came from the root's already-passed
independent review, `research/finite_kink_generator_tubes_peer_review/objects`.
Its `evidence/verification.json` was checked to report 7 complete sources and
90 public queries passing, and its seven exact source hashes were checked
against the live dependency files. Their precise source and object hashes are
recorded in this review's verification JSON.

The compiler path contained only this review's fresh objects, those independent
seven-source objects, and official/canonical package paths. It contained neither
the four-source author's objects nor the seven-source author's research objects.
No target-module proof was accepted merely by importing its author object.

## Semantic checks

1. **The actual canonical circles.** `connector` goes from source label `true`
   to `false` and has exact Cartesian parameter `4*k - 1 + 2*t`; this is the
   increasing real segment, not an unspecified circle equivalence. Different
   segments are disjoint by their spacing. `core_eq_iff` handles every possible
   inherited core fiber, forcing any identified pair to have the same kink
   index. Only the two endpoints are identified on each segment. This proves
   actual circle injectivity and closed embedding, and pairwise disjoint entire
   circle images, without a free-basis premise.
2. **The whole local half-arc.** The old local core is evaluated with its actual
   sign. At time one the signed physical realization has both real coordinates
   zero. The axes decomposition and the real projection of each hole coordinate
   therefore place its graph collapse at the corresponding actual double point.
   Both signs, the negative phase arc, and its two joins are included; no open
   subarc or seam is omitted. Label signs are used in the physical formula, not
   discarded by a symmetry assumption.
3. **Returned outside half-arc and orientation.** The source is the actual
   translated outside arc at reversed local interval time. Its real coordinate
   is computed, and after real projection it is exactly the connector at
   `outsideParameter(t) = 1 - smoothstep(1-t)`. The proof establishes continuity,
   values in `[0,1]`, and the exact endpoint values 0 and 1. Thus the returned
   arc has the stated positive orientation. A monotonicity or degree hypothesis
   is unnecessary for the endpoint-preserving path reparameterization homotopy.
4. **The actual homotopies.** The collapsed circle equality is proved on every
   circle point using the actual interval representatives and both branches of
   `Path.trans_apply`. It is a stationary first half followed by the connector
   reparameterization. The graph homotopy, `refl_trans`, and the actual endpoint-
   preserving `Path.Homotopy.reparam` give the free homotopy inside the actual
   core image. The whole-space homotopy then connects the original actual tube
   center to this core projection, yielding the final free homotopy to the
   specified canonical circle.
5. **Finite count zero and independent signs.** There is no positive-count
   hypothesis anywhere in the reviewed family. Circle assertions are indexed by
   `k : Fin n`, so at `n=0` they are correctly vacuous; they do not assert an
   existing zero-count circle. Count-independent parameter formulas remain
   valid. For positive counts the sign is an arbitrary `Fin n -> Bool`, and
   the actual sign at each selected index is used throughout.

## Exact scope and limits

The terminal result is
`Poincare4D.FiniteKinkTubeGenerators.centerCircle_homotopic_canonicalCircle`:
for every finite count, independent signs, and actual kink index, the actual
tube-center map is freely homotopic to the specified increasing-real-axis
canonical circle. Its construction does not fix a common basepoint throughout
the homotopy. No based loop identity, common-basepoint connector, free-group
basis identification, preferred/zero framing, infinite Casson-handle
recognition, or final Poincare theorem follows from this batch alone, and none
is silently assumed by the reviewed statements.

Reproduce: `python3 research/finite_kink_tube_generators_peer_review/verify.py`.
