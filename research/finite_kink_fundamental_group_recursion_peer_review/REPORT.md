# Independent review: finite-kink fundamental-group recursion

**PASS. No mathematical defect or required correction found.**

Reviewer `supported_avoidance` independently read all three complete frozen
sources, the relevant cover/equivalence definitions, the actual free-product
API and the basepoint-change convention. The reviewer did not author or edit
these three sources. No frozen or canonical proof was modified.

## Fresh official checks

| Source | SHA256 | Public queries |
|---|---|---:|
| `FinitePinchedRecursion.lean` | `6956b56747c420aaa625d0a6c1e1a982a5e35017cb2bd95c425e712a584e6f0a` | 24 |
| `FinitePinchedGenerators.lean` | `10e026f8992b7e3b34de0532a0b475c1f6c5b07818c4494ed69ce6979fc73de1` | 19 |
| `FinitePositiveGenerators.lean` | `1147c9d8423f503b669cd34c192ae38d32cee54877bec3c9c4606e1b7a80327a` | 23 |

Official Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`.
All three entire sources were freshly recompiled into this review's `objects/`,
with exit 0, empty diagnostics, and zero warnings. All **66** public declarations
were queried, including named instances and declarations scanned after stripping
leading whitespace. Only `propext`, `Classical.choice`, `Quot.sound` occur.
Forbidden proof tokens and unresolved imports were absent. All three source
freeze hashes matched before and after compilation.

Actual import-header closure: **4284 sources**. Including project/package
configurations, eight independent dependency objects and their two peer
verification records, **4327 hashes** were tracked and all remained unchanged.
Exact source lists, commands, declaration inventory, object hashes and search
paths are in `evidence/verification.json` and the adjacent evidence files.

## Independent dependency lineage

The four raw cover/prefix/circle/free-successor dependencies were loaded from
`research/finite_kink_fundamental_group_peer_review/objects`. That independent
peer gate passed 4 entire sources and **108** public queries, including the two
indented public helpers missed by its original author's count.
The actual finite canonical circle object came from
`research/finite_kink_tube_generators_peer_review/objects`, whose independent
four-source/42-query gate also passed. Exact live source hashes of all eight
recorded dependency sources were checked. Their precise independent object
hashes and peer records are included in this gate's before/after tracking.

The compiler path contains this review's fresh objects, those two peer object
directories, and canonical/official package paths. It does not contain this
batch's author objects or either raw dependency author's objects. Only the
circle source from the second four-source batch is required by the actual
header closure; the other three peer source/object identities are recorded to
make the supplied dependency set unambiguous.

## Semantic review

1. **Noncircular topological recursion inputs.** `axisPathConnected` follows
   from the explicit closed interval's convex contraction. Quotient path
   connectedness does not use the fundamental-group theorem being proved.
   Left-side path connectedness is constructed using the actual prefix
   homotopy and prefix maps; the right side uses the actual last-circle
   homotopy. The actual saturated cover is open and covers the whole quotient,
   and its overlap is genuinely homeomorphic to an open interval, hence simply
   connected. These meet all hypotheses of the actual van Kampen free-product
   API; no desired group isomorphism is assumed by a geometric field.
2. **Basepoint changes retain their direction.** The reference convention for
   a path `beta : Path z m` maps the group based at `m` to the group based at
   `z`, by `beta . loop . beta^-1`. `prefixConnector` and `lastConnector` start
   at their side's overlap basepoint and end at the forward model basepoint.
   `ambientConnector` starts at the new canonical basepoint and ends at the
   overlap basepoint. Thus all three basepoint changes in the recursion point
   in the claimed directions. The connectors are actual paths chosen from
   proved path connectedness, not inputs assuming a generation property.
3. **The zero case and full successor isomorphism.** The zero-kink quotient's
   contractibility is an actual proved interval identification. The zero group
   equivalence consequently relates two genuinely trivial groups. Each
   successor composes the explicit free-successor equivalence, the preceding
   induction equivalence, the actual positive circle-to-integer equivalence,
   the actual van Kampen equivalence, and the ambient basepoint change. The
   natural-number definition closes this recursion, so `freeGroupEquivActual`
   has no free-group/rank/equivalence premise. Its target is the fundamental
   group of the *entire* actual finite-kink space at the actual core value at
   real coordinate zero, using the already constructed whole-space homotopy
   equivalence, not only a core-subspace group.
4. **Factor inclusions and actual recursive loops.** The `splitEquiv_factor`
   equations use the van Kampen API's genuine inclusion formulas. The
   `castSucc` equation preserves the previous free letter; the `last` equation
   uses the positively parameterized standard circle whose integer index is
   actually 1. `prefixBasedLoop`, `lastBasedLoop`, and their ambient lifts retain
   both connectors and both reverse connectors as paths. Their exact class
   formulas are proved with the official `End.of/asHom` wrapper, rather than
   identifying an unbased free homotopy with a based equality. `Fin.lastCases`
   accounts for every letter, and `Fin 0` accounts for the empty base case.
5. **Positive canonical circles, not unspecified generators.**
   `forwardAmbient_circle` proves that the entire preceding canonical circle
   is unchanged by the prefix clamp, including its parameter and orientation.
   The last-circle identity is the actual prescribed last canonical circle.
   The recursive `generator_positive_circle` proof constructs a connector for
   each letter. Its mapping, rebasing, and map-equality lemmas preserve exact
   endpoints, with explicit casts only along proved equalities. Choosing the
   proved witness in `positiveConnector` introduces no generation hypothesis.
6. **Transfer to actual circles and exact based classes.**
   `actual_circle_factorization` is a whole-map equality through the actual
   inverse homotopy equivalence. On every interval representative it is the
   actual core disk on the increasing real segment `4*k - 1 + 2*t`. The actual
   connector's endpoint is transported along that equality. The terminal
   `freeGroupEquivActual_positive_circle` and
   `freeGroupEquivActual_canonical_based_loop` therefore identify each free
   letter with `connector . actual positive circle . connector^-1` at the
   stated *fixed actual basepoint*. `actual_positive_middle_arc` additionally
   gives the exact actual circle point at every interval parameter. The code
   does not require arbitrary chosen connectors to be equal as paths, or
   silently replace moving basepoints by fixed ones.
7. **All finite counts and independent signs.** The recursive topology and
   algebra work for every natural count; zero-count generator statements are
   correctly indexed by the empty `Fin 0`. The actual-space transfer accepts
   arbitrary independent `Fin n -> Bool` signs. No uniform-sign or positive-
   count hypothesis is hidden in the terminal statements.

## Exact result and limits

The batch proves the full actual finite-kink fundamental-group isomorphism with
`FreeGroup (Fin n)`, together with exact positive canonical based-generator
formulas at its specified actual basepoint. Those based formulas are stronger
than a free-circle homotopy, and they are proved through the displayed
connectors and actual map factorization. It does not establish a preferred or
zero framing, any new attachment's simple connectivity or manifold atlas, an
infinite Casson-handle recognition, or the final Poincare theorem. No such
conclusion is assumed to prove the present group or generator statements.

Reproduce:
`python3 research/finite_kink_fundamental_group_recursion_peer_review/verify.py`.
