# Independent review: HornSpatialDeformation

**FINAL PASS, official Lean 4.35.0**, session95820 terminated exit0. The reviewer is not the source author. The complete frozen source was read, including its private constructions and all proofs. No correction is requested within its stated scope.

Source: `HornSpatialDeformation.lean`, SHA256
`bbd6f97deeddff3738775a2021d6d9ab62e73bedc2394da955b1bbc80a375755`.
The author had already completed its fresh/all-declarations PASS before this independent run began. Author source, configuration, objects, and evidence were not changed.

## Actual build and axiom scope

The initially empty independent `objects/` contains the freshly compiled target. Its complete source log is empty. Native module-ownership enumeration checked **all33 compiled declarations**, including private and generated constants; **13** are nonprivate/noninternal. All dependencies are confined to the standard axioms `propext`, `Classical.choice`, and `Quot.sound`.

The import parser's full header closure and the actual Lean loader agree on **4786 modules, including Init**. All4785 reused objects are ordinary native Mathlib/package/toolchain cache objects. The target is resolved only to this independent fresh object. No author target fallback, project cache, differential-geometry cache, or prior research object is used. The only effective `LEAN_PATH` is the independent complete overlay. Before/after hashes for **49165** source, tool, package/control, cache-object and sidecar files are unchanged. This is a fresh single-target build with read-only native dependency reuse, not a rebuild of Mathlib.

Exact evidence is in `verification.json`, `runs.json`, `actual-loader.json`, `real-headers.json`, `cache-reuse.json`, `compiled-declarations.json`, and `hashes-{before,after}.json`. The complete ownership inventory, rather than a hand-selected endpoint list, determines the axiom scope.

## Mathematical review

### Native simplex and the actual horn

`Simplex n` is the native `StdSimplex R (Fin(n+1))`, with the existing barycentric weights and topology. `horn k` is the union of the faces with an index other than k: there exists j unequal to k with weight j equal to zero. Finiteness of the coordinate set and native continuity of the weights prove this is genuinely closed.

For a positive-dimensional simplex with m=n+2 coordinates, the source takes the minimum a of all non-k weights. Its deformation at time s subtracts s*a from every weight, then adds m*s*a to the kth weight. Consequently each non-k weight stays nonnegative, the kth remains nonnegative, and the sum stays exactly1. The construction lands in the actual native simplex. Continuity follows through the native embedding into all weight functions and finite-min continuity; it is not a retraction field supplied as input.

At time0 this is identity. If the point is in the horn, its minimum non-k weight is zero, hence it is fixed at every time. At time1 an actual non-k minimizing coordinate becomes zero, proving membership in the horn. These are full-point formulas, with no chosen simplex metric or geometric chart premise.

### Spatial cutoff and two nested closed neighbourhoods

For a closed C contained in an open U of any normal space M, normality really chooses an open V with C contained in V and closure(V) contained in U. Urysohn's lemma constructs a continuous interval-valued function kappa equal to0 on closure(V), and1 outside U. The joint deformation uses simplex time s*kappa(x) and retains x exactly. Thus it fixes the entire horn and the whole smaller closed spatial neighbourhood at every time. At time1, a point outside U is on the horn, while a point inside U is already in the other spatial piece.

The closed-cover theorem applies this construction inside a second open W with closure(W) contained in the original U, and sets F=closure(W). It proves

```
C ⊆ V,  closure(V) ⊆ interior(F),  F ⊆ U,
D_1(simplex × M) ⊆ (horn × M) ∪ (simplex × F).
```

That last union is actually closed. The fixed set remains the horn together with simplex times closure(V). The theorem **does not claim that every point of simplex times F is fixed**, or that this is a strong deformation retraction onto the larger closed union. This distinction is explicit in the source and is correct for its intended closed-cover pasting consumer.

All spatial-coordinate equalities are literal physical values, not a homotopy of M. It therefore supplies a parameter precomposition for the proposed TheoremA pasting step; it does not move the underlying manifold or automatically prove the subsequent microbundle-germ consumer.

### Zero dimension and nonvacuity

`zero_horn_eq_empty` proves the zero-simplex horn is empty. The deformation producers require a positive-dimensional simplex, rather than incorrectly giving a retraction of a point onto the empty set. If a later all-dimensional consumer includes dimension0, its case still has to be supplied separately; this source does not conceal it in the positive-dimensional theorem.

The final actual four-dimensional instance uses the native space `Fin4 -> R`, its native norm and topology, the closed radius1 ball, and the open radius2 ball. It chooses an interior interval-simplex point with both weights1/2. At the spatial point with all four coordinates3, endpoint membership and unchanged spatial coordinate force a real simplex displacement. The witness is not an identity deformation or an empty-space example. No claim about a different Euclidean norm on R4 is required by the statement.

## Bounded check of the separate quantitative E-K plan

The unproved plan `edwards_kirby_periodization/NEXT_QUANTITATIVE_PRODUCER.md` was read as requested. Its clopen-image argument is valid **with the ambient Hausdorff condition made explicit**. For X compact, connected, nonempty and Hausdorff, an embedding of the closed cylinder whose interior restriction is ambient open and whose height error is less than delta has closed image. Every image point in the proposed middle strip has an interior preimage, because the two source endpoints map outside that strip. Thus image-intersect-strip is relatively open and closed, and is nonempty via h(0,x0); connectedness gives the whole strip. The stated numerical bound delta at most1/12 supplies the needed room. The actual torus X satisfies Hausdorffness. The plan's opening sentence had not explicitly listed it; this was sent to root as a premise clarification, not a counterexample to the intended torus application.

Uniform fibrewise strip **inclusion**, as opposed to a fibrewise frontier statement, gives parameter times strip inside the total image. This legitimately supplies an ambient open set in the joint parameter space. The lower-region equality B(Q) intersect W = Q intersect W follows from B being a genuine injective homeomorphism which fixes W; one direction alone would not follow just from identity values without injectivity. The proposed actual B is meant to be a homeomorphism, so no new desired-output assumption is needed.

The constants in the plan are consistent: for delta at most1/12 the open lower region and middle strip overlap, while a source coordinate t<14/3 yields image height below -13/4, hence below -3-delta. Such points cannot lie on the total relative frontier. The remaining frontier points are in the proposed region fixed by omega. The actual PL map, its invariance/containment properties and the actual invariance-of-domain application remain to be constructed. This bounded arithmetic/topological check is **not a proof** of the quantitative producer or E-K periodization.

No new mathematical branch, canonical promotion, horn-consumer completion, or E-K8 completion is claimed by this review.
