# Independent bounded semantic review: original open-end paths and regular four-dimensional arcs

Verdict: **PASS for the reviewed producers and their stated scopes.**

This is a nonauthor semantic review of the actual proof bodies, with inspection
of the already-successful compiler/axiom receipts. No compiler was run again,
no existing mathematical source was changed, and no Git/index or shared Engine
state was changed by this reviewer. Only this new review directory was written.

## Frozen reviewed candidates

- General exact-endpoint arc: `f70d8fb2b1c5c3dee56e2c7bf22359be17c528e3`,
  `research/git_codex/actual_four_dimensional_embedded_arc/`.
- Actual original open physical-end paths:
  `c4de597b24879567113273c518bdf233d72d1bc0`,
  `research/git_codex/actual_controlled_open_end_paths/`.
- Genuine four-dimensional loop supplier:
  `5ed432110ef05ee85102d3640d3be73f9f5476c3`,
  `research/git_codex/four_dimensional_embedded_loop_supplier/`.
- Direct original closed-tail/path prerequisites read at the source level:
  `ActualControlledClosedTailExhaustion.lean` (author `f05fec679c...`) and
  `ActualControlledEndComponentPaths.lean` (author `48f91a3d...`). These were
  accepted in the earlier controlled-finite-tail milestone; they were not
  independently recompiled or broadly reaudited here.

## Exact checked claim

`Poincare4D.ActualFourDimensionalEmbeddedArc.exists_regular_embedded_arc I4`
requires `[ChartedSpace H M]`, a genuine
`I4 : ModelWithCorners ℝ (Fin 4 → ℝ) H`, `[IsManifold I4 ∞ M]`,
`[T2Space M]`, `[I4.Boundaryless]`, `IsOpen D`, `p ≠ q`, and `JoinedIn D p q`.
It concludes existence of `γ : ℝ → M` with global smoothness, exact original
endpoint equalities `γ 0 = p`, `γ 1 = q`, image of `[0,1]` in the same D,
actual `InjOn γ (Icc 0 1)`, and actual nonzero `mfderiv γ t 1` on `[0,1]`.
There is no given smooth curve, immersion, embedding, correction operator,
framing, tube, or desired arc among its premises. The printed elaborated
signature in the actual final audit agrees with this reading.

## Interface findings

| Interface | Verdict | Evidence and mathematical reason |
|---|---|---|
| M4 × ℝ has an actual Fin5 model | PASS | `coordinateEquiv` is the genuine continuous-linear equivalence `(E4 × ℝ) ≃L[ℝ] (Fin 5 → ℝ)` obtained by product swap and `Fin.consEquivL`. `productModel` transports the product model; actual smooth-manifold and boundaryless instances are proved, rather than asserted as hypotheses. |
| n=5 engine applies to a real regular level and descends to M4 | PASS | `snd_not_isCriticalPointAt` proves actual noncriticality of the added coordinate. The supplier calls `exists_embedded_slices` at `(n,f,c)=(5,Prod.snd,0)` on M4 × ℝ. The output is proved to stay at added coordinate zero for every parameter. Projection injectivity and nonzero velocity use this zero-level identity; no arbitrary projection of an immersed 5D curve is presumed immersed or embedded. |
| Continuous path to periodic seed | PASS | The actual supplied path is composed with `(1-cos(2πt))/2`. Continuity, period one, exact samples p at 0 and q at 1/2, and whole range in D are each proved. No smoothness is inferred for the original path. |
| Free smoothing preserves D and sample neighborhoods | PASS | The relative smoother is applied with empty fixed sets, which is valid and does not leave an unproved relative regular seed. Compactness of the continuous periodic image gives a closed range. The explicit open diagonal relation `(V × V) ∪ (Aᶜ × univ)` forces the next value into V whenever the original value is in A. Intersecting range and two singleton relations independently preserves D and both endpoint neighborhoods. The embedded-approximation stage rebuilds its relation around the actual intermediate smooth loop; it does not assume arbitrary approximation relations compose. |
| Local correction exists on the actual general four-manifold | PASS | The original extended chart is transported to Euclidean L2 coordinates. A genuine smooth bump displacement has derivative norm bounded by 1/2; the global small-displacement inverse proof yields a diffeomorphism and smooth inverse. The existing partial-chart extension then produces an actual manifold diffeomorphism, compact support inside the prescribed V, and forward/inverse identity outside that same support. The final nearby-to-original correction is the inverse of the constructed original-to-nearby map. |
| Two endpoint corrections preserve D and exact endpoints | PASS | Hausdorff separation gives disjoint open endpoint regions, then supports lie in D intersected with the respective regions. The first support excludes the other sampled endpoint; the second excludes p. Hence their stated order restores both exact original endpoints. The preservation-of-D proof uses the actual inverse identity outside support: an image outside D would be outside support and its fixed inverse would force its preimage outside D. No unjustified forward-support implication is used. |
| Half-loop gives a genuinely embedded regular closed-interval arc | PASS | Modulo-integer injectivity of the corrected loop gives `s/2=t/2+k`; both interval bounds force the integer k=0. Global smoothness follows by composition with the genuine real scaling diffeomorphism t↦t/2. The derivative of that diffeomorphism is an actual continuous-linear equivalence; one-dimensional linearity and the nonzero velocity at 1 prove nonzero velocity of the composition, including endpoints. The proof does not flatten the endpoints. |
| Actual original closed-tail paths become open-end paths | PASS | The same original R supplies the actual filled compact exhaustion F and identities `S(k m)=(interior(F m))ᶜ`. The proof establishes the genuine buffer inclusion `(interior(F(m+1)))ᶜ ⊆ interior(S(k m))`, using that `(F m)ᶜ` is open and F m lies in interior(F(m+1)). The even subsequence plus the control at odd intermediate index provides paths in those OPEN previous-end sets. No closed tail is simply relabelled open. |
| Original endpoints/component hypothesis | PASS | The endpoints lie in the same next actual ambient retained component, exactly as stated. The preceding path theorem maps the actual component path through the original retraction and uses the original time-one StepControl and retraction equalities. No same-stage physical-end connectedness or π₀ injection is added as an assumption. |
| Actual original R → regular arcs in its literal Euclidean4 physical ends | PASS, addendum below | Newly compiled candidate `4ab2489da6e2699f2f8df858d2f046bde172b716` explicitly transports the smooth model and nonzero derivative back to the literal original Euclidean4 model, then internally supplies the SAME original cofinal j and produces both P and U end arcs. No desired path/curve/tube is an extra input. |
| Neat level feet, endpoint normal/tangent prescriptions, framed tubes, finite disjoint families | NOT PROVIDED | None is a conclusion of these sources. The ordinary open-region embedded arc does not by itself supply them. |
| Relative handle exchange, Whitney/DET, cancellation, proper product, original Poincaré | NOT PROVIDED | No completion evidence for these conclusions is present or inferred in this bounded review. |

## Reference correspondence and absence of hidden assumptions

I read the five new mathematical modules, their REPORT/TASK, the actual
four-dimensional product and loop-supplier proofs, the extracted engine's
actual isEmbeddedSlice/isEmbeddedOn definitions and terminal construction,
and the root's open-path and two direct predecessor proofs.

For `ReferenceSmoothLoopApproximation.lean`, all three claimed original
segments (132–189, 1541–1767, 1768–1868) are exact substrings of the local
source, including the original `omit [T2Space M]` binders. Their stored
segment hashes match the actual read-only original source segments. The
relative Euclidean patching and periodic cell-induction proof bodies were
read; the empty-fixed-set use does not add a hidden smooth seed.

For `ReferenceEmbeddedSlices.lean`, all fourteen provenance segments (two
actual definitions and twelve theorem proof segments) match the actual
reference source. The only two normalization changes are exactly the
explicit type-family argument replacements listed in
`REFERENCE_COMPATIBILITY.patch`. This is a scoped extraction provenance
check, not a library hash census. The terminal proof genuinely builds
embedded slices by finite cell induction and a periodic covering argument;
the supplied model applies that real n=5 theorem to the zero level. The
embedded-slice predicate contains nonzero velocity and genuine equality
modulo integer translations, not a weaker renamed condition.

I also read the original Lipschitz-perturbation and supported-point-motion
segments identified in `LOCAL_CORRECTION_PROVENANCE.json`, and checked the
new bump construction and chart-conjugation proof. The adaptation retains
the needed conclusions and drops only unrelated orientation conclusions.
Borrowed reference proofs retain reference attribution; their declaration
counts are not new mathematical originality credit.

The dependency direction is acyclic in the reviewed construction: original
reference helpers/engine → actual product model/supplier → free smoothing
and continuous-loop bridge; independent local correction and half-arc
helpers → final general arc. The original open-end path theorem is a
separate actual-data input supplier, with no import back from the arc
proof. No desired conclusion is passed back into its own producer.

## Actual compiler/axiom evidence inspected (no rerun)

Official Lean 4.35.0 successful receipts read:

- Arc scope: `ReferenceSmoothLoopApproximation-002`,
  `ContinuousLoopToEmbeddedLoop-004`, `LocalSupportedPointCorrection-004`,
  `RegularLoopHalfArc-002`, `ActualFourDimensionalEmbeddedArc-001`,
  and `Audit-001`.
- Loop scope: `ReferenceEmbeddedSlices-002`,
  `FourDimensionalProductModel-005`,
  `FourDimensionalEmbeddedLoopSupplier-002`, and `Audit-001`.
- Root open-path scope: `ActualControlledOpenEndPaths-001` and `Audit-001`.

Every listed receipt has exit code 0, stable source, current mathematical
source matching the actual successful receipt, and matching recorded log
and output object. This was checked only for this bounded list. The final
arc and open-path mathematical logs are empty. `RegularLoopHalfArc-002`
truthfully contains its unused-I4-section-variable warning; that is not a
proof defect and this review does not advertise an all-zero-warning build.

The owned-declaration audits actually enumerate all declarations by module
ownership, including private and generated names, recursively collect axiom
dependencies, reject owned axioms/unsafe/partial/implementedBy declarations,
and allow only `propext`, `Classical.choice`, and `Quot.sound`. Observed
coverage: new arc scope **54**; prior loop scope **64**; root open-path scope
**4**. Explicit #print axioms for the terminal claims report standard-three
only. Existing dependency objects were reused; no whole-repository fresh
build is implied.

## Acceptance boundary

Accept the genuine general regular-embedded-arc producer, actual-original
open-end-path producer, and the actual original Euclidean4-model consumer
reviewed in the addendum below, at their exact frozen signatures. No major
mathematical defect was found in these reviewed sources. Human-expert
semantic confirmation of the complete Freedman theorem has not been performed.

Reviewed at 2026-10-20T14:16:24.869511+00:00.


## Narrow addendum: actual original-model and both-end assembly — PASS

Reviewed only the new mathematical source
`research/git_codex/actual_original_regular_end_arcs/source/ActualOriginalRegularEndArcs.lean`
at author commit `4ab2489da6e2699f2f8df858d2f046bde172b716`, its successful
primary003 and Audit001, and the audit's own module-ownership enumeration.
The earlier 54/64/4-declaration scopes were not reread or rebuilt for this
addendum. This consumer was authored by root, not by this reviewer.

1. `exists_original_model_regular_arc` uses the actual continuous-linear
   equivalence `EuclideanSpace.equiv (Fin 4) ℝ` to transport the original
   Euclidean4 model to the exact Fin4-function model of the previously
   reviewed producer. Boundarylessness is proved from the actual range
   formula and surjectivity. Smoothness is transported back using the
   existing model-change equivalence theorem. For velocity, the actual
   identity-on-points diffeomorphism between the two models is composed
   with the produced curve. The real chain rule says that a zero derivative
   in the original model would give zero in the transported model,
   contradicting its actual nonzero velocity. It does not silently identify
   the two tangent-space representations.
2. `exists_original_controlled_regular_end_arcs R` obtains its single j
   internally from the already-reviewed actual open-end path producer.
   At each n, it uses the respective actual open set and actual supplied
   path to call the model-corrected producer. Both original bottom P and
   original open top U use the same R and SAME cofinal j. The final printed
   theorem retains only the honest distinct-endpoint and same-next-ambient-
   component premises; it adds no smooth curve, desired path, changed
   cobordism, tube, or framing hypothesis. The image-control conclusion is
   literal membership in the interior of the previous retained set.
3. `original_bottom_sigmaCompact` and `original_top_sigmaCompact` use the
   actual stored original compact exhaustion of W. Each compact covering
   set is the continuous image under the actual original retraction.
   Coverage uses the actual bottom/top section and the exact stored
   retraction equality at the selected original endpoint. No compactness
   of P/U, metric, chart covering, desired tubular neighborhood, or
   unproved properness of a retraction is inferred or required.
4. The new module imports the two prior producers; neither earlier
   producer imports this consumer. This closes the requested assembly
   without a circular producer/consumer premise.

Observed primary `ActualOriginalRegularEndArcs-003`: exit0, stable source,
source SHA `6b484efe56f50141f2346ab97604003e33c9ba993293a4bdf5031667c0774cd6`;
current source, log, and output object match that actual receipt. Its one
letI-style warning is retained honestly and is not a mathematical defect.
Observed `Audit-001`: exit0 and **ALL5** standard-three/safety PASS, including
the generated helper. The all-owned loop rejects owned axioms, unsafe,
partial, and implementedBy declarations and checks transitive dependencies.
Explicit #print axioms for the assembled arc and both compact-cover results
show only `propext`, `Classical.choice`, `Quot.sound`.

The general producer and actual-input supplier are therefore now connected
by a real compiled same-original-model consumer. This is still individual
regular embedded arcs from distinct endpoints with controlled image. It
adds no neat level-foot condition, prescribed tangent/normal, framed tube,
finite disjointness, relative handle exchange, Whitney/DET, proper product,
or original Poincaré completion. No further defect was found.

Addendum reviewed at 2026-10-20T14:30:18.846398+00:00.
