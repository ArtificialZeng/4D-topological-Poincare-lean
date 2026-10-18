# Independent semantic cross-review of the direct microbundle batch

Reviewer: cell_stretching. The six sources listed in `CROSS_REVIEW_SOURCES.json` were written
by the other authors. I read their entire bodies, including private helpers, and the actual
Mathlib compact-uniformity/connectedness and reference IOD interfaces used in 6.4. This is a
semantic cross-review; root performs the unified fresh whole-source/all-declaration gate.
No source was edited and no expensive whole-closure hash gate was repeated for this review.
My own `MicrobundlePullback` and `PullbackBundleMaps` are not counted as independently reviewed
sources here.

## Conclusion

No mathematical blocker, hidden final isomorphism assumption, or vacuous proof was found in
the six reviewed sources. Milnor 6.4's openness and 6.6's common section neighbourhood are
actually produced. The important remaining distinction is between these producers and the
still-needed local trivializations/finite subdivision and full interval retraction lift.
`IntervalLiftConsumer` is correctly conditional on that concrete lift.

## ParametricOpenEmbedding.lean (151 lines)

Lines 16–97 prove the substantive open-image statement. The base `B` is an arbitrary
topological space. The fibre `E` is a finite-dimensional real normed vector space; no local
compactness, separation, manifold or Euclidean assumption is placed on `B`.

At a source point the proof takes a product rectangle and an actual closed ball in its fibre.
Fibrewise injectivity excludes the centre image from the compact sphere image. Joint
continuity, not merely separate pointwise continuity, is used to get a uniform positive
boundary-image separation for nearby base parameters. This correctly applies
`IsCompact.eventually_forall_of_forall_eventually` in Mathlib `Topology/Compactness/Compact.lean:459`:
its hypothesis quantifies neighbourhoods in the whole product `(b,y)`, and the source supplies
exactly that by continuity at every `(b₀,y)`.

Slice IOD yields openness of the image of the smaller open fibre ball; compactness closes
the image of its closed ball. The uniform boundary separation excludes any additional closure
points in a target ball. The actual target ball meets the open image at the moving centre,
and its preconnectedness forces whole-ball coverage via
`IsPreconnected.subset_of_closure_inter_subset` (`Topology/Connected/Basic.lean:434`). This is
the genuine argument producing openness; no stable image coverage or openness is supplied as
data. Zero-dimensional fibres also cause no defect: the sphere may be empty, while the centre
and connectedness argument still applies.

The called reference IOD theorem has exactly finite-dimensional equal-rank source/target,
open domain, continuity-on-domain and injectivity hypotheses
(`DifferentialGeometry/Topology/InvarianceOfDomainManifold.lean:19`). Its imported Brouwer
instance is a proved instance (`Topology/FixedPoint/Brouwer.lean:30`), not a missing theorem
assumed by this new statement. This review does not re-audit that already accepted reference
proof closure.

Lines 101–151 correctly derive full-space and open-domain open embeddings. The open-domain
version treats the actual restricted source and every relatively open subset; it does not
infer anything about the arbitrary global function outside that source.

## BundleMapRepresentatives.lean (192 lines)

The structure at lines 22–31 defines an actual representative on an open neighbourhood of the
whole section. Continuity/projection/fibre-injectivity are required only on that source.
They are the defining properties of a Milnor bundle map-germ representative, not assumptions
that it is an isomorphism or local homeomorphism.

Composition at lines 62–83 really shrinks to `F.source ∩ F⁻¹(G.source)` and proves all
intermediate-domain conditions. It does not require an injective base map. The separate
`injOn_of_injective_base` (85–90) is used only where its extra hypothesis, notably identity
base, is satisfied.

`toGermEquivOfOpen` (112–130) is explicitly a conditional helper. It does not itself prove
Milnor 6.4. The actual identity-base theorem below in the next file supplies its openness
input. The empty total-space/base/target cases are validly derived from section and projection,
not assumed inhabited without justification.

The genuine pasting producer (135–189) calls the common-neighbourhood theorem, defines an
actual map there, and fills its global off-source values using the target section. For fibre
injectivity it chooses one cover index containing the common base point and compares both
points with that same local representative. This proves injectivity on the entire new source
inside that fibre, not just locally at its section point.

Its local closed-cover data, local fibrewise injections and open pairwise agreement domains
remain explicit inputs. It does not by itself construct those data from arbitrary microbundle
local charts or prove a global homotopy theorem.

## BundleMapLocalEquivalence.lean (123 lines)

The private chart proof (18–57) imposes the genuine source and target chart domains. Its domain
`D=c.target ∩ c.symm⁻¹Q` is open; the conjugated map is continuous there, covers the identity,
and is fibrewise injective. The actual image identity
`F''Q = d.source ∩ d⁻¹(k''D)` is proved in both directions, so no distant output points or chart
branches are silently added.

The public theorem (68–109) builds one open union of these pieces, contains **every section
point**, and proves its full restricted map open on **every open subset**. Only a genuine
shrinking of the original representative is used. The construction does not assert openness
on all of its old source or on the entire representative total space.

`toGermEquivOfIdentityBase` (115–120) chooses this proved neighbourhood and feeds it to the
conditional helper; it has no openness or final germ equivalence argument. Thus this is the
actual producer needed for Milnor 6.4. Its finite-dimensional real fibre restriction is
explicit and suitable for Euclidean-rank microbundles.

## BundleRetractionLift.lean (96 lines)

The lift (21–57) is a correct operation **given** an actual whole-base germ equivalence
`g : GermEquiv ξ (trivial E B)`. It maps the original chart coordinates by
`(b,v) ↦ (r b,v)`. Its new source includes the actual target-domain test
`(r(projection x),snd(chart x)) ∈ chart.target`, essential because the chart target need not be
the whole product. Whole-section membership follows from the target's genuine zero-section
membership at `r b`. Source openness and continuity follow on exactly this domain.

Fibre injectivity is valid even when `r` is not injective: the two points already have the same
old base, so the old chart's first coordinate agrees and equality of lifted images forces
equality of its second coordinate.

The fixed-base lemmas (71–94) establish actual pointwise identity on the original chart source,
not merely identity of germs. **Scope warning:** this file does not manufacture the input
whole-base trivialization from a single microbundle local chart. Applying it in 6.7/6.8 requires
an actual trivialization of the relevant restricted base, with the actual subtype/transport
maps. That is a remaining consumer obligation, not a defect in this conditional operation.

## LocallyFiniteGermPasting.lean (115 lines)

Lines 20–65 construct the common neighbourhood: the bad sets
`π⁻¹(C_i) \ V_i` and `π⁻¹(C_i∩C_j) \ W_ij` are closed and locally finite, the latter by the
finite product of the locally finite index sets near each base point. Their union is closed;
its complement is open, retains the whole section, and enforces every applicable local and
pairwise domain condition. No pre-existing common neighbourhood is assumed.

Lines 70–113 pull the closed cover back to that actual open neighbourhood and use actual
agreement to construct `Set.liftCover`. Continuity follows from the locally finite closed-pasting
lemma. The target may be arbitrary and no countability/separation assumption is secretly used.
The cover and overlap-germ data themselves are explicit inputs. This proves 6.6's actual
pasting step, not the existence of those inputs in the later homotopy application.

## IntervalLiftConsumer.lean

The endpoint map uses the genuine retraction `(a,t) ↦ (a,1)`. The square `r∘i₀=i₁` is literal.
The composition-germ identifications are in the correct directions: composite endpoint zero
→ nested pullback zero → nested pullback one → composite endpoint one. `L.pullback` followed
by the proved identity-base local-equivalence producer gives the middle equivalence.

The time-first Mathlib homotopy is correctly converted to a base-first family by swapping
coordinates, and the two endpoint equalities use the actual homotopy equations.
The final contraction proof composes original ξ → identity pullback → constant pullback →
trivial germ with the correct orientations.

The interval-retraction representative `L` remains an explicit input throughout. The last
universal-lift hypothesis is not vacuous: contractibility supplies an actual contraction to
which it is applied. These declarations are valid conditional endpoint consumers, not an
unconditional proof of S1, Theorem 3.1 or Corollary 3.2.

## Concrete 6.8 reuse / next consumer

Milnor printed pp.67–68 was read directly from the archived scan. Native Mathlib already supplies
`exists_monotone_Icc_subset_open_cover_unitInterval` in `Topology/UnitInterval.lean:485`.
It returns `t : ℕ → I`, `t 0=0`, monotonicity, eventual constancy at 1, and containment of every
closed segment `Icc(t n)(t(n+1))` in one member of the given actual open cover. It uses the proved
Lebesgue-number lemma. No new mesh/subdivision infrastructure is necessary.

The actual 6.8 producer should obtain rectangles `V_t×J_t` from original local charts along
`{b}×I`, choose a finite subcover in time, and take the finite intersection of their base
neighbourhoods. Each resulting closed subinterval pullback is genuinely trivial by the selected
original chart. This is now assigned to `IntervalLocalTriviality.lean`; these data must be
constructed rather than supplied as a hypothesis.

Geometry's proposed 6.7 endpoint is an actual closed two-piece retraction-cover producer:
closed `C₀,C₁` cover a base, `r` fixes `C₀`, `range r⊆C₀`, `r(C₁)⊆C₁`, and actual restrictions to
both closed pieces are trivial. On `V×Icc(0)(t(n+1))` take the split at `t n` and `r=min(time,t n)`.
This supports finite induction, including repeated subdivision values. The actual subtype
pullback compositions/identifications must be consumed explicitly; range equality is not a
substitute. No new definitions or unproved 6.7 producer are introduced by this review.


## Additional Milnor endpoint pre-review: GlobalIntervalLift / MicrobundleHomotopy / ActualMilnorConsumer

Status: complete semantic pre-review of the three current candidate source bodies, before the author's final compile/freeze notification. No proof or shared environment was edited. Final hashes must be checked again if the author changes the candidates. This is not a fresh-compile acceptance or an independent whole-batch gate.

### `GlobalIntervalLift.lean`

- Lines 21–39: `compose_raise_eq_one` is a finite word computation. Every base map preserves the original base coordinate. Once one factor raises time to `1`, every subsequent max stays `1`. It does not assert commutation of total-space lifts or use an infinite composition.
- Lines 50–60: the chosen linear order is on the index type `ι`, for sorting finite sets only. In the final instantiation `ι = A`, this does not replace the original topology on `A`, add an order topology, or use any topological compatibility of that classical order. The subordinate max functions and locally finite closed control cover are genuinely produced by the earlier native paracompact constructions.
- Lines 62–70: off the closed support, a stage's λ is zero, so the actual whole-fibre fixed-point clause of `exists_intervalRaise_lift` applies on that representative's source. It does not claim arbitrary values outside the source are fixed or continuous.
- Lines 71–94: pulling the closed cover back by `Prod.fst` retains local finiteness. The near-one subordinate function at each point belongs to the active support and hence to each controlling finite set covering that point. The exact ordered filtered words on overlaps agree; intermediate factors preserve the base coordinate, which is the needed invariant for safely deleting inactive factors. `exists_pasting_of_filtered_words` then constructs the common actual open section neighbourhood via the earlier locally finite bad-set deletion; it is not assumed.
- Lines 99–105: the final public producer obtains every cylindrical restriction's triviality from the proved 6.8 theorem, so its statement has no remaining interval lift, local trivialization family, infinite-composition certificate, or ordinary-bundle representation hypothesis.

### `MicrobundleHomotopy.lean`

- The 3.1 theorem applies the new genuine 6.9 producer to the actual subtype pullback along the base-first homotopy family. The existing endpoint consumer pulls the same representative back along time-zero and time-one, applies the actual 6.4 identity-base local equivalence, and uses the genuine pullback-composition germ identifications.
- The 3.2 theorem uses the contraction supplied by `ContractibleSpace` and the now-produced interval lift. There is no residual lifting assumption. It yields a germ along the entire section, not a homeomorphism of the whole representative total space and not a smooth structure.
- Its hypotheses are finite-dimensional real normed fibre, Hausdorff paracompact base, and contractibility for 3.2; no ordinary-bundle/Kister representation is hidden in the statement.

### `ActualMilnorConsumer.lean`

- Lines 17–29 use exactly the original Hausdorff topological four-manifold and original homotopy equivalence with `Sphere4`. The existing canonical contractibility theorem applies to the literal complement subtype `{p}ᶜ`; the existing compactness consequence of sphere homology gives second countability. The inherited open-submanifold atlas gives local compactness, and the native manifold metrization theorem yields metrizability and hence paracompactness. The subtype topology is unchanged.
- The actual tangent microbundle remains `actualPunctureTangent p`: original diagonal section and first projection, not an unrelated product representative. The existing `actualPunctureTangent_eq_for_any_atlas` also confirms that later atlas choices do not change its representative germ data.
- The final endpoint uses `actualPunctureTangent_isTrivial h p` to discharge only the previous contractible-trivialization argument. The substantial noncompact rank-four smoothing implication and the bare actual proper-product theorem remain explicit full theorem arguments. It neither constructs that smoothing nor proves the proper-product theorem, and therefore does not itself close the original four-dimensional theorem.

No semantic blocker found in these three candidate bodies. Their author's final zero-diagnostic compilation and the parent whole-batch all-declaration gate remain separate requirements.


### Final semantic acceptance (supersedes the candidate-status warning above)

The three complete final bodies have now been re-read and their current SHA256 hashes match the parent `SOURCE_FREEZE.json`. The three actual author run records in `development/*.run.json` were inspected: official Lean 4.35.0, exit 0, zero diagnostic bytes for every source. Full mechanical independent fresh/all-constant validation is being performed by geometry; it was deliberately not duplicated here.

- `GlobalIntervalLift.lean`: final SHA256 `e04426694a6f26355e348d152f071f010d65d4fc32a2e1ab016837ef0e901c37`. The hash-bound body at the pre-review census already contained the explicit `(x := p.1)`, explicit `sort (· ≤ ·)`, and corrected branch-bound variable. The exact remaining diff adds only `omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in` to the intermediate theorem that is given actual local cylindrical trivializations. This weakening is mathematically valid: construction and pasting of the representative do not require the finite-dimensional local-equivalence theorem once those trivializations are provided. The unconditional 6.9 producer still retains both real-linear/finite-dimensional assumptions through the actual 6.8 producer. No topology or order-topology instance was changed.
- `MicrobundleHomotopy.lean`: final SHA256 `dc8e1d158337466e26e4ea3c4910ca47d48029b313dfff42d838105b25d7ee0c`, byte-for-byte unchanged from the pre-review census. The final 3.1/3.2 statements have no residual interval-lift premise.
- `ActualMilnorConsumer.lean`: final SHA256 `a56342f069c329e8fbc08a75085f53a514eb4f4694a623d6c5b8c47dd1dc0bcf`. The exact diff changes `letI` to `let` for the five constructed proof-local instances and the four type-level selected-atlas lets. These are elaboration/linter changes; the actual instances, selected atlases, underlying subtype topology, and two residual theorem arguments are unchanged. The complete final body was re-read, not merely hash-checked.

The exact hash-verified semantic diffs are `development/GlobalIntervalLift.lean.semantic-review.diff` and `development/ActualMilnorConsumer.lean.semantic-review.diff` (the unchanged middle source has an empty diff). The explicit record `development/MILNOR_ENDPOINT_FINAL_REVIEW.json` binds this final semantic acceptance to all three frozen hashes and inspected author run records.

**Final semantic review: ACCEPT, no blocker or requested proof correction.** This is acceptance of the three non-author source bodies and their stated scope. It does not claim that this reviewer independently recompiled the whole 18-source bundle, or that noncompact smoothing, the bare proper-product theorem, or the original four-dimensional endpoint have been proved.
