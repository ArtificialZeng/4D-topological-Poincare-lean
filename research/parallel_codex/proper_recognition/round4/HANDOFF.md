# Same actual W: verified hypotheses and one conditional proper-product consumer

**Author fresh PASS: two new complete sources / all six public declarations.** Only `propext`, `Classical.choice`, and `Quot.sound` occur. No previous proof was recompiled. All earlier files remain unchanged.

The unconditional new package endpoint is

```lean
Poincare4D.ActualProductConsumer.exists_actual_W_package h p
```

in `ActualWPackage.lean`. It takes only the original `[TopologicalSpace M] [T2Space M] [ChartedSpace Euclidean4 M]`, `h : M ≃ₕ Sphere4`, and specified `p : M`.

## Actual package, with no new geometric premise

The proof calls **the same** `ProperCobordism.exists_actual_proper_capped_cobordism h p` from round three, once, and keeps that witness U and the literal `W = CappedCylinder U`. Converting U to `TopologicalSpace.Opens P` changes neither the subset nor the topology (`P = ({p}ᶜ : Set M)`). It proves/retains:

- U is nonempty and open, with the original closed embedded `Disk 4` whose interior image is exactly U.
- `Nonempty (U ≃ₜ Euclidean4)`, constructed from the actual partial chart's source/target equalities, `φ.toHomeomorphSourceTarget`, and native `Homeomorph.unitBall.symm`. No cap homeomorphism is a premise.
- `ContractibleSpace W`: the actual bottom inverse r, bottom inclusion, and the two proved inverse homotopies define a genuine ordinary `W ≃ₕ P`; canonical puncture contractibility transfers through it.
- `SimplyConnectedSpace W` from the native contractible-space instance.
- Canonical `SimplyConnectedAtInfinity W`, by the independently verified `simplyConnectedAtInfinity_of_proper_domination` with **X=W, Y=P, f=r, g=bottom, H=the actual W-side inverse homotopy**. Both maps and the whole H are proper. Its target SCI is the canonical original-puncture theorem under h,p.
- Both actual proper end inverses and all four proper whole-cylinder inverse homotopies are retained verbatim. `CappedEndEquivalences` only abbreviates this existing conjunction of explicit existential witnesses; it introduces no new assumption into the package theorem.

This closes the earlier transport obligations for W's contractibility, SC and SCI. It does not prove smoothing or a product theorem.

## Single actual product consumer

`ActualProductConsumer.lean` has exactly one original-endpoint consumer:

```lean
Poincare4D.ActualProductConsumer.poincare_of_actual_smoothing_and_proper_product
```

The extra inputs are plainly named parameters, not axioms or installed geometric instances:

1. `smoothing`: existence of a chosen `c : ChartedSpace Euclidean4 P` with `IsManifold (𝓘(ℝ,Euclidean4)) ∞ P` **for c on the SAME existing topology of P**. The arbitrary original topological atlas is not asserted smooth.
2. `product`: the missing proper five-dimensional product statement, specialized to the literal capped construction over this actual P and an open cap U. It receives the actual proved hypotheses listed below and must return the explicit two-end product specification.

The consumer obtains U,W and all topological facts from `exists_actual_W_package h p`. Under the selected smooth atlas c, it installs the native open-subspace atlas on U and the independently reviewed inherited capped atlas on the SAME W. It derives smoothness of U by the open-subspace instance and of W by `CappedBoundary.isManifold_capped`.

It then supplies the product function:

- smooth P, its induced smooth U, and inherited smooth W;
- W's second countability, derived from canonical compactness/second countability of the original M;
- the proved simple connectivity and canonical SCI of W;
- both already constructed proper end equivalences, including all full homotopies;
- the **native** boundary equality `boundary W = range bottom ∪ range top` under the selected atlas;
- disjointness of the two end images;
- the native side boundary difference is empty;
- the verified real finrank `4 + 1 = 5` of the product model.

The boundary, disjointness, empty-side and dimension facts come directly from the independently checked `CappedBoundary` source. They are not new certificate fields. No smooth standardness of U is needed or assumed: its Euclidean homeomorphism is topological, which suffices for the final conclusion.

The source does not import `ProperRecognitionConsumer` and does not ask for an abstract recognition function on arbitrary P. It feeds the actual W and its proved hypotheses to the explicit missing proper-product input.

## Exact product specification and source-contract limit

`EndRespectingProduct U` is exactly

```lean
∃ e : W ≃ₜ P × unitInterval,
  e '' range (bottom U) = univ ×ˢ {0} ∧
  e '' range (top U) = univ ×ˢ {1}
```

These are **setwise face equalities**. The specification fixes no boundary parametrization pointwise. Both end components are identified explicitly.

`capToBaseOfProduct` uses the exact top equality to restrict the homeomorphism:

```text
U ≃ range(top) ≃ e '' range(top) = P×{1} ≃ P.
```

The first equivalence comes from the literal top inclusion's embedding, proved by its continuous projection composite with the actual subtype embedding. The final equivalence is the explicit height-one slice. A mere homeomorphism of total spaces is never silently restricted to an end.

Composing the inverse `P ≃ U` with the constructed `U ≃ Euclidean4` gives the actual puncture homeomorphism. Canonical compactness of M and the existing `nonempty_homeomorph_sphere_of_euclidean_puncture` then give the **conditional** original conclusion `Nonempty (M ≃ₜ Sphere4)`.

**Source reading:** re-read the supplied `freedman1982.txt` at printed p.365 preview of Theorem 10.3, p.366 Corollary 1.2, and printed p.435 full Theorem 10.3. The full printed theorem says the smooth simply connected proper 5D h-cobordism, SCI and with any given side product, is homeomorphic to `V × I`, extending the side product. It does not spell out our two face-image equalities in that sentence. Corollary 1.2 uses the proper-product conclusion for its actual cap construction to identify the end spaces.

**Precisely unresolved adapter:** this consumer requires the explicitly end-respecting product formulation above. It is more explicitly boundary-marked than the bare printed total-space wording, but weaker than a pointwise marked-bottom formulation. This run does **not** prove that an unmarked total-space statement implies those two face equalities, or claim that the displayed function type is a verbatim transcription of Theorem 10.3. A proof of the end-respecting form, or a proved boundary-invariance/connected-component adapter from the unmarked form, is still needed before that source theorem can be consumed. If the source product is given with the two faces interchanged, orienting the interval is a further elementary adapter; it has not been silently performed here.

Thus there is no fake unmarked-product theorem and no unconditional Poincare claim. The exact missing specification is exposed for the coordinator's direction audit.

## Build and provenance

Reproduce from this worker directory:

```sh
python3 round4/verify.py
```

The gate empties only `round4/objects/`, compiles **only** `ActualWPackage.lean` and `ActualProductConsumer.lean`, and queries all six public declarations in `round4/AxiomAudit.lean`. Both complete source compiles have zero diagnostics/warnings. The root's completed independent round-three review (`actual_proper_cobordism_peer_review`, fresh4/all19 with fourteen previously reviewed dependencies) is reused rather than rerun. Reviewed `ProperEndTransport` and `CappedBoundary` objects are reused likewise.

`evidence/reviewed-prerequisite-provenance.json` records all 20 selected independently reviewed research objects, their current object hashes, source hashes matched to independent freezes, historical object-hash matches where recorded, and the successful review records. `evidence/old-cache-reuse.json` records every selected package/reference/canonical/toolchain and research object. `evidence/environment.json` has the exact prefix order. No author research object path is selected; all research dependencies come from independent peer-review output directories.

The gate also checks unchanged source/configuration/control records, selected cache hashes, the frozen hashes of 118 earlier files, absence of forbidden proof tokens, complete import resolution, and the six explicit axiom queries. `source-freeze.json` binds the two new source versions. Imported libraries and reviewed dependencies are reused, **not** described as freshly rebuilt by this round. Independent review of these two new sources remains separate.

All writes are confined to `round4/`. No preceding proof/evidence/output, reference, canonical source or project configuration was changed. No agents, extra terminals, background workers, commits, pushes or publication were started.

## Remaining obligations

- Compatible smoothing of the actual puncture is an explicit unproved input.
- The end-respecting proper five-dimensional product theorem is an explicit unproved function argument.
- The exact source-to-end-matching adapter described above is not proved.
- Casson standardness, DET and the deep actual proper h-cobordism proof remain unproved here.
- Root independent review of the new round-four sources remains.

`full_original_theorem_proved=false`; `submitted=false`.
