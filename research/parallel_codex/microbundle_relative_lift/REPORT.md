# Actual initial-face microbundle homotopy lifting

Author verification **PASS**, official Lean 4.35.0. Four complete new sources are frozen; no canonical, reference, or earlier frozen Lean source was edited. This is an actual lifting producer, not an additional lifting certificate assumed by a consumer.

## Exact endpoint

Namespace `PunctureSmoothing.Microbundle`. For a finite-dimensional real normed model E, Hausdorff paracompact A, microbundles ξ over A and η over B, a continuous H:A×I→B, initial f₀:A→B with H(a,0)=f₀(a), and an actual `F₀ : BundleMapRepresentative ξ η f₀`, theorem `exists_initialFace_homotopyLift` produces

```text
F : BundleMapRepresentative (pullback ξ ContinuousMap.fst) η H
```

and both of the following actual controls:

* Every z in F.source over time zero satisfies F(z)=F₀(z.physicalTotalPoint).
* There exists a genuinely open U in the original total space, containing the entire original section and contained in F₀.source, such that every actual time-zero inclusion of x∈U belongs to F.source and F agrees exactly with F₀ there.

Thus the initial map germ is preserved on one produced neighbourhood of the whole section. No family lift, endpoint-compatible germ equivalence, or common total-space neighbourhood is an input.

## Construction

1. `FixedFaceIntervalLift` strengthens the actual canonical Milnor6.9 finite-word construction. Its stage representatives are produced from accepted local interval trivializations. They fix whole source fibres over time at least their raising threshold. Finite composition preserves time-one fibres. A second actual common-section-neighbourhood construction guarantees each applicable word is defined before its fixed-point property is used in pasting.
2. `GermEquivalenceControl` proves that the actual6.4 open restriction can be made into a germ equivalence whose source is contained in the original identity-base representative source and whose values equal that representative there. The empty-total branch is proved, not excluded. This avoids assuming that an opaque chosen equivalence preserves the desired values.
3. `InitialFaceTransport` reverses the interval in the literal pullback subtype. Conjugating the fixed-one lift produces a fixed-zero lift. Square pullback, controlled6.4, inversion and literal pullback-composition equivalence give transport from the initial constant family into H, keeping each physical point on its time-zero source.
4. `InitialFaceHomotopyLift` pulls F₀ back to the constant family, composes this transport, and projects the actual target pullback to its physical total space. The common original neighbourhood is the intersection of F₀.source with the preimage of F.source under `initialTotalMap ξ`; openness and whole-section containment are proved.

## Frozen source order and hashes

| Order | Source | SHA256 | Explicit public | Native public |
|---|---|---|---:|---:|
|1|FixedFaceIntervalLift.lean|bd3acdbde629d421cd5ed48cdc1ab289d6dd8dd02764de00cd980e4fab92e671|2|2|
|2|GermEquivalenceControl.lean|b73630a12cb0fd46d45c10a7e8a9d3e5c086704c3968fe01251a941d4210cf31|1|3|
|3|InitialFaceTransport.lean|d62a2eee59925680e210e0839d035395c0a8ad3f7e658471d8dd84b2b0beb96c|2|2|
|4|InitialFaceHomotopyLift.lean|b431c7d1d19d3e159b56a75c9e9f494493b5dac68913ce52878769f68834ec7c|2|2|

The additional native public declarations owned by source2 are `OpenPartialHomeomorph.ofContinuousOpenRestrict.congr_simp` and `Homeomorph.empty.congr_simp`. They are included rather than silently discarded. `SOURCE_FREEZE.json` separately records the written and compiled census. No Lean body changed after the successful gate.

## Evidence

`bundle-evidence/verification.json`: PASS, fresh4 complete sources, zero diagnostics or warnings per source, native census32 constants including private/generated and public9. Every transitive axiom is in `{Classical.choice, propext, Quot.sound}`. The exact official compiler identity and commands are recorded there. Actual recursive import headers include implicit Init:5071. The51749 tracked source/config/cache/sidecar hashes agree before and after. See `real-headers.json`, `actual-loader.json`, `cache-reuse.json`, `compiled-declarations.json`, `public-declarations.json`, individual complete compile logs and `all-declarations.log` in the same evidence directory.

Own normal development objects were excluded; all four new objects were built in the fresh evidence tree. Accepted normal canonical/reference/package prerequisite objects were reused read only, including their recorded loader sidecars. This is an author integration gate, not independent review and not a whole-library rebuild. Root is independently reviewing the four-source result. Root already independently accepted the first fixed-face source; this report does not count that as independent acceptance of the remaining three.

## Scope boundary

This result supplies the initial-parameter-face version of microbundle-map homotopy lifting. It does not yet preserve an independently prescribed whole family on a neighbourhood of a spatial closed subset, nor lift a prescribed parameter horn while simultaneously preserving that family. Therefore it is not the full Lees Theorem A Kan-fibration result. The original theorem's actual neighbourhood-germ input and its remaining concrete next producer are reviewed in `NEXT_RELATIVE_CONSUMER.md`. No immersion existence, open smoothing, relative Lees Theorem B, or original4D endpoint follows merely from this batch.


## Root independent review and canonical promotion

Root subsequently read all four complete sources and independently rebuilt them. `bundle-root-independent/verification.json` records PASS: fresh4, zero source diagnostics, all32 compiled constants/9 public, standard three axioms only, and unchanged tracked hashes. The root reviewer authored none of these four sources.

All four were promoted with import substitutions only to `stable435/formal/Poincare4D/Freedman/Smoothing/Microbundle/` and imported by the actual umbrella. `integration/verification.json` records fresh4 plus umbrella, all13,470 compiled constants in583canonical modules, standard axioms, prior579sources unchanged. The integration postprocessor initially retained an obsolete requirement that the unchanged reference CoveringAtlas be fresh; all Lean jobs had already passed. `finish_promotion.py` corrected that loader expectation against the recorded actual cache path without changing proofs or inventing a rerun. The correction is explicit in verification metadata.

Ordinary default official Lean4.35.0 Lake build passed5,389jobs, zero errors/zero sorry warnings. Its982warnings are975module-system advisories and7existing reference warnings. Evidence: `integration/lake-build.json`. Old prerequisites were reused, not entirely rebuilt. Full relative TheoremA, immersion realization, S2 and the original Poincare result remain open.
