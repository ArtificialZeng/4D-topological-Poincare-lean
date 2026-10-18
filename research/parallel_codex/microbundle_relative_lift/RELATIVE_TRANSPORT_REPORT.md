# Genuine neighbourhood-relative normalized interval transport

**Author verification PASS**, official Lean4.35.0. New `RelativeConstantFamilyTransport.lean` is body-frozen at SHA256 `6e8d76c37629a563b5321d8b64754109314a00f937ef9fcc58ff6fd88d931e96`. The two supported-stage sources and the preceding four-source initial-face batch are unchanged.

## Exact actual output

Namespace `PunctureSmoothing.Microbundle`; one explicit public theorem `exists_relative_fixedOne_transport`.

Inputs are a finite-dimensional real normed model E, Hausdorff paracompact A, an actual microbundle η over A×I, a closed C⊂A, an open V⊃C, an arbitrary actual reference microbundle ξ over V, and a given genuine equivalence

```text
e : GermEquiv (pullback ξ fst)
      (pullback η (intervalNeighbourhoodInclusion V)).
```

There is no triviality hypothesis on ξ, and no cutoff, spatially relative global lift, desired neighbourhood, or relative finite-word identity is an input.

The theorem constructs an actual representative R:η→η covering `(a,t)↦(a,1)`; it fixes every actual point of R.source at time1. It additionally constructs an actual open U with C⊂U⊂V, such that at every z∈R.source with base a∈U, **for all original times t**, the actual restriction point `localFamilyPoint η V z` lies in `e.intervalRaiseLift (const1).source` and R(z) equals the physical value of that local transport. Source membership checks both e-inverse and e-at-time1 forward domains. Thus the prescribed formula is literally the normalized transport `e₁ ∘ eₜ⁻¹` on its real source.

This is not an assertion that the unnormalized given family eₜ itself is the global output, nor is time0 fixed in this theorem. Recovering a given family requires controlled6.4 inversion and compatibility with its initial map. Reversing the actual time parameter will give the corresponding normalized `e₀ ∘ eₜ⁻¹` form. Neither extension has been silently counted as part of this theorem.

## Concrete two-stage construction

The existing accepted absolute `exists_initialFace_transport`, applied to η and the identity homotopy of A×I, is combined with the literal composition and identity pullback equivalences. This gives a genuine global constant-family germ equivalence eabs for η. It uses no spatially relative lifting result and is therefore noncircular.

Normality is obtained from Hausdorff paracompactness of A. Three nested open sets are actually chosen by `normal_exists_closure_subset`: C⊂W₀, closure W₀⊂W₁, closure W₁⊂W₂, closure W₂⊂V. Two genuine Urysohn functions in [0,1] provide λlocal and λabs with:

* tsupport λlocal⊂V;
* λlocal=1 on W₁ and λabs=1 outside W₁, so max(λlocal,λabs)=1 everywhere;
* on U=W₀, λlocal=1 and λabs=0.

The first actual stage L is the previously proved supported transport from the given local e. The second is eabs.intervalRaiseLift λabs. Their actual representative composition has source

```text
L.source ∩ L.toFun⁻¹'(absoluteStage.source).
```

This is the entire required finite word, not a hypothesized finite-word certificate. Both changing-time projections are checked, and the maximum identity proves that the composite covers the full endpoint retraction. On U, the second stage is genuinely identity on its source because its threshold is0. The source-containment and exact value formula of the distinguished stage survive. The local λlocal=1 formula is converted to the constant1 stage by using e-inverse's actual projection equation, so no injectivity or domain statement is inferred from an untracked equality of germs.

At time1 both actual stages are fixed, proving whole-source endpoint preservation. The proof does not rely on compactness of C or on an incorrectly assumed paracompactness of an arbitrary open subspace V.

## Fresh evidence and inventory

`relative-stage-evidence/verification.json`: PASS, session75150 DONE0. Fresh complete source order: ConstantFamilyRaise, SupportedConstantFamilyRaise, RelativeConstantFamilyTransport. All three complete sources compile with zero diagnostics and warnings; 38 native compiled declarations including private/generated are audited, with 10 public declarations (6+3+1). Every transitive axiom is one of Classical.choice, propext, Quot.sound.

The one generated public constant in source2 is included. Complete source bodies, literal import headers including Init, actual module-loader objects and sidecars, cache provenance, commands/configs and before/after hashes are recorded. There are 5073 actual headers and 51764 unchanged tracked SHA256 entries. Three new objects are rebuilt in an empty evidence tree, excluding normal author objects. Accepted native/canonical prerequisites, including the independently accepted four initial-face sources, are reused read only. This is an author integration gate, not independent peer review or a whole-library rebuild.

Binding source inventory: `RELATIVE_STAGE_SOURCE_FREEZE.json`; new source metadata: `RelativeConstantFamilyTransport-source-freeze.json`. The earlier two-source gate remains in `supported-raise-evidence`.

## Scope relative to Lees A

Original p295–296 specifies neighbourhood germs near a full-dimensional closed locally flat M′, with simultaneous parameter-horn data. The present theorem genuinely supplies a one-parameter, spatial-neighbourhood-relative normalized transport, with support separation and composition already produced. It does not yet produce the unnormalized given-family map using initial compatibility, nor the full parameter-horn deformation and compatibility. It is not full Theorem A, immersion Theorem B, Lees immersion existence or open smoothing.
