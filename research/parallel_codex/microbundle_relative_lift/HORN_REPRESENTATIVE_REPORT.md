# Horn / spatial representative extension — AUTHOR FINAL PASS

Source: `HornRepresentativeExtension.lean`, SHA256 `36b096c012a4d0dafc37b504f33bfb4108e425114d6c3cad348b5f40c4daa07b`, 590 lines. The complete official Lean 4.35.0 compile completed with exit0 and zero diagnostics in development run58564. Source is frozen. Author gate28611 completed exit0: `horn-representative-evidence/verification.json` is PASS. Both complete sources freshly rebuilt with zero diagnostics/warnings; native all109 compiled constants (including private/generated), 21 public total, with 76 compiled / 8 public in this new source, only the standard three axioms. There are 6207 actual recursive headers including Init and 61636 tracked source/config/cache/sidecar hashes unchanged. No independent review is claimed here.

## Actual endpoint

Namespace `PunctureSmoothing.Microbundle.HornSpatial`. Public theorem `exists_horn_representative_extension` (line441) takes:

* any normal spatial space M and actual closed C contained in open U;
* actual microbundles ξ over M and η over Q, with their original total-space topologies;
* a genuine representative Ψ on the actual source pullback over horn×M and a genuine representative Φ on the source pullback over Δ×U;
* their genuine open overlap pullback germ O₀, containing the entire overlap section, on which both actual source memberships and physical target values agree.

It constructs V open containing C with V⊂U, a continuous actual base map f:Δ×M→Q, and a genuine representative R from the actual pullback of ξ by the spatial projection to η over f. For **every** z in the entire actual R.source, if its parameter lies on the horn, the same physical source point lies in Ψ.source and R(z) equals Ψ there. If its physical base lies in V, the same physical source point lies in Φ.source and R(z) equals Φ there. The original parameter and physical point are retained; source membership is part of the output, not just a pointwise equality of total arbitrary functions.

The parameter simplex is literally the native `Convexity.StdSimplex ℝ (Fin(n+2))`; the theorem covers positive-dimensional horns with k:Fin(n+2). It makes no empty-horn Δ⁰ extension assertion. The previous geometry source explicitly proves the Δ⁰ horn empty.

## No strengthened overlap or global-map input

`exists_ambient_overlap_germ` (line93) constructs an ambient open O⊂Δ×T from **any actual open O₀ in the overlap pullback subtype**, with exact iff for all horn parameters and physical points over U. Its proof first constructs the explicit overlap-total homeomorphism to `{(p,x) | p∈horn ∧ ξ.projection x∈U}`, then applies induced topology. Thus the ambient compatibility set used internally adds no global section-domain assumption.

Private `glue_closed_representatives` (line263) is a real producer. It derives equality of the two base maps on their intersection by evaluating the actual representatives at their shared section and applying the target projection. It constructs the continuous base map on the two closed pieces by the finite closed-cover theorem, recovers each original representative's real ambient-open domain by the explicit restriction-total homeomorphism, and invokes accepted microbundle 6.6 representative pasting. A **second** actually produced common section neighbourhood restricts the result so every applicable original source membership is retained, as well as physical values. There is no desired map or desired common global domain among its inputs.

## Same-spatial endpoint consumption

The frozen `HornSpatialDeformation.exists_closed_horn_spatial_deformation` constructs V,F,D with closure V⊂interior F⊂F⊂U. Its endpoint lands in S₂=(horn×M)∪(Δ×F), fixes horn and Δ×closure V, and leaves the M-coordinate unchanged at every time. The new source constructs the genuine representatives on the two closed pieces of S₂ from Ψ and Φ, and pastes them there.

Finally `rebaseRepresentative` precomposes the actual pasted representative with the **same actual endpoint**, retaining each original physical fibre point. The identity pr_M∘D₁=pr_M is proved and used; no source-space transport or base injectivity is assumed. Fibre injectivity follows on fixed-base fibres even though the parameter retraction need not be injective. The two genuine fixed-set formulas yield the output agreements on the horn and smaller V. The larger closed S₂ is intentionally not claimed fixed.

## Faithfulness / nonvacuity

The previous source supplies an actual nontrivial four-dimensional geometric instance, including a point moved by the native Δ¹ deformation. Representative compatibility is also nonempty: for η=ξ and the original spatial projection base maps, `pullbackProjectionRepresentative ξ _` has source=univ and returns the original physical source point. On the overlap, both literal values are that same point, so O₀=univ satisfies every compatibility input. No assumed desired full extension is needed to instantiate this example.

## Precise limit

This is the substantive representative-level horn/spatial extension in the Theorem A argument on Aarhus printed pp295–296. It does not itself define the full germ simplicial sets, their restriction maps, or a native Kan fibration statement. A final packaging/identification consumer still has to relate the original formal-mersion simplices and germ equality to these actual representative inputs. It is not an immersion-realization theorem or Theorem B, and it does not prove noncompact smoothing S2. In particular, parameter precomposition depends on the spatial point; it is valid for these fibre-injective microbundle maps, but no derivative preservation of genuine immersion families is asserted.

## Dependencies and validation boundary

Only two imports: the frozen Mathlib-only native horn geometry and canonical `Poincare4D.Freedman.Smoothing.OpenImmersion.FormalImmersionReverse`. The latter brings the accepted actual pullback/BMR/6.6 chain via normal canonical paths. The author gate freshly rebuilds both local sources in an empty object overlay, inventories every compiled declaration (including private/generated), checks only `propext`, `Classical.choice`, `Quot.sound`, and records actual recursive headers including implicit Init, loader paths, reused cache/sidecar/source/config hashes before and after. Cached native/Mathlib/accepted canonical dependencies are reused read-only; this is not a rebuild of the whole library.
