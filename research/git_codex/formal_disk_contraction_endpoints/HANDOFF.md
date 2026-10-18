# Whole-domain contraction: representative endpoints

New `WholeDomainContractionEndpoints.lean`, namespace `LashofWholeDomainContractionEndpoints`. Official Lean 4.35.0 complete-source `build/endpoints-02.json`: exit 0, zero diagnostics, two terminal transitive axiom queries exactly `[propext, Classical.choice, Quot.sound]`.

Public interfaces, with explicit `h0K : (0:E) ∈ K`:

- `origin_subset h0K : {0} ⊆ K`.
- `contract_reparam_agrees h0K R hR q`: `UniformlyAgree (WholeDomain.contract h0K (R.reparam q) hR) ((WholeDomain.contract h0K R hR).reparam (parameterWithTime q))`, for every actual continuous `q : C(B,A)`. The common domain is the ORIGINAL R.domain, containing all K. The original actual source on the left is open around the whole section; the actual parameter/shift identity supplies both source membership and complete output equality on the right. No parameter compactness/injectivity or choice-source equality is assumed.
- `one_agrees_extension h0K R hR`: the actual time-one representative uniformly agrees near the WHOLE K with `extensionRepresentative K (restrictRepresentative (origin_subset h0K) R)`. The common domain remains the ORIGINAL R.domain. Its true agreement source is the intersection of the actual time-one source and the inverse image of the actual normalized extension source under the real original-domain inclusion into top. Both contain the whole original section. The exact `shiftedPoint_one` formula identifies the two physical pairs `(a,0;0,y−x)` on that source. No point-only ball or smaller spatial germ set is substituted.

Assumptions: real normed source E, arbitrary topological parameters A/B, original same-model charted target Q, actual R near K, `0 ∈ K`, and actual convexity of R.domain. K need not be compact or convex for these representative-level statements once that convex domain is supplied. No compactness, Hausdorff, or metrizability premise on the parameter is added. Original ambient tangent bundles and original germ definitions are unchanged.

Private output `build/objects`, exact environment `build/environment.json`. `INPUTS.json` binds the actual root WholeDomainContraction source/main and matching successful whole-source receipt plus direct older dependencies. No old file/cache/library was modified or rebuilt, and no inherited audit was repeated. `endpoints-01` is retained as a failed elaboration: the elementary origin-subset helper needed its hypothesis as an explicit binder; endpoints-02 accepts the final source without changing the mathematical inputs.

This source intentionally provides only representative-level UniformlyAgree interfaces. Quotient descent, its simplicial natural transformation, and the whole-disk restriction homotopy-equivalence assembly remain in root's separate scope. This is author compilation evidence, not independent acceptance, global S2, DET, or unconditional Poincaré proof.
