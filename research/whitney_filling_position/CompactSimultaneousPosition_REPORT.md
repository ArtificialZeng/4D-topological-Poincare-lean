# Compact-source simultaneous Whitney position

Author: `cell_stretching`, 2026-10-17. **Official 4.35 author FINAL PASS**.

Source `CompactSimultaneousPosition.lean` is frozen at SHA `6bfcecead59d868eb47c5180f07656bc8034ee07f3a7278849ad59f91fdc1efe`.

Fresh own source and fresh `CompactWhitneySelfPosition` dependency both compiled with zero diagnostics/warnings. All 2 new public theorem queries use only `propext`, `Classical.choice`, `Quot.sound`; 18 explicit source/object/config/checker hashes stayed unchanged. There are no private declarations or forbidden proof tokens. Evidence: `compact-simultaneous-evidence/verification.json`, actual completed session 28480. Cached historical dependencies are explicitly reused, not claimed freshly rebuilt. Normal same-directory object is available.

## Public interfaces

Namespace `Poincare4D.CoreReembedding.CompactSimultaneousPosition`:

1. `exists_relative_simultaneous_position δ f hδ hf hS hU hUS himm hprotected hK L hL htrans hε` constructs one smooth immersed final g on arbitrary compact S, globally C0/C1-close to δ, self-transverse on every distinct coincident pair in S, with actual finite exceptional source set E and actual finite transverse external pairs on K×Lᵢ. This first interface preserves an already obtained external transversality input by quantitative stability.
2. `exists_relative_simultaneous_filling δ f hδ hf hproper hS hU hUS himm_outsideU hprotected hK hKU hε` starts with globally smooth δ, immersion only on protected S\U, and protected-protected initial self-transversality. It requires neither immersion on the permitted interior U nor initial external transversality. It constructs a globally smooth g immersed on all S, C0-close, with actual finite self-exceptional E, all distinct self-coincidences transverse, and finitely many external intersections on K with unrestricted external source parameters, all transverse. Both interfaces construct compact C⊆U outside which the original map germ is fixed.

The finite family fᵢ remains a family of globally smooth proper maps into actual Ambient=ℂ×ℂ. No external immersion or external fibre uniqueness is asserted or required here; two-sided ordinariness is the downstream `CompactOrdinaryPosition` task.

## Actual proof

The first proof preserves external transversality on each compact product K×Lᵢ using the existing uniform C1 stability, then calls the new arbitrary-compact finite self-position producer with the minimum error threshold. Finite external pairs are derived by the proved compact regular-fibre theorem, not assumed.

The second proof calls the existing arbitrary-compact `RelativeWhitneyFilling.exists_relative_patch_filling`. Its output actually constructs interior immersion and external transversality from the stated protected immersion input. It passes empty initial external compact windows because that theorem's transverse output applies to every external second source parameter. The self-transversality of fully protected pairs is transported from δ to this intermediate d by equality of the entire two-source difference germ, using both actual fixed map germs. It then applies the first theorem with `Lᵢ=fᵢ⁻¹(cthickening 1(d''K))`. Properness makes each Lᵢ compact. A genuine global C0 error <1 shows that every new external hit belongs to Lᵢ, so the final conclusions have no second-source restriction. The two constructed compact supports are united and their germ equalities composed.

Thus this source removes the closed-ball restriction without replacing it with a desired generic map, finite set, transversality, or immersion field. It is deliberately applied before the half-disk corner parameter map. Initial protected-pair transversality and actual existence of an appropriate boundary-compatible filling still have to be supplied or discharged by the intended geometric consumer; no complete original four-dimensional theorem is claimed.

## Reproduction

`python3 research/whitney_filling_position/verify_compact_simultaneous.py`

The gate uses its own immutable `compact-self-environment.json`, creates fresh own/dependency objects, and reuses cached older modules. No author source, reference source, canonical module, or shared developing environment was edited.
