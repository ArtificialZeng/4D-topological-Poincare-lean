# Actual formal immersion seed and the exact S2 consumer

The original objective is unchanged. This batch produces the actual formal data for the equal-dimensional open immersion theorem from the proved S1, and connects its actual local-homeomorphism output to the original smoothing input. It does **not** prove the open immersion theorem or close S2.

Primary mathematical contract: Lashof, Aarhus 1970, Part I pp.291–297 (microbundle maps and Lees' theorem, X empty), with the general-open-source proof pp.304–309. The complete original text and inspected page images are pinned in `open_smoothing_source/SOURCE_MANIFEST.json` and its report. The input is the genuine tangent microbundle on the literal puncture and the genuine pullback of the model tangent microbundle. Its base map may be constant. The realized local homeomorphism may change that base map; equality with the constant seed, properness, surjectivity and global injectivity are not requested.

## Three sources

1. `FormalImmersionSeed`: a trivial germ supplies the actual representative `(b,v) ↦ (f b, f b + v)` into the model tangent microbundle. Composition with the original germ preserves a genuine open domain around the whole section and fibrewise injectivity. The original puncture supplies this data from S1 over **every** continuous f, with no smoothing assumption.
2. `FormalImmersionPullback`: pull the representative along `(id,f)`, apply the proved Milnor6.4 to obtain an actual germ isomorphism, and undo the identity pullback. The output is `GermEquiv τP (f*τEuclidean4)`, not a desired property stored as a field.
3. `OpenImmersionConsumer`: `ActualPunctureOpenImmersionInput` names the **unproved** existence consequence of Lees' theorem. Given this explicit argument, the actual formal input and all original soft hypotheses supply an actual local homeomorphism; the independently checked existing reference atlas construction then provides a new smooth atlas on exactly the original subtype topology. The result is exactly the smoothing argument already consumed by the canonical original-Poincare reduction.

The canonical S2 input can therefore be replaced by this open-immersion existence input using `noncompact_smoothing_of_open_immersion`. It is not removed. The proper-product argument is unchanged and still contains the main Casson/DET/handle obligations. Counting the newly named argument as a discharged theorem would be incorrect.

## Verification boundary

The three author complete-source compilations pass on official Lean4.35.0 with zero diagnostics. A source-name ambiguity in the first pullback attempt was corrected by qualifying `Microbundle.pullback`. A development search-prefix collision with the atlas-only reference overlay was corrected by a reference-cache link overlay; no old proof source was changed. The final independent check must compile all three complete frozen sources in a new object directory and enumerate all their declarations, including private/generated constants.

The atlas consumer and its unchanged reference `CoveringAtlas` proof have their own fresh-source/all-declaration evidence in `local_homeomorph_smoothing/evidence/`. They are actual prerequisites, not an assumption that the puncture already has a smooth atlas. Reusing those accepted objects in the new-three-source gate must be stated explicitly. Old canonical, native and reference caches are reused; no whole-library rebuild is claimed.
