# Actual native Morse height translation — author checkpoint

Codex contribution. One mathematical module; official Lean 4.35.0 compiles the exact source and owned Audit with exit 0 and zero warnings. All 29 owned declarations, including generated/private constructor proofs, depend on at most propext, Classical.choice and Quot.sound. Audit rejects owned axioms, unsafe/partial implementations and implementedBy substitutions.

## Exact entry

Module `ActualMorseHeightTranslation`; namespace `Poincare4D.MorseHeightTranslation`.

`originalMorseDataAddConst D d` takes only complete original `OriginalMorseData U g f0 f1` and a real constant d and constructs complete actual data for g+d, f0+d and f1+d on the same literal capped cylinder and its native model. No new smoothness, properness, Morse or desired-result certificate is an input. The construction needs only the original charted P instances already present in D, with no global Boundaryless or extra IsManifold/T2 requirement.

Actual properness is composition of the original proper map with `Homeomorph.addRight d`. Compact sublevels are original sublevels at a-d. Critical-point, nondegeneracy and Morse-index preservation use the already kernel-checked constant derivative/Hessian identities in `LocalShiftShape`; the original finite critical sets bound the translated ones. Full bottom/top smooth proper Morse data is rebuilt too.

## Necessary top-neighborhood correction

The old top formula is a dependent if whose else branch is zero. Translating it on the entire original top neighborhood would not yield the new zero else branch. The new top neighborhood is therefore literally `D.top_neighborhood ∩ {z | z.val.1 ∈ U}`. Its openness follows from U open and the actual continuous base projection; it contains every physical top point. The full top product formula is proved there. The protected noncritical and bottom neighborhoods remain exactly the old ones. No assumption that old top neighborhood already lies over U is introduced.

## Actual downstream interfaces

- `originalMorseDataAddConst_critical_iff` and `_index` preserve the actual native critical locus and index.
- `_critical_values_injective` transfers actual native critical-value injectivity to the translated function.
- `_bottom` / `_top` prove the entire physical-end baselines for the shifted end functions, from original D itself.
- `sublevel_add_const` and `level_add_const` give literal original set identities.
- `normalized_height_bounded_below g l hl` proves `∀x, -3 < g x+(-2-l)` from the genuine uniform lower bound `∀x,l<g x`. It does not assert the pre-translation perturbation already exceeds -3.

Root separately regenerates all new MorseInputs, chart data, exhaustion and OriginalRealization from this new D. This checkpoint does not reuse an old realization with a changed function, does not claim end functions are unchanged by height translation, and does not prove Whitney/DET/cancellation/product/Poincare.

## Evidence

`verification.json` binds exact source SHA-256 and successful source/Audit receipt paths. Historical failed attempts are retained in build evidence; they are not acceptance evidence. Source mathematical references are the explicit original-data definition `actual_countable_morse_supplier/ActualMorseInputs.lean` and the already proved differential constant-translation lemmas `actual_native_critical_value_shift/LocalShiftShape.lean` (proof SHAs in environment). This is ordinary constant translation on the actual native manifold with boundary, not a new deep theorem input.
