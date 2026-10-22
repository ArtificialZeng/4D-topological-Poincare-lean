# Actual normalized open quotient handoff

Proved, official Lean 4.35.0; ALL84 / 9 modules, 23 generated / 0 private declarations. Std3 and safety PASS. All final accepted modules have zero warnings. Failures and their exact snapshots remain preserved. Details: VERIFICATION.json.

Import NormalizedRawConsumer. Namespace Poincare4D.ActualNormalizedOpenQuotient.

- `normalizedPrescribedOpenQuotientTarget_holds`: raw Tn/P input; internally obtains the original quotient and actual finite SAME-J K.
- `compatibleNormalizedOpenQuotientAssemblyTarget_holds` and `nativeSignedNormalizedOpenQuotientAssemblyTarget_holds`: original root raw inputs; produce the SAME Z/Pd/u/Tn/J/Ω/r/E and retained boundary homotopy, now with actual normalized quotient output.
- `same_disk_normalized_open_quotient`: preserves every witness of the previous SAME-Z output.
- `normalized_same_selected_quotient`: selected original J/domain/E adapter; produces actual finite K without an isotopy input.
- `normalizedStep_iff`: all original partial-coordinate domain/transition tests exposed.
- `actualImageHomeomorph`, its forward/inverse/frontier laws: literal full H∘K image.
- `actual_pulled_map_smooth` and `actual_pulled_map_rank`: genuine smoothness/rank on the entire pulled domain.

Domain is strictly K⁻¹'(Ω×ball r). We do not claim this smaller product invariant. New frame reconstruction, canonical product identification, standard signed plumbing, Casson standardness and DET remain distinct unfinished consumers.

No foreign source or Git index was modified during proof development. Objects remain local; the exact source/evidence manifest excludes them.
