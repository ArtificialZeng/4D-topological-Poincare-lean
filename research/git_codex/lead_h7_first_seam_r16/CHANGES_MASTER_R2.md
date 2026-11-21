# Master frame R2 changes

The independent review recompiled verbatim in `H345ReviewR2`.
`h345_h5Read_active_b_impossible` excludes the old belt record at every
active B tower. `r2_port_legacy_support_impossible` and
`h345_liveWholeMotion_legacy_support_impossible` exclude the old plus-only
support on the stated off-track input. These three statements are refutations
with explicit geometric triggers.

| Previous read | R2 read and exact residual |
|---|---|
| `H345.H5ReadR4` and `PortH6.ActionR4` carry `FinalBeltDataR4` with pointwise Casson and Whitney fixation. | `H345.R2.BeltData`, `FinalPairing`, and `h5TargetAt_of_leaves_R2` carry the repaired Row 11 data at the corrected returns. The plus belt starts on the original ascending sphere. The minus belt starts on the full moved raw descending sphere. `repairedBelts_of_row11` proves the same belt and pairing equations under identical B and X motions. |
| H6 takes `WhitneyActionR3`, with the whole B support confined to plus tracks. | `R2.Action.support` reads the corrected plus/minus tracks and Casson support. `support_agrees_with_BsupportR2` checks the precise formula under identical track targets. |
| H5 feeds an arbitrary old `RemainingGeometryR3.whitney_formula` to the port. | `R2.WhitneyFormulaLeaf` reads the literal corrected coordinates. `whitneyFormula_of_h5` uses the defined B formula and the given X chart equation. |
| Old whole-motion laws are supplied at `N i 7`. | `whole_boundary_of_phases` and `whole_level_of_phases` derive both from the two actual halves. The frozen Casson laws apply at `N i 1`, while the Whitney laws apply at `N i 7`. The exact open residual is `CassonExtensionLeaf` on the difference of levels and the new boundary. The converse `cassonExtension_of_whole` recovers it from the old whole laws. Support confinement is a sufficient geometric way to supply it. |
| The retained R4 H4 path uses a corrected/raw stage comparison. | `R2.CorrectedReturnRead` uses the native corrected Row 10 request and return with canonical retained geometry. `CorrectedRequestRead` keeps the same H3 slot and tree, levels, pointwise marked collars, flow, protected set and radius. The old H3 package still determines those marks, slot labels and levels. No comparison of whole stage types is required. |
| The live H7 theorem expects the old anchored H56 and exchange type. | `R2.Action`, `R2.ExchangedChunk` and `R2.Action.source` preserve the carrier exchange, marked side, presentation and kept point on the repaired belts. The existing cancellation and all-seam trajectory consumers apply to that source. |

## Model test and incompatibility

The full model type is `R2.JointActiveModel seed labels`. It records all
four contracts on the same realization, one selected H1 output and H2
layout, one middle certificate and its exchange family. The first three
actual exchanged carriers must be inhabited and the B tower index must
be populated. `jointActiveModel_empty` proves this type is empty.

The conflict is already in the same H2-to-H3 export.

1. `CellularExportR3.acyclic` makes each degree-two singleton a boundary
   in the cellular complex. The incidence parity excludes any degree-three
   output coefficient. `JointExportR4.globalD_eq` and `.compare_d` then
   make the compared degree-two column a boundary in the global relative
   singular complex `relativeComplexR4 U`.
2. `CompareTargetR2` requires the image of that same column in the further
   relative quotient to represent a nonzero homology class through
   `OrientedCellNormalizationR2.projects_to_cell` and `.survives`.
   The quotient chain map carries the boundary to a boundary. This
   contradicts survival even with a nonzero chain representative.
3. Uniqueness in `.acyclic` now excludes degree-three handles as well.
   With no degree-two labels, zero and a unit degree-three singleton
   would both solve the same zero-boundary problem.

`joint_compare_has_no_handles` proves the precise result. A populated
B tower forces a raw B three-handle through its coverage field, so the
contradiction precedes H4, H5 and the exchange geometry. The existing
row-11 active move and populated H67 chain remain positive component
tests. They use independent contexts. The revised X read states delta against the post-B moved carrier, so it still needs its own actual chart geometry on that carrier.

The lead needs to choose a repair for COMPARE before work on an active
canonical joint can proceed. One candidate is survival in a filtered
sublevel pair before the killing three-cell enters, with the global
comparison still a chain map after inclusion. This candidate is open.

## Non-vacuity dispositions

| Statements | Disposition |
|---|---|
| `time_halves` | NON-VACUOUS on the ordinary unit interval. |
| `active_row11_operand`, `populated_h67_operand`, `small_level_does_not_determine_large_level` | NON-VACUOUS component witnesses. The third uses a compactly supported active isotopy and a nonempty invariant smaller set. Its larger set includes a positive-radius closed ball on the moving slice. |
| `h345_h5Read_active_b_impossible`, `r2_port_legacy_support_impossible`, `h345_liveWholeMotion_legacy_support_impossible` | The old outputs are VACUOUS on their stated active or off-track inputs. These are compiled emptiness refutations at the literal indices. |
| `normalization_not_boundary_aux`, `normalization_not_boundary`, `compare2_is_boundary`, `compare_incompatible_with_two`, `joint_compare_has_no_handles` | PROVED incompatibility. Each direction names its own input. Together they leave every populated joint with COMPARE EMPTY. |
| `certificate_has_no_handles`, `certificate_no_active_b`, `jointActiveModel_empty` | PROVED emptiness on the requested active class. The active type cannot supply a non-vacuity witness for R2. |
| `correctedReturn_of_leaves`, `repairedBelts_of_row11`, `support_agrees_with_BsupportR2`, `h5TargetAt_of_leaves_R2`, `whitneyFormula_of_h5` | Conditional readouts on their exact inputs. Actual populated H3/H4/H5 inputs remain unverified. Their equations do not require COMPARE. |
| `casson_small_subset`, `casson_final_level`, `casson_final_boundary`, `whole_level_of_phases`, `whole_boundary_of_phases`, `cassonExtension_of_whole`, `cassonExtension_of_confinement` | Conditional phase results. Actual shell and boundary geometry has NO PRODUCER in this packet. |
| `Action.whitneyFormula`, `Action.support`, `Action.boundary`, `Action.level`, `Action.added_eq_successor`, `Action.removed_zero`, `Action.pairing_eq`, `Action.final_delta`, `h7Target_of_liveLeaves` | Conditional on the revised action and any named exchanges. Non-vacuity of the actual source is unverified. Generic H67 has the populated component witness above. |
| `locallyFinite_union_family`, `ambientCover_of_preExchangeCover`, `added_subset_preChunk_or_support`, `localFiniteness_of_preExchange` | Generic union lemma and conditional carrier transfers. The actual pushed carrier inputs remain open. |
| `H345CertificateR2.h3Hypotheses`, `anchoredH56_of_leaves_R2`, `poincare_of_all_named_leaves_R2` | VACUOUS as a route through populated active layouts with the frozen COMPARE. The scope of the emptiness proof is handle-bearing layouts. Actual universality for unrestricted layouts is open. |
