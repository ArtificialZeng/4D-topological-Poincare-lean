# Master frame R3 changes

## Consumer walk

The probe `dev/probe/H345ConsumerWalkR3.lean` compiled with exit 0.
It traverses proof values and declared types. Neither
`poincare_of_all_named_leaves_R2` nor `h3b_of_jointR4` has a reference to
`CompareTargetR2`, either `compare{2,3}_ne_zero` lemma, the compare
projection, or `CharacteristicCompareLeaf`. The R2 constructor type
does contain `CharacteristicCompareLeaf` and its expansion `CompareTargetR2`.

| Declaration | Read of the COMPARE clauses |
|---|---|
| `H345.CharacteristicCompareLeaf` | Expands to `H2F.CompareTargetR2`. |
| `H345Certificate.characteristicCompare`, `H345CertificateR2.compare` | Store the requirement. Their constructors and generated recursors/no-confusion declarations mention the field type. |
| `H3.h3b_of_jointR4`, `h3_assemblyR4` | Read `Q.identified` and `excisionR4 Q.cellular`. The flow and H3 phase reads are independent of the comparison maps. |
| `H2F.JointExportTargetR2`, `H2F.compare2_ne_zero_of_two`, `H2F.compare3_ne_zero_of_three` | H2 comparison specification and standalone consequences. |
| `H345.no_zero_comparison_with_two`, `no_zero_comparison_with_three` | The two former sanity checks consume the respective nonzero lemma. |
| `H345.R2.compare_incompatible_with_two`, `joint_compare_has_no_handles`, `certificate_has_no_handles` | The R2 conflict certificate consumes the comparison. Its downstream sanity refutations inherit that dependency. |
| `poincare_of_all_named_leaves_R2` and its proof path | No consumer. The old constructor type imposed the requirement independently. |

R3 drops COMPARE altogether from `ExportDraft`, `ExportChecks` and
`H345CertificateR3`. The core of the old joint export is
`checkedCellular`, the same flow, the same orbit reads and the
identification. `h3b_of_export` applies the literal identification and
excision. `h3_of_export` uses the existing four-phase H3 assembly. The
H6 action still reads the same cellular record and uses the corrected
H4 returns and R2 motion.

**H2-side note.** Fix a single named increasing handle filtration
`F : ℕ → Set (W U)` of the given export, with the stage of each cell
assigned once on its handle label. For a cell with characteristic map
`e`, set `previous = F (stageOf cell)`. Its characteristic class must
survive in the local relative group
`H_k(previous ∪ range e, previous)`, by the map of relative pairs
from the marked handle and its foot. Use that local group for the
survival claim. The class can die after the later killing cell enters
the filtration. This is a note for the geometric export, outside the
R3 master contract.

## Raw parity and the H7 reader

`H7SReviewR3` reproduces
`not_h67Leaves_of_even_preChunk_side_upper_off_bottom` under a separate
namespace so both packets can be imported together.
In the old reader, reversing even chunks made their raw upper face an
oriented lower face. The first-start and physical-root laws then forced
that raw upper face into the physical bottom. The marked side read
transfers this obstruction to the unchanged side of the pre-chunk.

The printed text on p. 443 (F:3568–3570) puts $V$ in the upper
mark of odd $z_n$, and $V′$ in the lower mark of even $z_n$.
That is the signed chunk split used to introduce Diagrams 10.4–10.6.
The later $Y$ marks on p. 445 (F:3637–3639) put $V′$ in the
odd lower face, swap $V$ and $V′$ for even $n$, and invert
the even height. For those native H2 marks read $V$ as bottom and
$V′$ as top, agreeing with `Windows.lowerEnd` and `Windows.upperEnd`
in `H2FData.lean:55–66`. Thus the printed even $z_n$ lower mark
is on the physical face that H2 calls upper. Keep the diagram signs
and the H2 window marks distinct at that read.
`H7S.R3.flipEven = false` flips odd raw product charts. On any off-side
overlap the raw exchanged incidence is upper/upper with opposite parity.
The oriented overlap is directed from even to odd. H3's Morse height
inversion is the separate native read from p. 445.
`even_preChunk_side_lower_subset_bottom` checks the revised physical
mark through the preserved side chart of the actual R2 live port.

The three-chunk check keeps the same three carriers, the exact
exchange equations and a nonempty removed interior. It re-marks the
raw bands, proves both upper/upper seams, checks even lower in the
physical bottom, and runs the existing itinerary and block-chart
consumer on the re-marked model. This component example has no anchor:
`threeChunk_component_has_no_seed` uses the compact top cap, which
cannot be homeomorphic to Euclidean four-space.

## Hunt items 1, 3 and 5

- **Item 1 persists.** `h5Read_empty_of_forward_trapped_plus`,
  `h5Read_empty_of_backward_trapped_plus` and
  `h5Read_empty_of_odd_B_connecting` are recompiled on the literal
  R2 `H5Read`. R2 fixed pointwise belt fixation, but its plus source
  is still the unmoved ascending sphere and its flow is still the
  original one. The exact conflicting inputs are
  `ForwardTrappedPlus` and `R2.FinalBeltsLeaf` on that same package
  and move. `jointActiveModel_trapped_plus_empty` proves this branch
  of the shared test is empty. The old contracts do not supply the
  complete translated orbit, continuity at its limit, or the height
  separation from the target level needed to force this branch.
- **Item 3's plus-only conclusion is removed.** The exact successor
  read `raw_hit_mem_repaired_support` lands in the union of plus,
  minus and Casson regions. The unmatched (K^-) test now concludes
  `unmatched_minus_hit_mem_repaired_support` using the same union.
  The unmatched (K^+) test forces membership in the move's support.
  `minus_support_model` exercises this
  allowance with an active ambient move, nonempty plus and minus
  regions and a moved point outside the plus region. Actual corrected
  tower supports remain geometric inputs. The H6 action uses the final
  belt map and pairing. The audited H9 proof closure has no direct or
  transitive dependency on the plus provenance projection.
- **Item 5.** The root takes the explicitly named
  `LabelsAdmissible labels` premise through an abstract predicate
  argument of type `Diagram106Labels → Prop`. The owner is
  `Poincare4D.H2F.LabelsAdmissible` in `H2FDiagramR3.lean`.
  H2's separate `labels_admissible_nonempty_R3` and
  `not_old_degenerateLabels_admissible_R3` compile on the fixture and
  refute the all-empty inherited bars, respectively. The actual printed
  labels remain open. R3 takes the predicate without importing H2 R3.

## Non-vacuity dispositions

| Statements | Disposition |
|---|---|
| `H7SReviewR3` copied orientation refutations | PROVED emptiness at the stated even-upper-off-bottom inputs. The old itinerary leaf is VACUOUS on that class. |
| `even_raw_lower_subset_bottom`, `even_preChunk_side_lower_subset_bottom` | NON-VACUOUS for generic lower faces in the three-chunk model. NON-VACUITY OPEN for the actual live side-chart input. |
| `even_unflipped`, `odd_flipped`, `oriented_faceIncidence_all`, `flowCrossing_parity`, `pastedOffSideContinuation`, `allSeamsAdapter_holds` | NON-VACUOUS on the re-marked three-chunk chain with actual seams. The normalized side clause has an empty side in this particular model. |
| `H7SModelChainR3`, `H7SModelItineraryR3`, `H7SModelLeavesR3` model theorems and `even_model_raw_lower_subset_bottom` | NON-VACUOUS on those literal carriers. The claims on indices ≥3 deliberately specify empty padding. |
| `H7S.R3.itinerary_of_leaves`, `h7Target_of_sourceLeaves` | The itinerary and block-chart bridge are NON-VACUOUS in the three-chunk H67 component. The anchored H7 implication remains conditional on the actual exchanged family. |
| `h3b_of_export`, `h3_of_export`, `H345CertificateR3.h3Hypotheses`, `anchoredH56_of_leaves_R3`, `poincare_of_all_named_leaves_R3` | NON-VACUITY OPEN for these conditional reductions. A shared active witness for their actual hypotheses is open. |
| `orbit_noncritical`, `height_strictMono_along_orbit`, the three `h5Read_empty` results, and `trapped_plus_conflicts_with_finalBelts` | Conditional orbit facts and precise refutations. The R2 belt on the trapped class is VACUOUS. Actual production of the trigger on a selected H3 package is open. |
| `raw_hit_mem_repaired_support`, `unmatched_minus_hit_mem_repaired_support`, `unmatched_plus_hit_mem_support`, `minus_support_model` | NON-VACUOUS in the ambient support example. NON-VACUITY OPEN for the literal H3/H5 inputs of the conditional inclusion theorems. |
| `jointActiveModel_no_trapped_plus`, `jointActiveModel_trapped_plus_empty` | PROVED emptiness of the trapped branch. The unrestricted full shared active-model test remains open. |
| `threeChunk_component_has_no_seed` | The model's `OriginalRealization` is EMPTY. The model witnesses the generic H67 geometry only. |
| `no_cover_of_eventually_empty`, `jointActiveModel_populated_unbounded` | A cover with finitely many populated compact chunks is VACUOUS at any original realization. The unrestricted shared active model remains open. |
