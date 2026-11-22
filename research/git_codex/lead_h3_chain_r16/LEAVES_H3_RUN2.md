# H3 leaf ledger, R5 on master R3

The fixed indices are `I : AnchoredH3Input seed labels` and
`T : RawMiddle I.read.blueprint.core`. H3a supplies
`m : MiddleAtR5 I T`, which names the certificate `m.a` and its
provenance. H3c and H3d use the same selected data.
The compiled R5 contract is pinned for review. Actual B-active
inhabitance and the freeze gate remain open.

Open H3 producer-group count, before and after this continuation:
**21 → 21**, including the Casson extension. C3 and C4 are reduced
within their existing groups. H2-side export waits are **6 → 5**,
because the R3 master removed COMPARE.

## Five upstream H2 exports

| Name | Exact input on I | Status |
|---|---|---|
| MIDDLE | `H345.MiddleLeaf I.read.blueprint` | OPEN, H2. Bare canonical middle levels and their checked markings. |
| FLOW | `I.draft.flow : FlowExportR3 I.read.blueprint` | OPEN, H2. The one literal exported flow, with no comparison replacement. |
| SUPPORT | `H345.R3.SupportLeaf I.draft` | OPEN, H2. Pair compatibility is derived on the same cellular export. |
| ORBITS | `H345.R3.OrbitsLeaf I.draft` | OPEN, H2. Exact centres and complete sampled signed trajectories. |
| IDENT | `IdentOnR5 I T m` | OPEN, joint H2/H3 on the selected T and m. The compiled R3 universal check is refuted on every active package. |

Source references marked F use lines of `integration/research/sources/freedman1982.txt`.

## Twenty open H3 producer groups

| ID | Exact Lean input or projection | Status and producer/consumer |
|---|---|---|
| A0 | `(a.xsys i).orient : AugmentedOrientation (T.Xsystem i) (T.M1inM2 i)` and `MiddleProvenanceLeaves.signed` | OPEN, actual signs and orientation on the physically selected sheets. H2 MIDDLE supplies the honest X source charts only. F:3826–3843. |
| A1 | `T : RawMiddle I.read.blueprint.core` with its level and death fields, and `a.slabs : SlabLevelsR2 T` | OPEN, H2 slab geometry and H3 fractional levels. No fractional-level family producer. F:3758–3778, 3846–3852. |
| A2 | `∀ i, Nonempty (SphericalBIntegralDuals T i)` | OPEN, spherical realization of the Lemma 10.2 duals in N(1). Native integral homology/duality producer NONE. Rows 3–4 `row3AlgebraicDualTarget` concerns extended cores in an existing tower complement. F:3783–3814. |
| A3 | `BSystemR2.casson`, `.casson_level`, `.casson_boundary`, `.casson_support`, `.d_eq` and `.d_first`, on `a.bsys i` | OPEN, Lemma 10.1. Rows 3–4 `lemma31MovesTarget` supplies the analogous move on row-3 source data. The actual B-level transfer and group-ring hypotheses are open. F:3283–3300, 3771–3777. |
| A4 | `T.Bconstructed i : TowerFamily (T.N i 7)`, `(a.bsys i).cover : TowerCoverage (a.bsys i).sheets.signed (T.Bconstructed i)`, `.towers_off_sheets` | OPEN, Theorem 10.1 and the shrink to the exact embedded tower with a shadow. Rows 3–4 `towerNeighbourhoodTarget`, `graftTarget`, `triangularStageTarget`, `addendumFiveTarget` are downstream comparisons with extra inputs. F:3374–3405, 3777–3781. |
| A5 | `(a.bsys i).sheets : OrientedSheets (a.bsys i).ambient (a.bsys i).d (a.bsys i).a` | OPEN, actual B hit geometry. `OrientedSheets.sign_unit` is proved once the charts and transverse points exist. F:3771–3781. |
| A6 | `m.a.ksrc i : KSourceR2 (m.a.bsys i)` and the surgery and same-flow tracks of `m.provenance` | OPEN, actual surgery and composite flow domains. `alongFlow_compose` discharges the composition formula when its segment lies in the literal domain. F:3821–3825, 3834–3840. |
| A7 | `a.minus : MinusThreads T`, `a.xsys i : XCertificateR2 T a.minus i` and `a.xdisj i : XDisjointR3 T a.minus i` for the actual copies and honest block | OPEN, H2 MIDDLE and IDENT support the honest block. Exact copies, push embeddings and separation lack a producer. F:3824–3840, 3875–3881. |
| A8 | `BSystemR2.negligible` and `XCertificateR2.A_negligible/D_negligible` | OPEN, Lemma 10.1/Theorem 10.1 on the chosen levels. Row 3–4 `geometricDualNegligibleTarget` starts with its own moved cores. F:3774–3781, 3830–3833. |
| C3a | `CertifiedBandStep H e` | OPEN on the actual blueprint. Requires the two moved rows in the same path component, the actual clean `MarkedBeltPatch S e`, `SameTriadGluedExportLeaf G`, and `GeometricHitTransportLeaf H P` for the selected export P. The band and sphere glue, support partition and signed-count rule are reductions on these inputs. Neither the cap placement nor the re-export is inhabited on the actual selected middle in the available proofs. F:3841–3843. |
| C3b | `CertifiedReversalStep S k` | OPEN, actual same-carrier signed re-export. The elementary diagonal rule is compiled. F:3843. |
| C4 | `FinalTransverseChartLeaf G` on a calibrated final signed family G | OPEN, native standard chart in the actual M2. The calibrated counts determine delta and give a retained positive physical hit at every matched pair. A chart is needed for each actual intersection in the final family. F:3841–3843. |
| D1 | `PostPassAccess S i k α` on the exact D and A maps in M1 | OPEN, actual based whiskers and access paths. The algebraic δ after the first death is proved from this input and the column counts. F:3846–3850. |
| D2 | `ExcessTowerFamily N C` | OPEN, Theorem 10.1 on the exact excess pairs, with its even duals and multiple death. Rows 3–4 provide tower ingredients with their own setup. F:3381–3405, 3848–3853. |
| D3X | `XFrames D` | OPEN, frame and Whitney attachment on the exact selected X towers. Row 3–4 `collarCorrectionTarget`, `embeddedShadowStrong` use their own corrected stage, and need a transfer. F:3851–3853, 3875–3876. |
| D3B | `BFrames T` | OPEN, frames on the exact B target and plus-pushed source. The marked minus frame belongs to D7. F:3875–3881. |
| D4 | `RequestLevelLeaves I.draft.flow T X` | OPEN, same flow heights and support/radius on the actual levels. `active_B_target_is_level` and `active_B_source_is_level` expose the forced isolevel laws. The compiled positive-segment obstruction applies if both ends lie in the final B target. `requests_of_levels` builds the requests from these inputs. F:3875–3881. |
| D4+ | `PlusCollarLeaves I.draft.flow a (requests_of_levels DB L)` | OPEN, exact plus attachment, disjoint shadows, pushed collar and clearance. F:3875–3881. |
| D7 | `MinusCollarLeaves I.draft.flow a X` | OPEN, exact successor B minus attachment/request, same-flow collar and clearance. F:3877–3881. |
| D5 | `XClearanceLeaves a X` | OPEN, π₁-negligibility and literal X tower/shadow/copy clearance. F:3851–3853. |

`CassonExtensionAtR5 I T p` is **one additional open master H3 consumer
group**, definitionally `H345.R2.CassonExtensionLeaf` at `p.toR3 I T`. It is counted separately from
the twenty groups above. Its exact shell and boundary occur in
`H345PhaseR2.lean:33–37`.

## Verification and non-vacuity

| Result | Disposition |
|---|---|
| `master_R3_no_active_H3`, `old_R3_checks_impossible_at_active_R5` | Compiled literal emptiness of the old R3 active branch. The field audit verifies that COMPARE is absent. The independent cause is universal IDENT. |
| `nonsingular_of_ident_on`, `h3Target_of_named_leaves`, `SelectedMasterPortR3.live` | Compiled conditional R5 reads. The middle, IDENT, pass, tower phase, Casson extension and matched H4/H5 inputs remain named where used. |
| `round_hit_coverage`, `round_hits_transverse_tangents`, `round_hits_opposite_orientation` | NON-VACUOUS local geometric reference for one slot and two physical points. No attached tower or actual R5 package has been supplied. |
| `no_elementary_slide_at_one_row` | VACUOUS C3 request in the minimal B1 profile with one adjacent row per X block. |
| `no_package_of_B_target_segment`, `no_selected_provenance_of_trapped_kept_a` | Compiled conditional literal obstructions at D4 and A6, respectively. The occurrence of those conditions on an actual anchored layout remains open. The separate real translation reference is NON-VACUOUS. |
| `gl_generated_by_unit_passes`, `rankTwoMatrix_unit_passes`, `signed_hits_follow_transvection`, `signed_hits_follow_reversal` | NON-VACUOUS algebra on real finite matrices and signed tables. These computations do not produce a geometric word on the anchored X layout. |
| `band_joins_belts`, `no_band_slide_across_components` | Compiled necessary condition and refutation on split components of the literal bare middle. |
| `StandardBandChart.annulus_embedded`, `straight_band_reference` | Compiled actual embedded annulus from its named chart. NON-VACUOUS straight-band reference. |
| `BeltPatch.sphere_embedded`, `BeltPatch.sphere_range`, `capped_band_embedded_reference` | Compiled topological sphere with the exact three-piece carrier. NON-VACUOUS capped Euclidean model. |
| `signed_entry_has_positive`, `final_signed_delta`, `finalPositive_sign` | Compiled finite count transfer and selection of a physical +1 hit at every matched pair. The final signed family has no actual anchored producer. |
| `passAtR5_of_calibrated` | Compiled conditional C4 assembly on `FinalSignedFamily m.a f` and `FinalTransverseChartLeaf G`. The actual family and native charts remain open. |
| `belt_has_open_region_off_A` | Compiled nonempty clean region on each exact belt with a finite oriented hit family. Actual two-belt connection through clean patches remains open. |
| `initial_eval_eq_selected`, `CertifiedBandStep.incidence`, `selected_G0_and_slide_incidence` | Compiled from the exact oriented data. Both the source incidence and G0 use the same selected raw middle. No actual signed C3 producer. |

## Smallest active instance and owners after H3

A single tower in B1 gives `i = 0`, `j = 0 : Fin (T.Bconstructed 1).count`
at count one. That tower entails one B1 descending handle and one B1 ascending
handle, with **two distinct opposite signed physical hits**. It forces an
augmented minus column in X0 and a plus column in X1, and at least one descending
X handle in each of X0 and X1. The X tower counts can be zero only if there are
no X excess hits. If a matched X column has two excess hits, its minimal signed
list is `(+1,+1,-1)` with a retained +1, and its coverage requires one X tower.
These are lower bounds for an actual instance, not a constructed geometric
realization of them. `ActiveH3TargetOnR5 I T` is the precise missing positive
input. Actual anchored inhabitance remains OPEN. The first nontrivial slide test needs a different selected layout with a same-component two-row X block.

Rows 3–4 named reuse is limited to its selected contracts. `R2.r2_row3OutputTarget_holds`,
`subTowerTarget_holds` and `restrictTowerTarget_holds` are proved in that lane
with their own pinned inputs. `row3AlgebraicDualTarget`, `lemma31MovesTarget`,
`towerNeighbourhoodTarget`, `graftTarget`, `embeddedShadowStrong` and
`collarCorrectionTarget` remain open there. None supplies Theorem 10.1 for an
arbitrary actual H3 sheet pair. The relative transfer and first-stage Whitney
framing are still needed. No R3.2 geometry is imported here.

Theorem 5.1 together with Theorem 1.1 is consumed after H3, F:3875–3878.
`R10F.row10Target_of_leaves` and `R10F.chosenHandle_of_anchoredRow10Target`
are proved reductions for a selected request. `R10F.R41.row10Target_of_named_leaves`
is the revised retained-space reduction. `sourceTheorem51TargetR4` and its
R4.1 `SourceChoice` already require the exact source tower; they cannot produce
A4 or D2. `R10F.H4R4.H4TargetAt p` and row 11's
`Poincare4D.R11F.actualActiveReturns_iff` use the same active package.
`r11_old_active_returns_false` refutes the old R4 row-11 input.
`SelectedMasterPortR3` carries the matched H4 output, which is still OPEN. The R5 migration keeps the literal `p : PackageR3` and its marked
plus, minus and X requests. The same-package return on the R5 side is
`activeReturnsOnR5_iff`, whose H4 witness is still open.
