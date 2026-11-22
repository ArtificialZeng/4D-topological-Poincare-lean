# H3 leaf ledger

All selected indices refer to one `I : AnchoredH3Input seed labels`, one
`T : RawMiddle I.read.blueprint.core` and one `a : H3aCertificateR3 T`.
`I.O` is an H1 output on `anchoredOriginalRealization seed`. The H2 blueprint
and incidence come from `I.read` and `I.draft`. Pass inputs use `I.draft.flow`
and the exact matrix which IDENT checks on `T, a`. Status below is scoped to the
literal anchored proof, with reference/algebraic tests identified explicitly.

## Six upstream H2 exports

| Name | Exact input on I | Status |
|---|---|---|
| MIDDLE | `H345.MiddleLeaf I.read.blueprint` | OPEN, H2. The bare canonical regular levels are part of this exact target. This does not build the enlarged H3 levels. |
| FLOW | `I.draft.flow : FlowExportR3 I.read.blueprint`; `H345.FlowLeaf I.read.blueprint` is its `Nonempty` target | OPEN, H2. No actual common exported flow producer. |
| SUPPORT | `H345.SupportLeaf I.draft` | OPEN, H2. `pairsLeaf_of_support` and `initLeaf_of_h2_checks` supply the remaining cellular construction conditionally. |
| ORBITS | `H345.OrbitsLeaf I.draft` | OPEN, H2. Exact centres, complete sampled flow orbits and signed counts. |
| IDENT | `IdentOnR5 I T a` | OPEN, joint H2/H3 orientation and incidence. Pointwise replacement. Universal `H345.IdentLeaf I.draft` refutes B-active H3a. |
| COMPARE | `H345.CompareLeaf I.draft` | OPEN, H2. This is the literal plain chain equation. The additional `H2F.CompareTargetR2` gate is independently refuted on positive handles. H2 owns the filtered repair of that gate. |

## Twenty open H3 producer groups

| ID | Exact Lean input or projection | Status and producer/consumer |
|---|---|---|
| A0 | `(a.xsys i).orient : AugmentedOrientation (T.Xsystem i) (T.M1inM2 i)` and `MiddleProvenanceLeaves.signed` | OPEN, actual signs and orientation on the physically selected sheets. H2 MIDDLE supplies the honest X source charts only. F:3826–3843. |
| A1 | `T : RawMiddle I.read.blueprint.core` with its level and death fields, and `a.slabs : SlabLevelsR2 T` | OPEN, H2 slab geometry and H3 fractional levels. No fractional-level family producer. F:3758–3778, 3846–3852. |
| A2 | `∀ i, Nonempty (SphericalBIntegralDuals T i)` | OPEN, spherical realization of the Lemma 10.2 duals in N(1). Native integral homology/duality producer NONE. Rows 3–4 `row3AlgebraicDualTarget` concerns extended cores in an existing tower complement. F:3783–3814. |
| A3 | `BSystemR2.casson`, `.casson_level`, `.casson_boundary`, `.casson_support`, `.d_eq` and `.d_first`, on `a.bsys i` | OPEN, Lemma 10.1. Rows 3–4 `lemma31MovesTarget` supplies the analogous move on row-3 source data. The actual B-level transfer and group-ring hypotheses are open. F:3283–3300, 3771–3777. |
| A4 | `T.Bconstructed i : TowerFamily (T.N i 7)`, `(a.bsys i).cover : TowerCoverage (a.bsys i).sheets.signed (T.Bconstructed i)`, `.towers_off_sheets` | OPEN, Theorem 10.1 and the shrink to the exact embedded tower with a shadow. Rows 3–4 `towerNeighbourhoodTarget`, `graftTarget`, `triangularStageTarget`, `addendumFiveTarget` are downstream comparisons with extra inputs. F:3374–3405, 3777–3781. |
| A5 | `(a.bsys i).sheets : OrientedSheets (a.bsys i).ambient (a.bsys i).d (a.bsys i).a` | OPEN, actual B hit geometry. `OrientedSheets.sign_unit` is proved once the charts and transverse points exist. F:3771–3781. |
| A6 | `a.ksrc i : KSourceR2 (a.bsys i)` and `MiddleProvenanceLeaves.surgery/Kflow/Xflow/direct` | OPEN, actual surgery and composite flow domains. `alongFlow_compose` discharges the composition formula when its segment lies in the literal domain. F:3821–3825, 3834–3840. |
| A7 | `a.minus : MinusThreads T`, `a.xsys i : XCertificateR2 T a.minus i` and `a.xdisj i : XDisjointR3 T a.minus i` for the actual copies and honest block | OPEN, H2 MIDDLE and IDENT support the honest block. Exact copies, push embeddings and separation lack a producer. F:3824–3840, 3875–3881. |
| A8 | `BSystemR2.negligible` and `XCertificateR2.A_negligible/D_negligible` | OPEN, Lemma 10.1/Theorem 10.1 on the chosen levels. Row 3–4 `geometricDualNegligibleTarget` starts with its own moved cores. F:3774–3781, 3830–3833. |
| C3a | `BandSlideLeaf S t` for `t.c = 1 ∨ t.c = -1` on an actual `S : PassPresentation i M` | OPEN, one actual band-sum and a new `PresentationExportR21` of the same X triad. The old ascending marks, bare middle, every unchanged descending mark and the boundary transformation are fixed by type. `SlideBandGeometry` pins the changed carrier to the band and a marked parallel copy. F:3841–3843. |
| C3b | `SignReexportLeaf S (fun j => if j = k then -1 else 1)` | OPEN, one orientation reversal on the same full descending carriers. Used by `c3_of_bands_and_reversals`. F:3843. |
| C4 | `PostPassGeometry a (normalizePresentation f S)` on the selected C3 presentation S | OPEN, actual transverse parameter hits, chart comparisons, designated positive intersections and exact signed column sum. `passCertificate` and `g0pass_of_geometry` handle all conversion. F:3841–3843. |
| D1 | `PostPassAccess S i k α` on the exact D and A maps in M1 | OPEN, actual based whiskers and access paths. The algebraic δ after the first death is proved from this input and the column counts. F:3846–3850. |
| D2 | `ExcessTowerFamily N C` | OPEN, Theorem 10.1 on the exact excess pairs, with its even duals and multiple death. Rows 3–4 provide tower ingredients with their own setup. F:3381–3405, 3848–3853. |
| D3X | `XFrames D` | OPEN, frame and Whitney attachment on the exact selected X towers. Row 3–4 `collarCorrectionTarget`, `embeddedShadowStrong` use their own corrected stage, and need a transfer. F:3851–3853, 3875–3876. |
| D3B | `BFrames T` | OPEN, frames on the exact B target and plus-pushed source. The marked minus frame belongs to D7. F:3875–3881. |
| D4 | `RequestLevelLeaves I.draft.flow T X` | OPEN, same flow heights and support/radius on the actual levels. `BRequestLevelR5` and `XRequestLevelR5` expose the height constraints. `requests_of_levels` builds the requests from these inputs. F:3875–3881. |
| D4+ | `PlusCollarLeaves I.draft.flow a (requests_of_levels DB L)` | OPEN, exact plus attachment, disjoint shadows, pushed collar and clearance. F:3875–3881. |
| D7 | `MinusCollarLeaves I.draft.flow a X` | OPEN, exact successor B minus attachment/request, same-flow collar and clearance. F:3877–3881. |
| D5 | `XClearanceLeaves a X` | OPEN, π₁-negligibility and literal X tower/shadow/copy clearance. F:3851–3853. |

`H345.R2.CassonExtensionLeaf p` is **one additional open master H3 consumer
group**, at the same selected `p : PackageR3`. It is counted separately from
the twenty groups above. Its exact shell and boundary occur in
`H345PhaseR2.lean:33–37`.

## Compiled reads and proofs

| Name | Verified meaning and non-vacuity |
|---|---|
| `gl_generated_by_unit_passes`, `rankTwoMatrix_unit_passes` | C2 PROVED NON-VACUOUS over ℤ by signed unit slides and individual orientation reversals. The concrete 2×2 matrix has determinant 1 and all entries nonunits. |
| `initialPassPresentation`, `c3_of_bands_and_reversals`, `normalizePresentation`, `passCertificate`, `g0pass_of_geometry` | PROVED conversions. The identity presentation is the very H2 X export. No actual C3/C4 geometric producer on the selected realization. |
| `reflected_g0`, `universal_ident_no_K`, `h3a_false_of_B2`, `h3a_false_of_successor_B3`, `no_active_R4_joint` | PROVED emptiness/refutations of the actual types. `coordinate_crossing_reversed` is NON-VACUOUS on the standard transverse real four-dimensional coordinate planes. `selected_ident_inhabited` and `all_orientations_ident_refuted` provide explicit rank-one blocks for the selected-vs-universal comparison. |
| `no_active_H3_with_compare`, `frozen_c_on_master_compare`, `frozen_d_on_master_compare` | PROVED emptiness of the active branch. VACUOUS rank-zero pass and zero-tower H3d with the empty-union negligibility proof. |
| `nonsingular_of_ident_on`, `middleProvenance_of_named`, `h3Target_of_named_leaves` | PROVED reductions. Exact selected hypotheses remain open. The conclusion carries `p.T = T`; the chosen certificate uses the literal H2 flow. |
| `group_ring_after_first_death`, `configuration_count_delta`, `post_pass_group_ring_delta` | D1 algebra PROVED under the exact selected access input. π₁ vanishing applies to the actual paths in M1. No actual access witness supplied. |
| `stationary_frames`, `heights_equal_at_shared_point`, `requests_same_X_height`, `h3d_of_named_leaves` | D6 PROVED field equalities/bookkeeping. The X source frame is the target by construction and the numerical heights coincide. D2–D5/D7 geometry remains open. |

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
input. Actual anchored inhabitance remains OPEN.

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
`activeReturnsOnR5_iff` gives the exact selected R5 replacement, with the
matched H4 output still OPEN. The R5 migration must keep the literal `p : PackageR3` and its marked
plus, minus and X requests.
