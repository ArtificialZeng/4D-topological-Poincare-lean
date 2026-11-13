# Independent review of placement contract revision 3

LEAD-CX-REVIEW-PLACEMENT-R3, 2026-11-13. Codex reviewed under Claude’s lead.

**Package verdict PASS_WITH_SCOPE.** Revision 3 repairs M1–M3’s interface defects on the corrected carrier selected by the lead. The existing finite corrected calibration, finite-spine adapter and conditional consumer checks compile. F4 remains OPEN, F5 is PARTLY addressed and F6 remains optional and OPEN. Actual controlled reembedding, geometric input coverage, raw comparisons and collar producers remain open. The original `poincare_4d_topological` remains **INCOMPLETE**.

## Evidence and locations

**ARGUED** labels apply to every semantic verdict, source interpretation, adequacy judgment, dependency and size estimate in this report. **COMPILED** labels identify successful scratch runs through the supplied Lean 4.35.0 runner. Scratch results provide diagnostics and conditional instantiations. Official acceptance and a fresh build of dependency sources are outside their evidence scope. Filesystem, hash and receipt observations are **ARGUED**.

The reviewed scope, abbreviated R3, is `/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_placement_contract_r3`. File references below use these aliases and actual source line numbers.

- CS denotes `source/CorrectedStageR3.lean`. [CorrectedStageR3.lean](/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_placement_contract_r3/source/CorrectedStageR3.lean)
- PG denotes `source/PlacementGeometryR3.lean`. [PlacementGeometryR3.lean](/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_placement_contract_r3/source/PlacementGeometryR3.lean)
- PT denotes `source/ControlledSBPlacementTargetR3.lean`. [ControlledSBPlacementTargetR3.lean](/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_placement_contract_r3/source/ControlledSBPlacementTargetR3.lean)
- RC denotes `source/RawComparisonTargetR3.lean`. [RawComparisonTargetR3.lean](/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_placement_contract_r3/source/RawComparisonTargetR3.lean)
- SUP, PROJ and SAN denote `PlacementSuppliersR3.lean`, `PlacementProjectionR3.lean` and `PlacementSanityR3.lean` in R3’s source directory.
- FS denotes `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_finite_spines/source/`.
- CT denotes this worktree’s `lead_threading_contract/source/ThreadingChartTarget.lean`. CE denotes `lead_collar_endpoint/source/`.
- The revision-2 findings are in `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_review_placement_r2/REVIEW.md`.
- F denotes the supplied `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/sources/freedman1982.txt`. Source citations give printed pages and text-file lines.

The requested R3 documents and sources and revision-2 review were read. The four-entry freeze matched at entry and at the final integrity check. This report-only continuation uses the completed probes, including run 011. All writes remain inside the review scope.

## 1. M1–M3 and F4–F6

The dispositions are **ARGUED**. FIXED records removal of an interface defect. Geometric production is accounted for separately in each row.

| Finding | Disposition | File and line, assessment and remaining work | Evidence |
|---|---|---|---|
| **M1** — corrected supplier versus inherited raw carrier/calibration | **FIXED** | CS:17–25 defines the corrected finite carrier using literal `nodeBlock` images. PG:19–36 defines its explicit standard-child test and calibration. PG:48–73 uses these corrected inputs throughout. RC:10–22 states the separate raw obligations. Actual geometric coverage remains open. | COMPILED 006 instantiates the all-counts calibration. COMPILED 010 checks the corrected field type and rejection of the old `D.zeroFraming` extraction and raw FilledParent cast. |
| **M2** — retained atlas provenance | **FIXED** | PG:85–91 defines finite points and stable patches. PG:100–105 specifies transported chart domains, values and the exact atlas. PG:106 requires compatibility. PG:112–116 ties regular charts and the retained inclusion to these finite charts. Constructing the atlas and rounded realization remains open. | COMPILED 010 checks chart provenance and value equations. |
| **M3** — extra boundary contact and universal fixed-collar existence | **FIXED** | PT:38–47 adds `boundary_contact`. PT:49–50 states admissible-collar existence separately. PT:71–74 chooses source, collar and lift jointly. PROJ:31–49 consumes that selected lift, a finite raw bridge and exact frame agreement. Existence remains open. | COMPILED 010 rejects the previous extra-boundary-contact witness and checks the joint quantifiers. COMPILED 009 preserves the selected collar. |
| **F4** — strict nesting and smooth finite exteriors | **OPEN** | PG:62 requires strict relative-interior nesting. PG:59,64–73 requires standard slices, coherent finite realizations and smooth forward/inverse maps. Their geometric suppliers remain open. | ARGUED. Available subset nesting and topological finitePair recognition leave the interior-nesting and rounded diffeomorphism obligations outstanding. |
| **F5** — lift and full/window row-10 normalization | **PARTLY** | PT:38–64 repairs necessary boundary admissibility and records exact closed/open lift equations. Geometric containment, sheet-derived framing, lift existence, full transition extension and the actual CE common-quotient producer remain open. | COMPILED 010 checks boundary necessity. COMPILED 009 checks conditional endpoint consumers. |
| **F6** — smaller aligned-homeomorphism interface | **OPEN**, optional | The richer CE interface remains usable through PROJ:31–57. A smaller interface remains an optional simplification. | COMPILED 009 instantiates current `CommonQuotientInput` and `ofCommonQuotient`. |

**ARGUED.** M2 previously omitted finite-to-retained compatibility from the required fields. Revision 3 requires each retained chart to originate in a certified finite chart, on the specified stable patch, with values equal to the literal finite realization followed by the quotient. `atlas_eq`, `ChartedSpace` and manifold compatibility require coverage and compatible transitions for that atlas. Regular-locus charts must agree with those same values. The corresponding producer must supply later-stage charts across artificial finite terminal boundaries and justify seam/boundary rounding. Nonvacuity of the complete geometric record remains open.

**COMPILED 010.** `chart_provenance` instantiates `chart_has_finite_origin`. `chart_value` instantiates `finite_chart_agrees`, conditional on the supplied record.

**ARGUED.** PT’s `AdmissibleCollar.boundary_contact` expresses the necessary boundary-contact condition detected by M3. Containment in the selected source requires the additional `CollarLift.closed_eq` and `restrict_eq` outputs. The CE whole-handle transition-extension obligation adds further data. Each existence question remains explicit.

### Revision-2 witnesses

All following diagnostics are **COMPILED 010**. A `fail_if_success` check establishes rejection of the displayed cast or proof attempt. Its logical evidence is limited to that attempt. The constructor and substitution guards therefore have a narrower scope than a universal countermodel theorem.

| Revision-2 witness or attempt | Revision-3 outcome |
|---|---|
| Put the open negative root in the stage-relative positive frontier | The old union-based proof fails. `root_not_stage_frontier` checks. |
| Cast the stage-relative frontier equation to the old ambient frontier equation | Rejected, including with a raw stage bridge and the old open-range hypothesis. |
| Extract inherited raw `ZeroFramingCalibration` | `D.zeroFraming` extraction fails. `D.calibration` has the corrected type. |
| Cast corrected finitePair as raw FilledParent recognition | Rejected. A raw identification remains an explicit obligation. |
| Empty retained space | Contradicted using the positive-radius root point and `geometry.attaching_mem`. |
| Compact retained space, or finite corrected Stage as Retained | Contradicted using retained noncompactness and finite-stage compactness. |
| Singleton K | Contradicted because the excluded quotient end would equal a retained attaching point. |
| Surjective K map onto the entire corrected stage | Contradicted using the stage-frontier equation and nonempty excluded positive frontier. |
| Naive identity `SourcePlacement` constructor | Rejected. The defining quotient, geometry and required equations remain to supply. |
| Direct cast of `ModelTowerStandard` to `SourcePlacement` | Rejected. A theorem relating appropriate geometric hypotheses remains a separate task. |
| One-root terminal tree with empty later levels | Rejected by `GeometricTower.nonterminal`. Geometric terminal reduction remains open. |
| Extra physical-boundary contact away from the root | Contradicted by the collar’s `boundary_contact`. A supplied lift independently forces this necessity. |

## 2. Corrected carrier and raw comparisons

### Faithfulness for the intended source

**ARGUED.** CS:17–19 defines `Stage T m` as the subspace union of existing corrected `ArbitraryTree.nodeBlock` images through level m. CS:21–34 defines block maps and inclusions. CS:36–39 proves finite-stage compactness. CS:41–73 defines its root, physical boundary and generator circles. The general corrected calibration has an existing supplier.

This implements the lead’s selected corrected model. Faithfulness for the full geometric §10 application still requires a finite-prefix adjunction/subspace topology comparison, a rounded smooth realization, actual Whitney-sheet framing provenance and visible-terminal reduction. A realization theorem covering the actual geometric inputs and simultaneous inhabitation of the complete `GeometricTower`/`SourcePlacement` records remain open.

**ARGUED, source comparison.** Theorem 5.1, p. 393, F:1552–1558 gives the S–B handle K in a six-stage pair, negative attaching-region equality, boundary/frontier control, retained smoothness with the stated exceptional positive-frontier locus, and first-four-spine agreement. PT:11–26 expresses the analogous corrected-model source output. The stage-relative frontier formulation resolves the earlier root/frontier conflict. To identify this interface with Freedman’s actual construction, a producer must establish the geometric realization and boundary conventions just listed.

### Raw consumers, truth and minimality

The semantic assessments are **ARGUED**. The finite bridge and current consumer instantiations are **COMPILED 009**.

| Statement or consumer | Required bridge and assessment |
|---|---|
| Historical `Consumers.TowerIn`, `HandleThrough`, `ModelTowerStandard`, `SixStageTarget`, and CT `FramedTower`/`ModelCollarChart` | These retain `FiniteBranchingPlumbingTower.Stage Q 5`. `toPlacement` takes `RawStageComparison Q` and `FrameAgreement F B C`. |
| **`RawStageComparison Q`**, RC:10–14 | A homeomorphism from corrected Stage Q 5 to raw Stage Q 5, with pointwise full closed-root equality. Its universal existence target remains **OPEN**. Truth has neither a proof nor a refutation in this review. For the present projection it is stronger than the minimum requirement. PROJ uses only the forward embedding and root/frame equations. The inverse and surjectivity are unused. Full closed-root equality exceeds the consumed open-root parameters, and the universal Q quantifier exceeds the present geometric-input class. |
| Raw `CoreCassonTarget.CandidateCassonSpace`, `CandidatePairStandard`, `CandidateMarkedStandard` | These use the raw infinite-limit candidate. Transporting their recognition to corrected retained data requires an appropriate infinite comparison. |
| **`RawCassonComparison D`**, RC:17–22 | A whole raw CandidateCassonSpace-to-corrected Retained homeomorphism with pointwise open-root equality. This per-D obligation remains **OPEN**. Its truth has neither a proof nor a refutation here. Whole-space recognition justifies a whole-space comparison. Pointwise root marking is stronger than the setwise condition needed by `CandidatePairStandard` and supports the stricter marked convention. |
| Our `RelativeOpenStandard`, common-quotient/collar endpoint and chosen chart | They can use the same corrected `S.defining.Retained` as X throughout. The current CT entry requires the finite B and frame agreement. They type-check independently of `RawCassonComparison`. |
| Revision-1/2 full raw defining records | Their all-stage finite-point and raw-spine equations would require additional coherent comparisons. RC’s six-stage/root data leave that coherence open. |

**ARGUED.** The frozen RC statements are explicit sufficient legacy-adapter obligations. Establishing their truth remains work for their producers. The finite comparison can be weakened for the current projection by supplying only the forward embedding and consumed root/frame equations. For any broader raw interoperability claim, the required coherence should be specified against its actual consumer.

### Root conventions

**COMPILED 011.** `raw_root_formula` unfolds the raw candidate attaching map using the original `FiniteKinkPlumbing.outerMark`. `consumer_root_formula` unfolds the historical finite root using `outerMark (markingTwist … a)`, the corrected marking. `defining_root_formula` checks the corrected finite realization’s root equation with `standardMark` under D.q.

**ARGUED.** A producer connecting the two RC records must establish the twist/parameter compatibility needed for a coherent finite/infinite diagram. Each existing pointwise equation uses its own convention. The formulas leave both comparison-existence questions open. The normal-zero generator equality below concerns center circles and leaves full normal-disk framing comparison outstanding.

## 3. Suppliers and finite-spine carry-over

### Calibration for all signs and counts

**COMPILED 006.** The existing closed value `PlacementContractR3.correctedCalibration` instantiates `CorrectedCalibration` for every parent count/sign family and every child-count function. Its outer-marking equation checks as well. The instantiation has no geometric-input, nonterminal, sign-bound, valence-bound or successful-placement hypotheses. `correctedCalibrationTarget_holds` and `acceptedOneOneCalibration` are included in the checked closure.

**ARGUED, implementation audit.** SUP:12–33 evaluates parent and standard child caps, descends through the corrected seam relation and proves coverage. SUP:34–67 proves injectivity using mixed cap traces, injective pieces and disjoint caps. SUP:69–77 packages the homeomorphism and outer-marking equation. Thus the supplier covers the arbitrary-count finite corrected standard-child quotient. Its children are standard handles, so their signs are absent from this calibration problem. Controlled infinite geometry remains open.

### Block spines and the complete finite record

**ARGUED.** SUP:85–91 installs the accepted `BlockSpineInstances.blockSpine` at every visible node without a block-spine hypothesis. The whole `spinesOfEdges` function takes edge maps e and their equalities he. An unconditional block field and a complete `Spines` producer therefore have different input requirements.

**COMPILED 006.** The revision-2 finite-spine supplier’s edge data fit revision 3 through an elementary center-circle equality.

- `generator_eq_old` identifies R3’s explicit corrected generator with the old generator at normal zero. Its proof uses `FiniteOuterCoordinates.torusCoordinates_core` and `ExplicitFiniteGeneratorTubes.coreCircle_eq_original`.
- `carriedSpines T m : PlacementContractR3.Spines T m` reuses the old finite-spine edges and rewrites their `edge_eq` through that equality, for every finite T,m.
- `block_exact` checks the accepted blockSpine at every visible block.
- `connecting_exact` checks agreement of connecting maps for the carried data. `connecting_one` and `connecting_zero` check the generator and core endpoints.

**COMPILED 006, with ARGUED scope.** The old `finite_lowerSpine_eq` has ambient `Set (FiniteBranchingPlumbingTower.Stage T m)`. R3’s lower spine has ambient `Set (PlacementContractR3.Stage T m)`. The direct old-set cast fails. To transport that ambient identity, one needs a corrected formulation or a stage-family comparison respecting blockIn and cylinder images. RC’s six-stage/root equation alone leaves these block images unrelated.

Consequently the block/edge record, connecting maps and endpoints carry over through a small adapter. The whole-tube comparison and old ambient lower-spine identity remain separate. An official R3 finite-spine wrapper can now be frozen from the accepted supplier. Compatible smooth multistage spines and actual geometric placement remain open.

## 4. Threading and collar consumers

All rows below are **COMPILED 009**, conditional on the same selected source/lift, finite raw bridge B and exact frame agreement hf.

| Check | Typed result |
|---|---|
| `projected` | `OpenCassonPlacement F S.source.defining.Retained := S.toPlacement B hf`. |
| `same_collar` | The projected collar equals `S.lift.collar`. |
| `same_map` | The projected map into the raw finite stage equals `B.e (S.source.intoTower x.val)`. |
| `root_map` | The same attaching map satisfies the existing exact `rootOpenIn` equation. |
| `relative_from_common` | `CollarEndpoint.ofCommonQuotient` consumes `CommonQuotientInput` for this P and yields `RelativeOpenStandard P`. |
| `normalize` | `normalizeByExtension` consumes supplied initial recognition and full transition extension for this P. |
| `chosen` | `chosenHandleOfRelative` yields the chosen chart for the same F, with supplied normalized s, positive smaller radius and T2 ambient. |

**ARGUED.** These instantiations establish the current interfaces’ compatibility on corrected retained X. Constructing B, hf, the source/lift, common quotient, standardness and transition extension remains the geometric producers’ responsibility. An infinite raw candidate comparison is needed only when an argument uses that candidate explicitly.

## 5. Verdicts and dependency order

### Frozen statements and package

All verdicts are **ARGUED**, with COMPILED evidence described above.

| Statement or artifact | Verdict | Scope |
|---|---|---|
| **CorrectedStageR3.lean** | **PASS_WITH_SCOPE** | Literal corrected finite carrier and its root, boundary, generator and spine definitions. Prefix-quotient/geometric equivalence remains open. |
| **PlacementGeometryR3.lean** | **PASS_WITH_SCOPE** | Corrected calibration and finite/retained compatibility interfaces. Actual rounded geometric realization and coverage remain open. |
| PG `CorrectedCalibration` / `correctedCalibrationTarget` | **PASS** | Existing general supplier for the stated finite corrected model. |
| CS `Spines`, PG `SmoothStage` / `GeometricTower` | **PASS_WITH_SCOPE** | Finite topological Spines instantiate. Smooth-stage compatibility, actual input coverage and terminal reduction remain open. |
| PG `SBDefiningData` / `RetainedGeometry` | **PASS_WITH_SCOPE** | Required strict nesting and finite-atlas transport are explicit. Their controlled construction remains open. |
| **ControlledSBPlacementTargetR3.lean** | **PASS_WITH_SCOPE** | Source topology, necessary collar boundary condition and joint existence quantifiers are repaired. |
| PT `SourcePlacement` / `sourceTheorem51TargetR3` | **PASS_WITH_SCOPE** | Source output on supplied corrected geometric inputs. Full geometric Theorem 5.1 remains open. |
| PT `AdmissibleCollar` / `admissibleCollarTarget` | **PASS_WITH_SCOPE** | Necessary boundary admissibility is explicit. Existence and sufficient containment remain open. |
| PT `collarLiftTarget` / `controlledSBPlacementTargetR3` | **PASS_WITH_SCOPE** | Exact selected lift and joint source/collar choice. Existence remains open. |
| **RawComparisonTargetR3.lean** | **PASS_WITH_SCOPE** | Explicit separate legacy-adapter obligations. Their truth remains open. |
| RC `RawStageComparison` / `rawStageComparisonTarget` | **PASS_WITH_SCOPE** | Sufficient finite bridge, stronger than current projection needs. Existence remains open. |
| RC `RawCassonComparison` / `rawCassonComparisonTarget` | **PASS_WITH_SCOPE** | Whole-space marked comparison with the original raw root convention. Existence remains open. |
| RC `FrameAgreement` | **PASS_WITH_SCOPE** | Exact equation for the same selected collar. Its producer remains open. |
| `PlacementSuppliersR3` | **PASS** | General corrected finite calibration and conditional spine assembly. |
| `PlacementProjectionR3` / `PlacementSanityR3` | **PASS** | Conditional projection and the checked obstruction/provenance consequences. |
| **Revision-3 package** | **PASS_WITH_SCOPE** | M1–M3’s interface defects are repaired. Geometric rows, raw existence and actual §10 coverage remain open. |

### Rows that can start

All readiness and size judgments are **ARGUED** estimates for the lead. S means up to 300 substantive new lines, M up to 1,500 and L above 1,500. The bounded proof order is **row 2’s finite wrapper, row 1’s prefix comparison, row 7’s topological adapter, then row 8’s local collar work with supplied rounded root charts**. The first two have largely independent inputs. Existing calibration, block-spine and SAN provenance theorems should be reused.

| DECOMPOSITION_R3 row | Bounded work and dependencies | Size |
|---|---|---|
| **2. Mapping cylinders/spines** | Freeze an official R3 finite-spine adapter using the accepted edges and run 006’s center-circle equality. A precise single-seam rounding statement can follow in fixed relative coordinates. Compatible smooth multistage realization remains DESIGN-OPEN. | **S** for the finite wrapper. **S–M** for bounded seam design. Full smooth realization **L**. |
| **1. Certified signed model** | Freeze/prove the corrected finite-prefix adjunction-to-subspace comparison with exact block/root equations. Actual geometric framing, terminal coverage and raw equivalence require separate design. | Prefix topology **M**. Geometric coverage/raw existence **DESIGN-OPEN/L**. |
| **7. Coherent exteriors/S–B presentation**, topological part | After the prefix/root comparison, formulate the corrected actualRegions quotient/root/end adapter. Strict interior nesting, standard slices and coherent rounded exteriors still need geometric suppliers. Full controlled presentation depends on rows 5–6. | Selected topological adapter **M**. Full smooth controlled part **DESIGN-OPEN/L**. |
| **8. Collar/adapter**, local part | With a supplied rounded root-chart configuration, construct the boundary-admissible collar and prove same-source containment/lift equations. Full assembly depends on rows 5–7 and controlled-union/smooth-limit input. | Supplied local problem **S–M**. Actual full producer **DESIGN-OPEN/L**. |
| **3. Complement/distinguished dual** | Design the actual corrected-spine complement and distinguished linking maps/intersections after compatible realization from rows 1–2. | **DESIGN-OPEN → L**. |
| **4. Internal moves/6→7** | With row 3’s objects, design clean configurations, annuli, dual data and relative support for a genuine internal reembedding. | **DESIGN-OPEN → L**. |
| **5. Mitosis/truncation** | After row 4, fix the shifted-move/complement-preservation supplier and then finite-iteration bookkeeping for the four-spine route. Preserve the established 6→13 route pending a justified improvement. | **DESIGN-OPEN → L**. |
| **6. Engulfing/controlled iteration** | Design the actual engulfable one-complex, upper components, boundary support and small-ball controls. Controlled application depends on row 5’s move system. | **DESIGN-OPEN → L**. |

The full geometric chain is rows 1–2 → 3 → 4 → 5 → 6 → controlled smooth row 7 → 8. `controlledIteration_to_SourcePlacement`, the actual §10-to-GeometricTower map and row-10 standardness/normalization remain open.

## Closure gates and reproducibility

**COMPILED 005.** The safety gate starts from all constants of the seven reviewed mathematical modules plus `FiniteSpinesInstances`, totaling **390 roots and 82,030 closure constants**. It explicitly looks up every reached name and throws on an unknown constant. It walks constant types, definition/theorem/opaque bodies, inductive constructors and recursor right-hand sides. Every successful diagnostic gate includes the same explicit closure walk.

Unsafe and partial declarations are rejected throughout the reached closure. Implementation-substitution metadata is rejected on roots and owned mathematical modules. Core Lean name constructors carrying compiler implementation metadata are allowed by that latter ownership check. The earlier overbroad implementation-metadata rejection is preserved in failed runs 003 and 004. Unknown-name and axiom checks still cover the full closure.

All five successful closures contain exactly `propext`, `Classical.choice` and `Quot.sound`. Their roots are diagnostics, instantiations of existing suppliers or consequences conditional on supplied records. The actual geometric targets remain open.

| Run under `dev/probe/runs/` | Exit | Archived source snapshot SHA-256 | Meaning |
|---|---:|---|---|
| `001-Imp` | 0 | `48573b0fdc5dd5a7d4632e8f3cf4bc6eae55255b2bf1a0fcf9fd19f136ab6b33` | Prepared lead import check. |
| `002-ReviewSafety` | 1 | `3ac40c5606466d8a51b1f62fcc9ec3ec32ed593edab530e0103579e633c49502` | Failed reviewer gate: redundant Array.toArray. |
| `003-ReviewSafety` | 1 | `aca9abd4ba91ceb6e226c9978818ef64087315a04350b70b63cc768c819ce308` | Failed reviewer gate: overbroad implementation-metadata rejection. |
| `004-ReviewSuppliers` | 1 | `2b32a57983961c0252504bd0736aab61d03e44e780ac76871ea66a38cbcf2e06` | Failed gate on core metadata after mathematical instantiations elaborated. |
| `005-ReviewSafety` | 0 | `a69138f98dcde57dc4fa2e5b24e5fab04a54cefe1f6503a80df3f75b5e01b32e` | Successful full module-root closure gate. Closure: 390 roots / 82030 constants / 3 axioms. |
| `006-ReviewSuppliers` | 0 | `b8db23b693f5f74fbf12a42dbe37f8ba7859a47031bca1d19fdb47c34f447adc` | Successful calibration/spine carry-over instantiations and closure gate. Closure: 9 roots / 81406 constants / 3 axioms. |
| `007-ReviewWitnesses` | 1 | `392b4be793df57cb23ec8bc2c645400b4d7b471b690df592f10f7704b05fb087` | Failed reviewer draft: data/theorem distinction and ambiguous raw/corrected names. |
| `008-ReviewWitnesses` | 1 | `178ecc001170c8e4d5f1dee4f3a44da9dd44212dfcfeedd91cc039a54d32b08d` | Failed reviewer draft: one remaining ambiguous Stage binder. |
| `009-ReviewConsumers` | 0 | `ce881e46a42b5e1270fbdf1dede81be8b248e7e8dee0d677224f4708755b9f14` | Successful threading/collar/common-quotient instantiations and closure gate. Closure: 7 roots / 81449 constants / 3 axioms. |
| `010-ReviewWitnesses` | 0 | `9b2a7da109e6ed269d24469980dfc25a1cca7c174231d4ba1f8d47369aac4aef` | Successful final revision-2 witness reruns and closure gate. Closure: 12 roots / 81319 constants / 3 axioms. |
| `011-ReviewRootMarks` | 0 | `bfbfff2b8859a759fca3f5ed927d49010e094a3ceb664c63ac66039dd02c2993` | Successful exact raw/corrected marking formulas and closure gate. Closure: 3 roots / 81318 constants / 3 axioms. |

Each reviewer invocation used `python3 dev/probe/run.py dev/probe/<name>.lean`, with the supplied 240 s / 8 GiB caps. Reviewer totals are **10 probes, 5 successful and 5 failed**. Successful final files correspond to runs 005, 006, 009, 010 and 011. Their current hashes match the successful snapshots shown above. The five gates explicitly check unknown constants.

Reviewer official calls and failed official builds are **0/0**. Prepared run 001 belongs to the lead. Maximum reviewer failures per module are two, below the fifteen-probe limit. All runs completed within the supplied resource caps.

The failed reviewer drafts are recorded in full. Run 002 applied an extra `.toArray` to an Array. Runs 003 and 004 rejected core Lean implementation metadata. Run 007 declared a data projection as a theorem and used ambiguous raw/corrected names. Run 008 retained one unqualified Stage binder. The latter failed elaborations generated temporary placeholder dependencies, which the strict gate rejected. Final successful files have only the three accepted axioms. These failures concern reviewer scratch.

### Receipts, integrity and handoff

**ARGUED filesystem evidence.** `INPUT_RECEIPT_CHECKS.json` records eight final author receipts. Their source, source-after, archived snapshot, object and log hashes all match. Every final author exit is 0. These observations inspect the author’s existing evidence.

The final four-entry freeze check matches. `INPUT_END.json` matches `INPUT_START.json` for every recorded R3 document/source. The report-only continuation used existing Lean results throughout.

| Frozen input | SHA-256 |
|---|---|
| `source/CorrectedStageR3.lean` | `82fb28ad8c600690669ced0cbb2470f0d87300e2de49f998b423356d518819cf` |
| `source/PlacementGeometryR3.lean` | `850179ad1ad5e453447f48c7deb6e1dbe425a23952f2697801313daffb856f09` |
| `source/ControlledSBPlacementTargetR3.lean` | `b4cce49fd3fcfac33f0aee59db0f0ec86a3bc1dfd17f387396a6d14ffd1cf75a` |
| `source/RawComparisonTargetR3.lean` | `f7c8ae77b09268c47f02da78a24f972d1321976f936c2ae2f424f47854a50850` |
| `TARGET_FREEZE.sha256` | `b5d850afc01e76f5d2fa2027ca4b72ee34fbb81211d4c4431a81d62aed3c2bbf` |

`HANDOFF.md` records DONE items and failure counts. `CHECKPOINT.sha256` binds persistent review-scope files, including snapshots, logs and prepared files. It excludes itself and the two handoff files to avoid cycles. `HANDOFF.sha256` binds the current handoff and checkpoint.

The corrected-carrier scope, raw minimality judgments, atlas interpretation and source-faithfulness assessment are ARGUED. Controlled reembedding, raw equivalence, geometric collar lift, the actual common α/β quotient, Whitney return/action, DET, same-W product and the unconditional Poincaré theorem remain open.
