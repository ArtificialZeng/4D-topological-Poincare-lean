# LEAD-CX-STAGE-BASE-A5

Authority: Claude; scope only; no network, dispatch, Git mutations or dependency edits. Original Poincare theorem remains incomplete.

| Field | Intended supplier / construction |
|---|---|
| StageBase.chart/off_seams/cover | A1BlockFamily plus canonical interior charts, restricted through A0 offSeamMap |
| StageBase.reads | A1 GoodChart and physicalBoundary on an off-seam block |
| StageBase.compat/canon | A1BlockFamily / GoodChart; disjoint images for distinct blocks |
| SeamCollar.epsilon | minimum of A4 and ParentCollar radii |
| Gamma | parent blockIn composed with ParentCollar.G at nonpositive depth, child blockIn composed with A4 Gamma otherwise |
| periodic | parent periodic, child explicit coordinates and outsideInclusion injectivity |
| inj | same-side injectivity; adjacent_block_equal_iff and traces at cross-side equality |
| emb | closed-half gluing into Stage using adjacent_block_equal_iff; must verify openness at zero depth |
| seam | ParentCollar trace / parent-half plug, A4 ChildTrace, A0 childMark_eq_parentMark |
| off_seams/off_others | ParentCollar off_tubes/off_outer, child coordinates, A0 block-meet classification and seam disjointness |
| child/child_interior | A4 ChildCoordinates transported by blockIn |
| parent | branch definition / parent-half plug |
| boundary | ParentCollar.boundary, A4 ChildBoundary and Stage physicalBoundary seam removal |
| parentChart/source/apply | frozen pcollParentHalfTarget with shrinking |
| parentChart_base | explicitly excluded by parent author; check A3 supplies relative boundary compatibility, otherwise named gap |
| childChart/source/apply | A4 chart transport through the child positive side |
| childChart_base | A4 compatibility is only with NormalChart; check overlap with every A1BlockFamily chart kind, otherwise named gap |

Develop in SBA5-prefixed probes first. At most three failed construction attempts per module; official builds only through environment/build.py. Audit must reject unsafe declarations, non-std3 axioms and missing constants in the transitive closure. Report exact residual inputs; never report a gap assumption as proved.

## Observed disposition

- Official: SBA5Transport, SBA5Gluing, SBA5AtlasTransport, SBA5ChildInjectivity, SBA5Injectivity, SBA5Gap, SBA5Assembly, each first official receipt exit 0.
- All glued-map algebraic fields are proved: width bounds, periodicity, full injectivity modulo integers, seam trace, child, child_interior, parent.
- Raw block atlas and generic open-subset transport are proved.
- SBA5Base stopped at probes 011/012/013, final error is the source-membership rewrite at line 109. The module has no official acceptance.
- Unfinished fields are explicitly collected in CollarRemainder; actual StageBase existence is also in AssemblyResidualTarget. No claim is made that all residual fields need new mathematical assumptions.
- The final conditional theorem adds exactly one named residual Prop, but the requested theorem from frozen leaves alone is NOT completed.

# R2 continuation (2026-11-13, Claude lead)

R1 source files and freeze manifests remain unchanged. The R1 junction statement is false; no R1 collar inhabitant or R1 junction hypothesis will be used by the new assembly. The reviewed frozen PCollStatementsR2 replaces ParentCollar, A2, junction and plug.

| New base field / helper | Exact construction |
|---|---|
| offBlock | Preimage of the open complement of A0 closed seamLocus under blockIn |
| raw atlas | Existing rawAtlas_of_A1: A1 boundary family plus literal canonical block-interior charts |
| chart | Existing transport: subtypeRestr to offBlock, then lift through A0 isOpenEmbedding_offSeamMap |
| off_seams | Each transported point carries its offBlock property |
| cover | Stage is the union of blocks; raw atlas covers its raw block point; off-seam point supplies the nonempty restricted domain |
| reads | openSeams subset seamLocus; outside seamLocus, physicalBoundary equals the raw boundary. Rewrite subtypeRestr_source explicitly (the old failed step) |
| compat | Same block: transport_compat and raw atlas compatibility. Distinct blocks: A0 block_meet_seam makes any overlap a seam, excluded by offBlock |
| canon | Canonical interior points avoid blockBoundary, hence all seams; canonical Stage chart agrees on source with transported raw canonical chart. Use raw GoodChart and EqOnSource compatibility |
| StageBase | Assemble the six small field lemmas; only SBase.A1 is an input |

R2 collar transport will use the common fields of ParentCollarR2 directly, never a conversion to the false R1 ParentCollar. The R2 A2 target gives arbitrarily small collars, so choose a parent width no larger than the A4 child width; use the exact R2 plug without post-hoc shrinking of its charts. Record every remaining collar field individually; freeze only unproved obligations relative to the now-constructed base.

Three failed construction probes per new module; official receipts only through environment/build.py. No writes outside scope, network, sub-agents, Git changes or environment edits.

## R2 observed field disposition

StageBase is constructed from A1 alone. Every collar field is proved or constructed except: (1) openness of the fixed map on each phase window, (2) parent piece-chart compatibility with the constructed base, (3) child piece-chart compatibility with the constructed base. Continuity plus window injectivity have been proved, so full IsOpenEmbedding is reduced to IsOpenMap. The gap jointly selects admissible Halves, ParentCharts and these three properties; it does not demand them for every profile allowed by A2. Existence of Halves and ParentCharts is already supplied by A4/A2R2/plugR2.

R2 audit must walk the final theorem closures separately and reject any use of ParentCollar, pcollA2Target, pcollA3JunctionTarget, pcollParentHalfTarget, AssemblyResidualTarget or the R1 assembly theorems. Shared unchanged corner/outside definitions remain allowed. The original theorem remains incomplete.

# Continuation 2: discharge frozen CollarResidualTargetR2

R1/R2 sources and manifests remain unchanged. New SBA5ResidualR2* modules only. Probe the completed SBaseChildCompat and PCollHomeo suppliers first.

(a) Openness: prove closed-child-half openness from explicit coordinates; prove openness from blockwise preimages using the finite closed block cover; glue parent and child half images using incidence and core trace. This part is independent of the chosen off-seam base.
(b) Parent/base compatibility: reduce transported charts to raw same-block transitions; use canonical disjointness for other blocks. Check the actual base retains the raw chart shape required to invoke corner/outside/junction smoothness.
(c) Child/base compatibility: use A4 childChart_normal_compat for raw normal charts, and explicit block-family transitions for other literal chart shapes, then transport.

Potential interface issue to test: RawAtlas contains only I/chart/cover/good/compat. rawAtlas_of_A1 discards the A1 shape conjunct and rawOfA1 uses Classical.choice of Nonempty RawAtlas. Such a choice is an arbitrary inhabitant of the weaker type; it is not justified to treat its charts as the literal A1 family. Do not silently replace the accepted base or claim this alone proves the frozen residual false. Formalize the exact choice fact and retain certified shape data in a new diagnostic construction if necessary.

Three failed probes per module; no new axiom, no modifications of frozen suppliers or prior accepted files. The original Poincare theorem is incomplete.

## Continuation 2 observed outcome

(a) Fully proved: collarOpenness_holds for arbitrary Halves, using a new closed-child-half open embedding and finite closed block-cover openness.
(b) Proved the exact same-block raw-compatibility-to-selected-base transport reduction. The proposed literal A1 smoothness reduction cannot currently be completed for the frozen selected raw atlas: RawAtlas has only I/chart/cover/good/compat and rawOfA1 takes arbitrary Classical.choice of Nonempty RawAtlas.
(c) Proved transport of the completed A4 childChart_normal_compat for literal normal charts. The selected family's normal/literal shape premise is not supplied by the current RawAtlas contract.

Independent construction attempts: direct use of literal-family classification encounters the discarded conjunct; the GoodChart/canonical route supplies only interior transition compatibility; retaining the classification in CertifiedRawAtlas succeeds but produces a different certified value that cannot silently replace the frozen base. The latter is delivered as a diagnostic repair candidate, without changing accepted files or asserting an equality with the old selection.

The exact frozen residual is reduced by a proved iff to the two compatibility families. It is not discharged; no R3 theorem is asserted and no new compatibility hypothesis is concealed in one. This is a proof-interface blockage, not a compiled counterexample or non-derivability theorem.

# Continuation 3, authorized certified-base revision

Build BaseR3.certifiedFamily by choice of the STRONG CertifiedRawAtlas type. Only project to RawAtlas when passing the family into baseOfRaw. Keep a theorem exposing the literal/canonical certificate for every selected index. Construct baseOfA1Certified with all existing off-seam field proofs.

Freeze CollarResidualTargetR3 by substituting baseOfA1Certified into the exact R2 residual. Reuse the proved collarOpenness_holds.

Child compatibility cases: canonical charts use GoodChart. Normal charts use the exact A4 childChart_normal_compat. Plumbing and port cases use outer-collar/port separation. Outer and rim cases reduce to explicit outside coordinate changes, with the rim square-root inverse smooth away from the zero-depth corner. Transport raw compatibility through raw_transition_to_base and identify the fixed Stage child chart on its source.

Parent compatibility cases: construct/identify a raw parent chart on its off-core piece. Reduce same-block transitions to the literal certified A1 shapes. Use corner-smoothness for local plumbing coordinates, outside-A3 for the outside arc, and junction-A3 R2 for the junction pieces. Different blocks are disjoint off seams. Check existential junction parameters against the chosen ParentCollarR2 witness when applying the target.

Probe PCSSmooth, PCSOutside and PCSPlug before the two-hypothesis corollary. Official receipts only in build, wrappers only, three failed attempts per module. Each unfinished obligation is attempted directly in a small module. All prior accepted files remain covered by their freeze manifests.

## Continuation 3 field disposition

| Field | Certified-base construction and result |
|---|---|
| `StageBase.ι` | `BaseIndex` of the raw projection of the selected `CertifiedRawAtlas` |
| `StageBase.chart` | `BaseR2.baseChart` restricts each certified raw chart to `offBlock` and lifts through A0 |
| `StageBase.off_seams` | `baseChart_off`, with off-seam membership carried by the subtype |
| `StageBase.cover` | `baseChart_cover`, from the certified raw cover and A0 off-seam openness |
| `StageBase.reads` | `baseChart_reads`, from each raw chart's `GoodChart` boundary reading |
| `StageBase.compat` | `baseChart_compat`, using raw compatibility and off-seam disjointness of different blocks |
| `StageBase.canon` | `baseChart_canon`, using `GoodChart` compatibility and canonical transport |
| Collar openness | Reuse `R2.collarOpenness_holds` |
| Collar child geometry | Select the explicit `SBase.childMap` at the chosen parent width |
| `SeamCollar.childChart_base` | `R3.child_compat_certified_base`, for every base index and every phase |
| `SeamCollar.parentChart_base` | Unresolved parent raw-chart compatibility with the certified shapes |
| Other collar fields | `assembleCollarR2` reuses the accepted geometry, injectivity, embedding, avoidance, boundary and chart formula proofs |

The child proof covers NormalChart, plumbing, outer, rim, port and canonical cases. The rim lemmas allow the full frozen `η < normalRadius` range. The parent-side prerequisites now include cutoff agreement, derivative flatness and a smooth clipping construction. The preliminary profile-localization candidate stopped after three failed probes. The exact remaining family is `ParentCompatibilityTargetR3`, proved equivalent to the frozen `CollarResidualTargetR3`.

The compiled assembly keeps this parent/residual premise explicit. The requested seven-leaf assembly and two-leaf terminal remain pending. Current conditional terminal inputs are recorded in REPORT.md and HANDOFF.md.

## Continuation 5 certified collars

Freeze ParentJunctionCertified at the exact collar profile and cutoff scale, together with pcollA2CertifiedTargetR2 and its forgetful implication. Freeze ParentCompatibilityTargetR4 for every certified collar. Use the proved PCS suppliers directly. Thread a certified collar chosen at each seam into concreteHalves, collarOpenness_holds, child_compat_certified_base and assembleCollarR2. Parent compatibility will reduce chart transitions to local, outside and cone formulas. The cone inverse uses smoothness on the open junction box and the certified invertible derivative up to depth zero. Count strikes only for official builds. The old profile-localization approach is dropped by lead decision.

Continuation 5 disposition. Certified interface and universal certified-parent target are frozen. The certified conditional stage and smooth terminals compile with exactly two inputs. Junction inverses at depth zero, local/outside model inverses, raw parent charts, off-seam transport and canonical/boundary reductions compile. Main parent compatibility reached three official failures and stopped. Canonical transition smoothness and common boundary-chart construction remain open. The requested one-input smooth terminal remains pending. The final audit and verification records are REPORT.md, HANDOFF.md and VERIFICATION_R4.json.

Continuation 6. First prove the standalone compatibility-on-parameters translation. Apply it to the raw parent chart and canonical block charts, then transport to Stage. Normalize phases by integer periodicity, split boundary representatives and prove the three transition families. Every module is at most 250 lines and must have a passing probe before its official build. The excluded ParentCompat module remains evidence only.

Continuation 6 disposition. CanonicalBridge and PhaseNormal complete. Three boundary modules compile strict-phase neighbourhood formulas and smooth inverse data. Common boundary charts and endpoint gluing remain open. BoundaryCases records the three sufficient remaining conditions. ParentCompat2 and Terminal compile with those conditions explicit. The requested unconditional parent and one-input smooth terminal remain pending. All eleven official builds follow byte-identical passing probes and exit 0. AuditR4b and VERIFICATION_R4b.json record cumulative safety, hypotheses and unchanged freezes.

Continuation 7 route check. HasCommonBoundaryChart quantifies block charts, while baseOfA1Certified is a Stage atlas. The relevant block object is CertifiedRawAtlas.raw, whose compat field proves pairwise compatibility of its indexed charts. Its literal certificate is one-way. The frozen case input e has A1Shape and need not carry a selected-atlas index. Therefore raw.compat applies directly after explicit index identification or an additional proved comparison with the arbitrary literal chart. Compat is global on the entire overlap. First prove restriction stability and an iff localising Compat near every actual overlap point. Then identify HasCommonBoundaryChart with compatibility of a parent-chart restriction near x. A restricted selected chart can be used once its membership and local parent transition are established. These facts justify local analytic work but do not discharge the literal-shape comparisons. No frozen statement is changed.

Continuation 7 disposition. CommonLocality proves both compatibility localisation and the common-chart neighbourhood iff. CertifiedCommon proves the indexed-atlas step with explicit membership and arbitrary literal normal-pair compatibility. CommonLocal/Outside/Cone prove case localisation equivalences; Outside also reduces endpoints to Cone. PhaseChartCompat proves affine integer transitions and transfer from centered model windows. Actual local/outside/cone coordinate-record constructions and arbitrary-shape comparisons remain open. Final is conditional on the unchanged three case Props and certified A2. All eight official builds follow identical passing probes and exit 0. AuditR4c and seventeen manifest checks pass.

Continuation 8 indexing check. certifiedRawAtlas_of_A1 builds one witness with index I plus canonical block labels, where I and its chart family come from the existential A1BlockFamily. A1BlockFamily requires one-way shape classification and pairwise compatibility of that family. certifiedOfA1 then applies Classical.choice to Nonempty CertifiedRawAtlas, so consumers retain raw/shape certificates and do not get a computation rule identifying the chosen index type with that witness. The frozen type does not enumerate every A1Shape chart. Literal equality identification is therefore unavailable from the construction. The compatibility form can be proved by comparing arbitrary literal charts with the concrete standard SBase.BaseIndex charts on neighborhoods, then using their pairwise compatibility and raw.cover. First develop the literal Formula restriction/uniqueness bridge and these local standard-chart comparisons. This is additional analytic comparison work, not an index extraction. No case restatement or impossibility is inferred solely from the one-way certificate.
