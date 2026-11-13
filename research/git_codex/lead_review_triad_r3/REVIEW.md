| Question | Verdict (ARGUED) | Evidence / limit |
|---|---|---|
| 1. Honest cancelling 2/3 pair; R2 corner | **PASS_WITH_SCOPE** | R2's contradictory identification is removed. Corner, two heights and inequality rechecked, COMPILED `003-ReviewChecks`. No contradiction from R3 fields plus a label was found. **A nonempty-pair inhabitant is not established by this review or this packet.** |
| 2. Product non-vacuity; canonical boundary | **PASS_WITH_SCOPE** | Honest nonempty no-handle product, actual empty adjunctions and singular homology. Boundary is the same filtration's connecting composite, COMPILED `003-ReviewChecks`. This tests zero handles only. |
| 3. Fitness for §10 H2 / exchanged boundary | **MAJOR** | Useful standalone local contract, but the named consumers still take the old supplier types. No typed bridge or original-exhaustion/side-free realization is delivered. |
| 4. Integrity / every owned declaration | **PASS** | All source/receipt/freeze/commit bindings match (ARGUED mechanical checks, `INTEGRITY.json`). Independent all-owned and closure audit COMPILED `003-ReviewChecks`; 548 supplier declarations covered. |
| Overall | **MAJOR for §10 supplier readiness; retain proved packet with scope** | No new BLOCKER or unsafe proof found. Neither an honest cancelling-pair term nor a usable §10 adapter follows from the proved product/local-incidence results. |

Evidence convention: every assessment, source interpretation, verdict and recommendation is **ARGUED** unless explicitly marked **COMPILED** with a run ID. COMPILED scratch checks concern the imported, receipt-bound objects; they are not fresh builds of supplier dependencies. The review's final check module is also **COMPILED `ReviewChecks-001`**, exit 0, no warnings; it rechecks the same statements and audit as scratch `003-ReviewChecks` (official receipt in HANDOFF.md). The full original theorem remains UNPROVED.

Paths below: **T**, **I**, **N**, **P**, **A** denote respectively `source/TriadContractR3Target.lean`, `Instances.lean`, `InstanceNoHandles.lean`, `InstanceOnePair.lean`, `AuditR3.lean` under `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_triad_contract_r3`. **C**, **S** denote `Section10CanonicalR3.lean`, `Section10SkeletonTargetR3.lean` in `lead_section10_skeleton/source`. **G** denotes `lead_triad_interface/source/CompactTriadGeometry.lean`. These are file:line references, not claims of additional compilation.

### 1. Every obligation for a nonempty final handle

ARGUED — the following inventories all fields of `OneTriad` and the records it requires; none is discharged for a nonempty pair by the delivered no-handle term.

| Location | Fields / obligations |
|---|---|
| T:173–188 | `compact`, `hausdorff`, `manifold`, `lower_manifold`, `upper_manifold`; `faces` with closed disjoint `lower`/`upper`; `boundary_eq`; both `EndCollar`s; `resident`; `filtration`, `homology`, `classes`, `marks`, `regular`. |
| T:110–122 | Each end collar has `face`, closed `embedding`, exact `range_eq`, `smooth`, an actual `collar`, `zero_target`, `zero_eq`, `face_iff`, and both smooth directions on their domains. |
| T:58–69 | `initialFaces`, `middleFaces`, `two`, `three`, both `Layer`s, `initialProduct`, `initial_lower`, `initial_upper`, `initial_bottom`. An honest elementary pair supplies two = three = 1, not empty labels. |
| T:25–41 | Each layer: `inclusion`/`inclusion_embedding`, `attach`/`attach_embedding`/`attach_upper`, `cells`/`cells_embedding`, actual adjunction `quotient`, `old_eq`, `cell_eq`, `seam`, `lower_eq`, full `upper_eq`. Aggregate embeddings require the finite families to be disjoint. Foot/free-face corners are retained. |
| T:71–98 | `orientationTwo`, `orientationThree`, `twoBasis`, `threeBasis`, `two_generator`, `three_generator`; `Classes.map`, `square`, `faithful`. Bases are on actual handle-pair and stage-pair singular groups; generator equations use these very characteristic maps. |
| T:100–106 | `ascending`, `descending`, their closed embeddings, `belt_eq`, `foot_eq`, in the SAME characteristic middle upper face. |
| T:147–168 | `height`, `smooth`, `lower`, `upper`, `cuts`, `cut_order`, `regular`, `collars`, `initial`, `middle`, `initial_upper`, `middle_upper`; `initial_transport`, `middle_transport`, both start/end equations and both lower-fixed equations. Each `LevelCollar` additionally has `base`, `collar`, `level_source`, `level_target`, `height_eq`, smooth forward/inverse; its `ClosedFour` base has carrier/topology/charts/compact/hausdorff/manifold (T:125–143). |
| T:189–208; G:83–94 | `twoSmooth`, `threeSmooth`, both cells' smoothness and injective derivatives, both feet's smoothness in regular realizations. Each `StandardHandleSmooth` requires charts, manifold, Euclidean-coordinate smoothness/injective tangent, exact boundary, foot/free collars. Each inherited face collar additionally requires `charts`, `manifold`, `smooth`, `tangent_injective`, `collar`, `zero_in`, `zero_eq`, `face_iff`, `forward_smooth`, `inverse_smooth` (G:19–33). Those source handles use the inherited two-boundary-coordinate corner model G:13–14; the final X uses the side-free half-space model T:12–13. |

ARGUED — no individual field or combination in this inventory was shown unsatisfiable from an existing 3-handle label. This is a bounded review result, **not a proof that a cancelling pair inhabits the full record**. The nonempty case still needs compatible topological adjunctions, smooth corner realizations, regular collars/transports, marks and actual homology bases simultaneously. The product witness cannot certify these per-label obligations.

COMPILED `003-ReviewChecks` — `corner` is an explicit pair of unit coordinate vectors, with proofs `corner_foot` and `corner_free`. For every `j : Fin D.three`, `corner_characteristic_old` and `corner_characteristic_upper` reproduce the two characteristic memberships used in the R2 BLOCKER. But `corner_heights` gives height `cuts 1` at the **regular** middle image of its attached foot, and height 1 at the **characteristic** cell point. `corner_predecessor_ne` rechecks `predecessor_transport` at that actual corner. The seam identifies the characteristic inclusion with the cell, not the regular middle realization with the cell (T:37,156–165,235–246).

COMPILED `003-ReviewChecks` — `old_identification_false R j same : False` requires the EXTRA assumption `same : ∀ b, (R.middle b).val = D.threeLayer.inclusion b`. That is precisely the obsolete identification, **not an R3 field**. There is no claimed derivation of False from R3 fields and j alone. Thus the specific R2 BLOCKER does not survive this revision. For zero handles, `product_nonempty`, `product_lower_nonempty`, `product_upper_nonempty` also refute the former universal empty-upper conclusion.

ARGUED — the transports are continuous lower-fixed homotopies only. They do not promise embeddings at every time, an ambient isotopy, a relative diffeomorphism, compatibility of the two transports, or a complete Morse critical-point model. A later consumer needing these must prove them. `predecessor_transport` proves necessary separation, not existence of a transport or a handle pair.

### 2. Honest empty example and same-source homology

ARGUED — N:15–26,45–52 and I:291–314 describe the literal smooth product `Sphere4 × unitInterval`, with nonempty lower and upper faces, empty side, and its intrinsic boundary. N:70–115 and I:123–160 supply actual smooth end collars. I:161–241 supplies the derivative/submersion and smooth regular-level collars. Cuts are 1/3 and 2/3; the regular images are compressed product sublevels with explicit lower-fixed transports (N:142–154; I:243–289).

ARGUED — I:16–48 uses the actual empty-family attaching/cell maps and the homeomorphism from their adjunction quotient (N:121–140). Identity characteristic inclusions and `old = univ` (I:50–51) are correct when no cell is attached. They are distinct from the regular sublevel maps. Empty-domain elimination in per-label fields is legitimate here; it supplies no evidence for nonempty labels.

ARGUED — homology is not replaced by an arbitrary module. N:157–163 invokes the proved vanishing of `H_n(X,X)`; N:172–210 constructs the deformation retraction onto the lower face and uses the actual pair exact sequence to prove vanishing of `H_3(X,lower)`. Therefore `LinearEquiv.ofSubsingleton`, zero `Classes.map`, and injectivity from a subsingleton domain (I:84–113) express actual vanishing in this example. Their use is not a shortcut making a purported nonzero-handle calculation trivial. The inherited `RelativeMaps.lean:34–55` defines pair maps on quotient singular chain complexes; `RelativeVanishing.lean:11–24` proves whole-pair vanishing.

COMPILED `003-ReviewChecks` — `boundary_is_same_composite` is reflexive equality with
`threeBasis → H₃(X, old₃) → H₂(old₃) → H₂(B) → H₂(B, old₂) → twoBasis coordinates`.
The middle arrow uses the inverse of the SAME embedded old-stage inclusion. `export_is_canonical` forces every coefficient export to equal this boundary. The audit verifies boundary/trace/class-map exports are definitions rather than independently writable projections (T:81–98,212–230). `class_lift_unique` also proves two supplied lifts satisfying the square coincide by `faithful`; existence remains an input.

COMPILED `003-ReviewChecks` — the product boundary is zero and `OnePair.orientedIncidence = 1`. ARGUED — P:19–67 genuinely computes the smooth factor-sphere derivatives, unique hit and determinant sign in a common product frame. It contains no `OneTriad` pair term, tubes, five-dimensional adjunction, characteristic homology bases, or equality of this number with a triad boundary. It cannot be used as such a comparison.

### 3. MAJOR: §10 consumers still require a bridge

ARGUED — C:24–28 requires the OLD `CompactTriadInterface.CompactTriad U`, `RelativeFiltration`, `HandleHomology`, and `RevisedSphereRecord`. C:42–57 then binds carrier/faces/middle/sphere/tube maps and incidence to a `Relative23`. `BlueprintR3.Bexport/Xexport` require these exports for every B/X chunk (C:71–77); H2 quantifies that blueprint and its remaining geometric meaning (S:23–25,41–43). The exchanged-boundary target reads that OLD canonical export (C:90–98). These source files do not import `TriadContractR3Target` or consume `TriadContractR3.OneTriad`. A second record called R3 is not a typed replacement.

ARGUED — side-free scope and omission of an ambient parameter are reasonable for a local lemma. They do not intrinsically invalidate the product. They leave these required consumer obligations:

1. A typed adapter/refactoring taking the SAME `OneTriad`, preserving handle indices, all characteristic maps, oriented generators, incidence, class lifts and marked tubes. No unrelated coefficient field or assumed product may replace this comparison.
2. For each actual B/X chunk, a suitable embedding/homeomorphism into the SAME `W U`, with carrier, lower/upper/middle and trace equations, compactness/collars, and provenance from the chosen `OriginalRealization U`, selected tails and original Morse/slab data. The weak transports alone do not give that provenance.
3. A proof that those chosen chunks really have empty side boundary, with the needed relative protection/gluing. If they do not, a separately designed and reviewed side-boundary extension is required. This review does not assert either geometry without a producer.
4. The canonical B-class-to-tail basis comparison, and the actual six-dimensional exchanged-boundary/intersection comparison with the augmented K indices and oriented geometric signs. A local +1 in `S² × S²` is insufficient. Topological post-Whitney exchange/cancellation and marked assembly remain separate obligations, as `SKELETON_R3.md` already records.

ARGUED — this is a missing integration/geometry result, not a false theorem in the packet. The standalone scope should be retained explicitly until those adapters are proved; no H2, exchanged-boundary target, or original theorem is discharged here.

### 4. Integrity and complete owned audit

ARGUED mechanical checks — all five mathematical/audit sources, REPORT, HANDOFF, freeze and FILES manifest are byte-identical to commit `a5b342239`. All 115 manifest entries match. All five official supplier receipts bind current source, snapshot, log, environment and object; each records exit 0 and no watchdog kill. Import resolution selects byte-identical reviewed objects. The target SHA-256 is `e25817ffb0f7a35e430a1464265488115e0b48ec4447e015e59172b76ea1c249`, matching `TARGET_FREEZE.sha256`. Details are in `INTEGRITY.json`. No supplier official build was rerun.

ARGUED mechanical check — no forbidden proof tokens or new axiom declarations occur in the five source files. A raw text match of the word “axiom” in A:63 is an error-message string, not a declaration. Comment/string-aware code scanning is separately recorded.

COMPILED `003-ReviewChecks` — independent enumeration with private/export filtering disabled audits **97 N + 35 P + 314 T + 102 I = 548 supplier declarations**, plus 22 reviewer declarations. Every name is printed in its archived log. Each is checked for owned axioms, unsafe/partial/implemented-by flags and transitive `collectAxioms`; a separate multi-root traversal covers **46,413 constants**, including types, opaque bodies, mutual inductives, constructors and recursor rules, throwing on unresolved constants. Its only axioms are `propext`, `Classical.choice`, `Quot.sound`. The supplier's AuditR3 source creates no declarations; its recorded audit covers the same supplier inventory. Mechanical set comparison of both logs finds exactly the same 548 names, with no omissions or extras (`INTEGRITY.json`). This is a complete owned-declaration safety audit, not 548 separate geometric existence theorems or a rebuild of the inherited library.

### Required changes / evidence before broader acceptance (ARGUED)

- Supply and independently review a complete nonempty cancelling-pair `OneTriad`, with its actual canonical boundary comparison. This review did not inspect or wait for the other worker's construction.
- Supply the §10 typed bridge and actual original/side-free geometry above before treating this packet as an H2 or exchanged-boundary supplier.
- Keep the current product and local incidence claims at their exact scope. No repair to their proved statements is requested by this review.
