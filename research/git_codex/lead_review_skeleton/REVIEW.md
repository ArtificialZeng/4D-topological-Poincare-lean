# Independent review of the conditional Freedman §10 skeleton

2026-11-11. LEAD-CX-REVIEW-SKELETON. Reviewer: Codex, under Claude's lead.

**Verdict: retain the four final conditional implications; do not freeze H1–H6 as mathematical targets yet.** The packet accurately advertises its incomplete status. Its principal concrete mathematical defect is H3's unaugmented X-handle pairing. The other principal defects are unspecified geometric predicates and missing connections between actual handles, Whitney data, returned charts and exchanged traces. No unconditional node or original theorem is established.

## Reading the evidence labels

**ARGUED** means source comparison, inspection or mathematical reasoning, not a Lean proof. Unless a passage or table cell explicitly says **COMPILED**, it is **ARGUED**, including every semantic verdict, quotation, proposed fix and task-size estimate in this report. **COMPILED** means checked in this review's scratch through the authorized runner, with the exact scope stated. Scratch is **not official proof evidence**, a fresh build of the dependency closure, or evidence of geometric existence. Importing a definition does not verify its intended meaning.

The citation-check skill was used in document-only mode: the claim inventory was extracted first, then checked against the supplied primary text and local sources. Its interactive extraction checkpoint was superseded by the explicit non-interactive brief. No internet sources, installations, Git operations, sub-agents, or modifications to reviewed files were used. Writes are confined to this review scope. The other active scope's `dev/` was neither read nor touched.

Paths abbreviated below:

- `G`, `T`, `L`: respectively `source/Section10Geometry.lean`, `source/Section10SkeletonTarget.lean`, `source/Section10Skeleton.lean` under `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_section10_skeleton`.
- `S`, `RPT`: that scope's `SKELETON.md`, `REPORT.md`.
- `F`: the supplied `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/sources/freedman1982.txt`. Line numbers are actual text-file lines. Printed page numbers are also given; H1 necessarily starts before p.442, and the Whitney framing definitions are on pp.437–438.
- `TT`, `TP`: `OriginalRealizationTerminalTarget.lean`, `OriginalRealizationTerminal.lean` in `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/top_chain_terminal/source/`.

## Verdict per node

| Node | Primary verdict (ARGUED) | Meaning and qualification | Scratch check |
|---|---|---|---|
| H1 improved ends | DESIGN_GAP | Most five-improvement invariants are recognizable; neatness, exchange realization and exact protected closed-tail control remain to define. | COMPILED: actual StepControl expansion and permissive-interpretation reduction. |
| H2 blueprint / relative 2–3 presentations | DESIGN_GAP | Raw triads and sphere lists are too weak: no relative handle filtration, intrinsic faces, or geometric boundary/basis comparison. | COMPILED: the independent boundary-map erasure; permissive reduction. |
| H3 both middle tower systems | TOO_STRONG | Requires a square isomorphism on **X's own handles**, whereas Freedman's nonsingular pairing uses the augmented A-system including pushed K complexes. Also has major design gaps. | COMPILED: `(B.Xhandles i).three = (B.Xhandles i).two` follows from `T.pairing i`. |
| H4 flat framed threading / return | DESIGN_GAP | Bare threading is correctly conditional, but there is no concrete relative standardness, Whitney-framing or same-track return interface. | COMPILED: exact HandleThrough and model transport types inspected. |
| H5 deferred Whitney action | DESIGN_GAP | Raw GrandIsotopy is vacuous as an action specification; all geometric action lives in an uninterpreted predicate. The chosen H4 charts are not retained. | COMPILED: identity GrandIsotopy and H5 for the permissive interpretation. |
| H6 exchanged compact products | DESIGN_GAP | Product charts are the desired **output**, but their production by the specified isotopy/exchange is absent; shared seams and trajectories remain unspecified. | ARGUED: field/type inspection; no H6 witness constructed. |
| H7 compact block charts | FAITHFUL | Exact sufficient terminal input on actual W. It is not yet the result of H6; generic charts need not use its chunk cover. | COMPILED: exact target, same-U identities and local final link. |
| H8 same-W bare product | FAITHFUL | Exact unmarked product needed by this project's terminal, weaker than the fully relative general proper h-cobordism conclusion. | COMPILED: exact local statement and Own solver aliases. |
| H9 original conclusion | FAITHFUL | Unchanged universe-polymorphic topological Poincaré conclusion; requires the universal Own solver, not one local product. | COMPILED: literal terminal projection at universe u and composite. |

The H3 TOO_STRONG verdict identifies an unsupported extra constraint on the specified handle presentation, not a compiled counterexample to Freedman's theorem, nor a proof that every possible presentation violates it. No whole H1–H6 predicate is declared universally vacuous: they retain substantial concrete requirements and depend on a fixed external D. The particular **raw H5 action** is vacuous, and the arbitrary interpretation boundary is real.

**ARGUED.** Packaging a node's desired conclusion in an existential output record is not by itself a circular proof. In particular H1's improvements, H2's basis, H3's towers and H6's products must eventually be outputs of genuine producers. Projecting those fields from assumed records proves only a conditional projection. The reviewed packet does not mistake those projections for producers.

## (a) Source sentences and node-by-node assessment

### H1 — T:20–22; G:61–95

**ARGUED.** Freedman, pp.440–442, F:3474–3478: “The first improvement is simply to delete from each Wn all its compact connected components.” The second makes the maps on π₀ isomorphisms “for all n > 0.” F:3501–3509 makes relative π₁ zero against either physical end; F:3510–3515 defines the odd/even negative boundary and kills relative H₂. F:3530–3532: “The fifth improvement, to make [π₁(Fr Wn)] = 0 for all n, is accomplished by the back and forth trading of 5-dimensional 2-handles in interior (W) and with attaching region in Fr(Wn).” Bracketed formula is the normalized OCR formula; no missing diagram is reconstructed here.

**ARGUED.** `no_compact_components`, both path-component bijections, both relative-endpoint path-deformation conditions, alternating relative integral H₂ and basepointwise trivial frontier groups express the intended invariant content, provided the tails and traces are neat manifolds of the intended kind. `RelativePi1Zero` is an appropriate relative-endpoint path formulation when combined with the component condition. `Pi1Iso` uses actual inclusion maps and accounts for components. Neither supplies smooth embedded handle exchanges. `frontier_pi1` correctly says each component has trivial fundamental groups; no unjustified connectedness is imposed.

**COMPILED / ARGUED distinction.** `StepControl` was printed in scratch: it includes **all** t in the interval, both deformations, and loop-nullhomotopy control in W and in both physical ends. It was not weakened to endpoint-only control. However G:93–95 applies it outside `closure ((tail n)ᶜ)`, i.e. on **interior tails**. **ARGUED:** this is not literally the source's closed-tail statement. Nesting provides a two-step buffer: `tail (n+2) ⊆ interior (tail (n+1))`, so one can recover full closed-tail control after suitable subsequence selection. That buffer lemma and the actual protected reindexing should be explicit; I did not compile that lemma. The proposed exchange interpretation must preserve all five StepControl conjuncts and the physical ends, not merely cofinality. `original_comparison` is a cofinal comparison, not an exchange trace.

### H2 — T:24–27; G:99–179

**ARGUED.** Freedman, p.444, F:3614–3621: “(Bi, d− Bi) has a 2 & 3-handle body structure with the boundary map of the integral chain complex generated by these handle identically zero.” He then requires the **handle** basis of C₃ to represent a basis of H₃ of the improved tail pair. Spec4 identifies X and its two π₁-isomorphisms. The essential construction of X is p.446, F:3712–3719: “By sliding underneath this handle body the 3-handles of Y+\B and reordering the levels we find a 2- & 3-handle decomposition for X”.

**ARGUED.** `RelTriad` supplies compact sets and a marked side product, but not a five-dimensional manifold with corners, intrinsic boundary, disjoint face interiors or a relative handle filtration. `Relative23` supplies continuous embedded spheres and trivial normal-neighborhood models, but no critical points, handles, attaching maps, belt spheres, relative realization or origin in R. Its linear map has no equation relating it to intersections of those spheres. `Blueprint.homology_basis` is an abstract basis of the right relative singular module, but has no map identifying a particular handle generator with its basis vector. MissingDefinitions comments recognize these gaps; they do not fill them.

**COMPILED.** For every `Q : Relative23 Z`, `{Q with boundary := 0}` is still a `Relative23 Z`, with unchanged middle, spheres and tubes. Thus the stored zero map alone cannot certify zero algebraic intersections. This is a defect in the unfinished presentation, not a claim that the source's zero-boundary condition is wrong.

**ARGUED.** Seven arrows/eight spaces is the correct reading of F:3628–3631: the seven intermediate/target compact manifolds exclude the original source and include the final target. `SevenDeath` has precisely that combinatorics. But its endpoints are arbitrary sets; the three Spec5 inclusions, slab incidence, parity and inherited subdivision remain undefined. The supplied text omits the formulas/graphics at F:3625–3628. I cannot certify the three vertex-string labels in S:134–137 from this text; obtaining the relevant primary scan is a prerequisite to freezing them. No guess about the diagram is a reviewed fact.

### H3 — T:29–32; G:183–208

**ARGUED.** Freedman, p.448, F:3779–3781: “Theorem 10.1 can now be applied to find disjointly imbedded π₁-negligible Whitney towers {T} pairing the intersections between the spheres”. For the other construction, p.449, F:3826–3833 explicitly combines honest ascending spheres of X with the immersed components of K⁺ and K⁻: “Call the total collection {A's}.” P.450, F:3851–3853 inserts towers “pairing all the excess geometrical intersections” and obtains a negligible **union** of D, A and towers.

**ARGUED.** A finite family of model towers in a subset of W is not such a Whitney system. Missing are its attachment to the specified Whitney circles, the induced framing, sphere/complex immersions and their main sections, integral and group-ring intersection data, duals, parity, complement negligibility, and the gradient push maps. K⁺, K⁻ and main sections are presently unstructured sets. Bare family counts can be zero regardless of the number of actual intersections; **COMPILED:** `noTowers S : TowerFamily S` exists for every S.

**ARGUED, principal defect.** G:208 is an isomorphism

`(Fin (Xhandles i).three → ℤ) ≃ₗ[ℤ] (Fin (Xhandles i).two → ℤ)`.

Freedman's pairing is D versus the **total A collection**, including the K complexes; see F:3841–3843 and the comparison with the six-dimensional exchanged chunk at F:3863–3874. The extra contributions are precisely why one cannot silently replace that collection by X's ascending spheres alone. X itself is not asserted to be an acyclic h-cobordism. **COMPILED:** taking finrank of G:208 forces equality of X's two handle counts. **ARGUED:** this is an unjustified restriction; a missing Prop field cannot repair the wrong fixed index types. Replace the codomain by a geometrically indexed augmented ascending system and identify the actual intersection map with the exchanged chunk's boundary map.

**ARGUED.** The N chain's first death plus six further deaths matches the two distinct uses on p.448. The M record requests fourteen successive deaths starting at X's bare middle, but does not locate M¹ or M^(8/14), identify mini-slabs, or record which death supplies which group-ring calculation. The source explicitly uses M¹, M^(8/14), M². I have **not** shown that fourteen deaths are impossible; their precise factorization is an additional design/proof obligation, not something established by choosing `Fin 15`.

### H4 — T:34–38; G:212–215,283–287

**ARGUED.** Freedman, p.450, F:3875–3879: “Through each Whitney tower thread a topological 2-handle (by Theorems 5.1 and 1.1).” The next sentence requires sliding these handles “along gradient lines of the Morse function back into the level in which their containing tower was first constructed.” The original B towers were pushed with K and must be included as well as the new X towers.

**COMPILED.** The existing `Consumers.HandleThrough W` asserts an existential closed embedding of `CompactHandle (rootKinks T)` into the ambient level, with image in the tower image and exact agreement on the framing-corrected root solid torus. `handleThrough_of_modelTowerStandard` transports `ModelTowerStandard T m` by composition with the actual tower embedding. There is no additional standardness theorem hidden in this transport.

**ARGUED.** This is useful partial data. It does not identify the marking with the actual Whitney framing or give smooth relative collars at the sheets, returned charts, protected flow tubes, and support compatibility. In a genuine four-manifold the interior of a same-dimensional handle embedding supplies local product coordinates by invariance of domain; the objection is not that every interior core point lacks flatness. The omitted attachment/collar/framing and return comparisons are the important deficiencies. Make the chosen handles and their return maps **data**, not just a Prop called `Threaded`, and carry those data into H5. The exact standardness dependency is detailed below.

### H5 — T:40–44; G:218–236,288–292

**ARGUED.** Freedman, pp.450–451, F:3884–3886: “Now the topological coordinates of the 2-handles allows the usual formula to produce ‘Whitney tricks’ at all the levels”. These “amount to an ambient topological isotopy ... of descending 3-manifolds.” F:3889–3892 requires the relevant moved B three-handles to miss the two-handles, and F:3897–3900 requires the exchanged pairing to be geometric delta with standard transverse points.

**COMPILED.** The identity level homeomorphisms with empty support and boundary set equal to `univ` give a `GrandIsotopy T` for every T. With the permissive interpretation of MissingDefinitions, this proves `H5Target` for every T. **ARGUED:** hence the record is an isotopy container, not an action specification. The author's disclaimer is accurate. A faithful action relation must refer to the selected sphere/complex/handle maps and their actual moved images, identify the intrinsic boundary, specify the local transverse chart, and extend/taper in five-dimensional collars. Compact support on each level and local finiteness of those level supports alone do not specify the supports of the extended handle-trace moves. H5 also does not take the H4 returned-handle witness as an index.

### H6 — T:46–50; G:239–258,293–297

**ARGUED.** Freedman, p.451, F:3894–3901: “we have prearranged Zi to have a cancelling 2- and 3-handle body structure.” “Since the Morse cancellation lemma proceeds in the topological category each (Zi; d− Zi, d+ Zi) is a topological product.”

**ARGUED.** `TriadProduct` is a reasonable marked **conclusion**: actual carrier homeomorphism, identity on the lower face, the right upper-face characterization and agreement with the prescribed side chart. Supplying `CancelledChunks.products` therefore already supplies chunk products. This is acceptable as the *output of H5→H6*; it is circular if projected and advertised as a proof of cancellation. Neither H6 nor its producer is proved here, so that circular misuse has not occurred.

**ARGUED.** Missing are the actual post-isotopy handle traces, their relative topological handle structure, collars for simultaneous finite cancellations, shared-face incidence, proper scheduling, coherent complete trajectories and endpoint marks. H6 is indexed only by B, not by the actual H5 isotopy or H4 charts. `removed`, `added` and their closure formula are not a handle-exchange construction; they may be arbitrary sets. Closed carving may be correct after an explicit collared convention, but has not been verified and cannot be frozen from a set-theoretic picture alone.

### H7 — T:52–55

**ARGUED.** Freedman, p.451, F:3902–3904: “The proof is completed by observing that a product structure on (W; V, V') is obtained by following (never through more than two Zi's) the product structures in each Zi.”

**COMPILED.** H7 has exactly `Nonempty (CompactBlockCharts (W U) (P × unitInterval))`; the record requires compact source/target blocks, charts, overlap agreement, matching incidence and interior coverage by finite stage unions. Its puncture specialization is the existing terminal's ActualCompactBlockCharts. **ARGUED:** this is a faithful sufficient endpoint contract, although the compact blocks are not forced to equal the native Z chunks. The H6→H7 proof must build such charts from actual trajectories. A bound of two chunks does not by itself prove unique basepoint assignment, normalized time or continuity at changes of itinerary. S:271–284 correctly leaves this gap open and identifies the restricted horizontal seams of the earlier quotient interface.

### H8 — T:57–59

**ARGUED.** The same last sentence of Freedman gives the product; the general theorem also says it extends the prescribed side product (F:3271–3275, p.435). H8 asks only for the unmarked homeomorphism of actual W with P×I. This is exactly what the project's terminal consumes. It should not be described as a formalization of the fully relative general Theorem10.3. No unwanted extra boundary condition has been imposed.

**COMPILED.** H7→H8 reconstructed literally from `C.exhaustion` and `properExhaustionProductTarget_holds` compiles. The type is independent of the choice of R for a fixed U, as it should be for a bare topological product. No replacement cobordism is introduced.

### H9 — T:69–72

**ARGUED.** This is not an intermediate sentence in pp.442–451; it is the original conclusion reached using the outer reduction. Freedman's Theorem1.6, p.371, F:641–643: “If Σ4 is a topological 4-manifold homotopy equivalent to the 4-sphere S4, then Σ4 is homeomorphic to S4.” Its charted topological-manifold hypothesis is not a smoothness hypothesis.

**COMPILED.** `OwnH7Target` and `OwnH8Target` are definitionally the existing Type0 solver binders, including h, p, the puncture's c and hc, U and R. The universe-u projection to H9 and the composite compile unchanged. **ARGUED:** a single local `H8Target R` is insufficient for universal H9; neither the code nor the report makes that quantifier error.

## (b) DESIGN-OPEN records: retained data and missing data

All semantic assessments in this table are **ARGUED**. The COMPILED facts referred to are those separately identified above.

| Record / definition (G lines) | Useful data retained | What must be added or corrected |
|---|---|---|
| `Pi1Iso`, `Pi1Zero`, `RelativePi1Zero`, `Pi1Negligible` (28–49) | Literal inclusion, basepoints and component/path conditions. | Establish manifold/local path properties when interpreting component language; actually apply negligibility to the required **unions in the correct complements**, not arbitrary ambient sets. |
| `SmoothFourPiece` (53–57) | Four-dimensional smooth structure with possible boundary and smooth inclusion into actual W. | Immersion/neat embedding, intrinsic boundary and corners/collar compatibility; smooth inclusion alone is not an embedded-submanifold certificate. |
| `ImprovedEnds` (61–95) | Five improvement invariants, actual physical traces, relative singular homology, proper cofinal control. | Protected finite exchange traces, neat collars, roundings and explicit closed-tail/reindexing preservation. No fake equality to a previously augmented tail family. |
| `RelTriad` (99–117) | Compact subsets, named faces, actual side product and endpoint equations. | Compact smooth/topological 5-triad structure, intrinsic faces/corners, incidence/disjoint interiors, endpoint embeddings, and phase-dependent category. |
| `Relative23` (123–140) | Finite sphere lists, embedded normal-neighborhood models, middle set, linear map. | Real finite relative handle filtration on that triad; attaching and belt identifications, orientations, smoothness/transversality, incidence boundary map, comparison to R. |
| `SevenDeath` (143–150) | Seven literal zero-π₁ inclusions through compact four-pieces. | Diagram's three actual endpoint families, mini-slab identifications and inherited product subdivisions. |
| `Blueprint` (155–179) | Actual-W set carriers, two presentations, π₁ data, singular-homology basis. | Full Spec0–5 incidence and slab relative collars; parity; geometric chain-to-homology map taking **handle generators** to the basis; checked carving. |
| `TowerFamily` (183–187) | Closed embeddings of six-layer models, pairwise disjoint images. | Actual Whitney circles, attachments and framing, coverage of required intersection pairs, correct negligible union, genuine tower/model comparison; count0 must follow from zero required pairs. |
| `MiddleTowers` (191–208) | Actual-W nested levels, separate B/X tower families, names for K sets. | Fix augmented pairing indices; geometric maps and main sections; push/return tracks; first-death versus remaining-six uses; integral/mod-p primitivity and six-dimensional same-pairing proof. |
| `Threaded` (212–215) | Bare existing HandleThrough propositions on actual level subspaces. | Chosen embedded charts as Type-level data; Whitney framing/relative collars; B towers in pushed complexes; standardness provenance and same-track return maps. |
| `LevelIsotopy`, `GrandIsotopy` (218–236) | Joint forward/inverse continuity, identity start, compact level supports, locally finite level family. | Intrinsic boundary, exact action, support of collar extensions, compatibility of all moves and descending handle traces; retain the chosen returned charts. |
| `TriadProduct` (239–245) | Marked product on actual carrier, side agreement, upper face iff t=1. | Valid once Z is a genuine triad; prove it by cancellation, then preserve the relevant lower/side marks during that proof. |
| `CancelledChunks` (249–258) | Locally finite actual-W cover, proposed exchange sets, marked chunk products. | Index by actual isotopy and traces; genuine manifold/collar exchange, exact shared faces, complete-line equivalence and actual bottom/top endpoints. |
| `MissingDefinitions` (265–297) | Explicit **signatures** for seven missing relations. | Replace comments by concrete reviewed predicates/data. Arbitrary relations can impose anything, including conclusions; a signature is not a geometric definition. |

### Exact entry point for Casson standardness

**ARGUED.** It enters H4, not the terminal gluing. Freedman's Theorem5.1, p.393, F:1552–1558 embeds an S–B handle pair in any six-stage tower with the **same attaching region**, smooth on the retained Casson handle, with controlled frontier and matching first four spines. Theorem1.1, p.361, F:187–188 says: “Any Casson handle CH is homeomorphic as a pair to the standard open 2-handle”. The normal disk of that open handle is open. Addendum A, F:215–218 and 225–226, supplies a homeomorphism smooth on a collar of the attaching region. The p.438 Whitney-tower definition, F:3364–3379, additionally fixes the attachment's Whitney-loop projection and its framing/linking condition.

**ARGUED.** The required concrete pipeline is:

1. An actual six-stage **framed Whitney tower** in the correct smooth middle complement admits the relative controlled reembedding of 5.1, yielding a genuine infinitely extendable, zero-framed Casson handle inside that same tower.
2. That actual open Casson-handle **pair**, with its attaching-region identification and relative collar, is homeomorphic to `D² × int D²` with attaching `S¹ × int D²`. Matching a prescribed parametrization requires a framing/collar compatibility argument; a setwise pair statement alone is not an automatically parameter-fixed statement.
3. Restrict suitably inside the open normal disk to obtain the compact topological handle coordinates for the actual Whitney circle. Show their Whitney boundary framing, collar agreement and flat core, then transport them on the same nonsingular tracks back to the required original levels.

Rows 8 and 10 supply steps1 and2 and their actual-model comparisons. Finite-stage cancellation, finite standard pairs, ideal α-side shrinking, an exterior homeomorphism or a quotient comparison alone do not supply this pipeline. The ledger's row8 controlled reembedding and row10 actual infinite standardness/recognition gaps are consistent with H4 remaining open; row9's tools being available does not remove their application hypotheses.

**COMPILED.** The exact existing weaker consumer is:

```lean
Consumers.ModelTowerStandard T 5 → Consumers.HandleThrough W
-- W : Consumers.TowerIn N T 5
-- proof: Consumers.handleThrough_of_modelTowerStandard W
```

Its premise is a closed embedding `CompactHandle → Stage T 5` agreeing with `rootAttaching T 5` on the corrected root solid torus. This is a statement, not a proof of that premise, not Theorem1.1's open-pair statement, and not the full flat-framed-return consumer. There is **no exact Lean definition** of that full latter consumer in the reviewed packet; `D.flat_framed_return` is only its name/signature. Inventing an equivalence with an existing Casson target would hide an open bridge.

**ARGUED, documentation correction.** S:209–214 misdescribes the current `candidate_cassonHandle_standard` as being “on the raw limit” and suggests an open-versus-closed target issue. The actual file `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/core_casson_target/CandidateTargets.lean:41–89` already defines:

```text
CandidateCassonSpace = (physicalBoundaryLimit)ᶜ ∪ range rootOpenMark
StandardOpenHandle = closedBall(base) × ball(normal)
CandidatePairStandard T = ∃ h, h '' range attachingMap = range standardAttachingMap
candidate_cassonHandle_standard = ∀ T, NoTerminalVertices T → CandidatePairStandard T
```

The **ambient** raw limit underlies its retained subtype, but the target is already an open pair. The unresolved issues are comparison with genuine zero-framed geometric Casson handles, comparison with corrected models, the controlled embedding into the tower, and the required relative marking/collar adjustment. `CandidateMarkedStandard` is explicitly a distinct stronger target at lines79–83. Do not add a redundant request to replace the normal closed ball in this already-open target. The separate finite `ModelTowerStandard` still merits its own marking/consumer audit.

## Findings by severity and concrete fixes

All are **ARGUED** semantic findings except for the expressly identified scratch consequences.

| Severity | Location | Finding | Concrete fix |
|---|---|---|---|
| HIGH — mathematical statement | G:208; S:170–182 | Nonsingular pairing has X-only codomain; COMPILED consequence is equal X handle counts. Freedman uses augmented A. | Replace by finite indices for honest X ascending spheres **plus the actual components of pushed K⁺/K⁻**; define intersection with D and prove identification with exchanged C₃→C₂. Do not assume X is acyclic. |
| HIGH — definition boundary | G:265–297; T:20–50 | Seven uninterpreted relations prevent semantic certification of every H1–H6 node. The packet openly acknowledges this. | Freeze concrete phase-specific structures/predicates with input/output maps and equations; keep the current file clearly marked as a schema until then. A permissive D is a diagnostic, not a production interpretation. |
| HIGH — relative Morse gap | G:99–140,161–176,269–276 | Faces, finite handles, boundary matrix and homology generators are unrelated. COMPILED boundary erasure witnesses the missing relation. | Specify a finite relative 2/3 attachment realization on a genuine compact triad; identify belt/attaching spheres, chain incidence and homology classes and its comparison with R. Resolve lead note §3.4 before freezing. |
| HIGH — deep dependency | G:212–215,283–287; T:34–38 | Standardness and framing/return are bundled into one unnamed obligation; model transport alone cannot produce them. | Freeze separate actual reembedding/open-pair comparison, marked collar consumer, and nonsingular return data. Keep ledger8/10 inputs explicit and unproved. |
| HIGH — lost chosen witnesses | T:36–50; G:213,286–297 | H5 takes T but not the chosen returned handles; H6 takes B but not the chosen isotopy. Same B/T does not identify these choices. | Make returned handles a Type-level indexed record; index the Whitney action by that record and exchanged chunks by its actual isotopy/traces. Alternative explicit compatibility equalities must refer to those very maps. |
| MEDIUM — vacuous raw action | G:218–236,288–292 | COMPILED identity GrandIsotopy satisfies all concrete fields. Actual boundary is arbitrary. | Define movement equations on the actual sphere/complex maps and standard transverse charts, actual boundary, and protected collar extensions; use those in H5. |
| MEDIUM — control endpoint | G:93–95; S:100–108 | StepControl here controls interior tails directly, not all closed tails as prose suggests. | Prove buffered closed-tail and physical-trace control from nesting, then record the selected proper subsequence and preservation under each exchange. |
| MEDIUM — combinatorial/geometric identification | G:143–150,177–179,193–204; S:134–146 | Correct counts do not identify Diagram10.6 endpoints, N/M mini-slabs or the stages M¹/M^(8/14)/M². Primary OCR has missing formulas. | Transcribe from primary scan, freeze incidence and stage-to-slab equalities, then derive required deaths. Do not require all fourteen deaths merely because fourteen indices were declared. |
| MEDIUM — exchange and gluing | G:164,258,293–297; S:271–284 | Closed-carving conventions and full trajectory/seam compatibility remain unchecked. Local finiteness and “two” are insufficient. | Build collared exchange charts, define marked complete trajectories and shared-face transitions, and prove forward/inverse normalization locally at seam and itinerary changes before producing H7 charts. |
| MEDIUM — stale target description | S:209–214 | Candidate standardness already uses a retained open pair and open normal disk. | Replace the description with the actual CandidateTargets:41–89 statement and name only the remaining model/framing/controlled-reembedding bridges. |
| LOW — scope of fidelity | T:57–59; S:286–299 | H8 is specialized unmarked output; it does not encode the fully relative general proper h-cobordism theorem. | Preserve the present terminal target and describe this scope accurately. No stronger relative conclusion is needed merely to use this terminal. |

No unsafe axiom use or false strengthening in a **proved link** was found. These findings concern unproved specifications and the claimed correspondence with Freedman's construction.

## (c) Links

### Proved links

| Link | Check and verdict |
|---|---|
| `H7_to_H8`, L:18–20 | COMPILED: reconstructs using exactly `C.exhaustion` and the existing arbitrary-space compatible-exhaustion product theorem. No marked product or geometric existence is inferred. |
| `ownH7_to_ownH8`, L:23–24 | COMPILED: exact `.2` of `originalRealizationTerminal_holds.{0}`. Own aliases are rfl. No local-to-universal promotion. |
| `ownH8_to_H9`, L:29–30 | COMPILED: exact `.1` at universe u. The supplier TP:32–48 internally chooses the actual smoothing, U and realization before invoking the universal solver. |
| `ownH7_to_H9`, L:33–34 | COMPILED: ordinary composition of the preceding links. |

**ARGUED.** The underlying supplier proofs were inspected: TP:51–59 uses `actualBlockProductCore` for the same puncture and U, and its outer proof uses R's cap chart and existing boundary-end adapter. I found no hidden input strengthening in these uses. Fresh scratch reconstruction checks types against imported objects; it does not reprove the historical source closure from scratch.

### Open links — two lines of proof requirements each (ARGUED)

| Link, retaining the actual earlier data | First requirement | Second requirement |
|---|---|---|
| R→H1 | Perform finite protected exchanges giving all five improvements, with genuine neat frontiers and both physical ends. | Select a common proper subsequence and preserve full-time deformation and all three loop controls on the intended closed tails. |
| H1→H2(E) | Construct slabs and compact triads with exact incidence/parity and actual finite relative 2/3 presentations, not an index restriction on g. | Realize the zero B boundary and specified H₃ handle basis, carve X with underneath slides, and construct all three checked Spec5 factorizations. |
| H2(B)→H3(B) | Prove Lemma10.2 via integral/mod-p duality/primitivity, group-ring deaths, Casson moves, framed negligible B towers and actual K pushes. | Establish the **augmented** X pairing through the six-dimensional comparison, realize handle slides and construct framed negligible excess-intersection towers. |
| Six-stage geometry + rows8/10→H4(T) | Reembed an actual zero-framed Casson handle in each tower and apply open-pair standardness with the relative collar/framing comparison. | Restrict to the required handles and return those chosen charts on the same nonsingular tracks, preserving separation and collars. |
| H3(T)+H4(T)→H5 | Use those chosen returned Whitney coordinates to perform the topological Whitney formulas, with standard geometric delta/action equations. | Extend/taper in actual collars and schedule all supports properly, with continuous inverses and the specified descending handle traces. |
| H5→H6(B) | Exchange the **moved** B three-handles using actual collared traces; identify the resulting compact topological triads and cancelling pairs. | Cancel all finite pairs relative to lower/side markings and establish locally finite covers, matching seams and marked terminating trajectories. |
| H6(B)→H7(R) | Prove unique initial bottom marking, coherent base transport, and a continuous normalized coordinate with continuous inverse across side/slab seams and changing itineraries. | Restrict to compact blocks, prove overlap/incidence and interior coverage on both actual W and P×I; reduce/generalize the existing quotient interface as needed. |

There is deliberately no H3→H4 link from bare tower existence. There is no exact forward theorem from the current abstract D to H7. Producing one by assuming another conclusion-valued D field would not close the geometry.

## (d) Same W versus same actual Morse construction

**COMPILED.** `W U` is the literal capped cylinder. H7 and H8 are definitionally independent of which R inhabits `OriginalRealization U`, for fixed U; the Own solver aliases preserve U, R and all original terminal binders. This independence is appropriate for the final topological assertions.

**ARGUED.** Every carrier, level and isotopy in H1–H6 is a subset or map on that W. There is no explicit alternate ambient manifold or product stand-in. Model `Stage T 5` is embedded into the actual level; its domain being a model is legitimate **if** the geometric tower comparison is supplied.

**ARGUED.** The stronger claim in S:18–22 that the actual Morse/end functions and tracks are retained “throughout” is presently a promise. `ImprovedEnds` genuinely uses R's exhaustion and deformations, but `Relative23` refers to no R data or critical points at all. B/X presentations, N/M levels, tower attachments, K push maps and returns have no enforced comparison to R.function/data/inputs/realization. Those comparisons occur only in comments on MissingDefinitions. Likewise H5/H6 lose the chosen maps discussed above. **Same ambient W is preserved; same actual Morse construction has not been formalized.** Correct relative presentations may use modified or parity-inverted functions on compact triads, so requiring literal equality to R.function would itself be the wrong repair. Specify the actual relative modification and comparison instead.

## (e) Design order and three bounded next tasks

**ARGUED recommendation for the lead, not a dispatch or priority change.** Fix the H6→H7 *required* marked trajectory/seam invariants on paper first; do not insert a global map to P×I as a new H6 assumption. Then design the open nodes in the order **H1 → H2 → H4 → H3 → H5 → H6**. H2's relative-triad interface must precede any claim about actual middle spheres. Designing H4's precise framed consumer before the full H3 structure makes the tower output obligations explicit. H3's proof still precedes use of H4, and row8/10 work remains an independent deep supplier. H5 and H6 must retain the actual chosen maps. Finish the H6→H7 adapter against the already correct terminal. No current supplier proves the complete next geometric node.

The first three bounded packages that can be handed to an engineer now are **design/conditional-bridge packages**, not promises to solve the major existence theorems in a few hundred lines. Freeze their targets before proving the small conditional parts.

1. **One compact triad's actual relative-presentation interface.**
   - **Statement to freeze:** a compact smooth 5-triad with genuine collared lower/upper/side faces, a finite relative 2/3 attachment filtration, its actual realization in that carrier, and marked attaching/belt spheres at its middle. Its incidence map and handle-to-relative-homology map must be tied to the filtration. Add an explicit comparison interface for a relative modification of one R; do not assert that restricting g supplies it.
   - **Inputs that exist:** `OriginalRealization U`, its `data`, `inputs`, `realization` and finite-stage comparison (`R.point`); `RelTriad` and `Relative23` are prototypes only; relative singular homology exists. Lead note §3.4 is the precise unresolved design question. Inputs do **not** include a relative B/X handle producer.
   - **Bound:** one triad/interface only, approximately 250–450 Lean lines plus a short type audit; no infinite family construction, cancellation or π₁ improvement. A projection recovering the revised sphere record is the small conditional deliverable. If the finite attaching API lacks intrinsic face maps, report that precise subinterface rather than replace it by a success field.

2. **Correct the augmented X pairing interface.**
   - **Statement to freeze:** finite D indices and an A index split into honest X ascending spheres and the **actual** K⁺/K⁻ component indices, with maps/main-section labels retained. Define the integral intersection homomorphism on that index set; express nonsingularity of this augmented map. Do not assert `Xthree = Xtwo`. Record the intended identification with the exchanged chunk's relative boundary map as a separate open theorem.
   - **Inputs that exist:** actual-W subspace types, finite X sphere lists, K set placeholders and linear algebra APIs; F:3821–3874 determines which objects the new interface must name. Genuine pushed complex maps and the comparison theorem are missing and must remain explicit construction outputs, not invented inputs claimed to exist.
   - **Bound:** approximately 120–220 Lean lines for the finite indexed record and reindexing/coordinate adapter, plus source anchors. No Lemma10.2, Casson moves or six-dimensional geometric proof in this package. It can correct G:208 immediately while the triad design is reviewed.

3. **Marked framed threading and same-track return contract.**
   - **Statement to freeze:** a Type-level chosen handle-chart record in one actual framed tower, carrying attaching-collar compatibility and the exact Whitney framing; a return record with the nonsingular flow tube and equations relating its endpoints to those very charts. State separately the actual-open-Casson-pair-to-chart obligation, with the geometric/corrected model comparisons and allowable collar adjustment. State a conditional transport lemma from a **supplied** adequate model/collar chart into the actual level.
   - **Inputs that exist:** `TowerIn`, `HandleThrough`, the proved `handleThrough_of_modelTowerStandard`, the existing open `CandidatePairStandard` definition and the source 5.1/1.1 statements. No proof of actual controlled standardness, Whitney framing or gradient return is available merely from these inputs.
   - **Bound:** approximately 180–320 Lean lines for one-tower records, target and elementary composition/restriction transport. No reembedding, shrinking, DET or topological Whitney formula proof in this package. H5 must then take this retained record; this is a statement correction, not an H4 proof.

These sizes are engineering estimates (**ARGUED**), not measured proof bounds. The protected closed-tail buffer lemma identified at H1 is a smaller independent follow-up if needed by package1; it should not be misreported as producing the five improvements.

## Claim inventory and verification disposition

This is the inventory extracted before verification. Each disposition below is **ARGUED** except where a specific COMPILED check is stated; the original locations are preserved.

| ID | Extracted claim and location | Disposition |
|---|---|---|
| C01 | One R/W and dependent choices, S:15–22,46–50 | Same W yes; actual Morse provenance and chosen H4/H5 maps are design gaps. COMPILED final same-U identities. |
| C02 | Five improved-end invariants/control, S:87–115; G:61–95 | Recognizable invariants; neatness/exchanges and closed-tail buffer remain. COMPILED StepControl expansion. |
| C03 | Blueprint Spec0–5 subject to interpretations, S:117–155 | Correctly advertised schema; no full relative-presentation encoding. |
| C04 | Seven arrows/eight spaces, G:142–150 | Correct combinatorial reading of F:3628–3631; diagram endpoints not certified. |
| C05 | Sphere neighborhoods are not a handle decomposition, G:121–140 | Confirmed; COMPILED arbitrary zero-boundary replacement. |
| C06 | Both tower systems, S:157–189 | Intended systems identifiable; construction geometry missing. |
| C07 | X nonsingular pairing, G:208 | Wrong unaugmented index set; COMPILED equality-of-counts consequence. |
| C08 | Stage5 means six layers, G:181–187 | Matches existing TowerConsumer statement/convention; actual Whitney model identification still open. |
| C09 | Flat framed returned handles, T:34–38 | Bare threading is weaker; precise consumer definition missing. COMPILED consumer type. |
| C10 | Model transport is only partial, S:206–214 | Confirmed by COMPILED exact transport; candidate-target description needs correction. |
| C11 | H4 separate deep input, T:9; S:212–213 | Correct dependency. Bare tower existence is not standardness. |
| C12 | Deferred Whitney action, T:40–44 | Geometry absent from raw container. COMPILED identity witness under permissive D. |
| C13 | Actual exchanged products, T:46–50 | Intended output; exchange and same-isotopy production missing. |
| C14 | Carving/exchange formulas unchecked, RPT:82–86 | Agree; no claim those formulas are proved false. |
| C15 | Exact H7 terminal input, T:52–55 | COMPILED exact type/Own aliases and successful final-link reconstruction. |
| C16 | Quotient/side-seam/normalization gap, S:271–284 | Agree; this report does not independently rebuild that earlier packet. |
| C17 | H7→H8 exhaustion reuse, L:17–20 | COMPILED literal reconstruction; correct. |
| C18 | Exact terminal binders and reuse, T:61–72; L:22–34 | COMPILED rfl aliases, both literal projections and composition; correct. |
| C19 | H1–H6 remain externally interpreted schemas, RPT:35–44 | Confirmed. COMPILED permissive reductions demonstrate the boundary. |
| C20 | No node/unconditional theorem proved, RPT:3–6 | Confirmed by reviewed declaration scope; final links are conditional only. |
| C21 | Ledger ownership/supplier boundaries, S:62–76 | Consistent with CURRENT §5 and lead notes §3; rows15/16 are note additions, not original ledger rows. Percent estimates are not proof evidence. |
| C22 | Safety/std3 gate passed, RPT:120–133 | Author receipt inspected; independent scratch safety replay and imported link axiom checks recorded below. No semantics or clean closure rebuild follows. |
| C23 | Open implication ledger, S:301–314 | Agree with necessary work, amended for augmented pairing, precise standardness consumer and chosen-map dependencies. |

## Scratch compilation, hashes and limits

All commands use exactly `python3 dev/probe/run.py dev/probe/<name>.lean` from this review scope. No object output was requested. The runner uses the supplied environment, scratch objects first, 240-second/8-GiB watchdog, `autoImplicit=false` and maxHeartbeats8000000. No watchdog killed a run. Archived source snapshots and logs remain under `dev/probe/runs/`.

| Run | Snapshot | sha256 of snapshot | Exit | Scope |
|---|---|---|---:|---|
| 001 | `dev/probe/runs/001-ReviewChecks/ReviewChecks.lean.txt` | `482f5d304e4edd34217b3aabbe51275bf187aad1ede766c199c877de1bb832a6` | 0 | Initial import/type/axiom inspection, including OriginalRealization and StepControl. |
| 002 | `dev/probe/runs/002-ReviewChecks/ReviewChecks.lean.txt` | `3483cefa5f836563edefe3b5f40c28930142704c4395abaf5ecfd0c31cc4d19b` | 1 | Preserved failed attempt: a missing `end` for an unnamed noncomputable section. Not counted as a passed file. |
| 003 | `dev/probe/runs/003-ReviewChecks/ReviewChecks.lean.txt` | `b560479180cc0bda49f58df594db22d00fdb5ce0d63618f8a0341bf8298be044` | 0 | Final focused checks; current `dev/probe/ReviewChecks.lean` has this hash. |
| 004 | `dev/probe/runs/004-ReviewSafety/ReviewSafety.lean.txt` | `7b4e6232fa8333127c9b705f4890b71286f3e1b46bb9c8c4a072e28f90e9a528` | 0 | Scratch replay of author all-owned audit; current `dev/probe/ReviewSafety.lean` has this hash. |

**COMPILED (run003).** Permissive D reductions for H1/H2/H3; empty tower family; identity level and grand isotopies; H5 for permissive D; unintended X rank equality; independent zero-boundary replacement; same-U H7/H8 identities; exact Own aliases; all four final links reconstructed. The four imported links report only `propext`, `Classical.choice`, `Quot.sound`. These checks establish no H1–H8 geometric existence.

**COMPILED (run004).** The safety replay enumerated 362 owned declarations and passed its no-owned-axioms, safety, standard-three-axioms, node-kind, supplier-module and used-constant checks. Markers: `SECTION10_CONDITIONAL_SKELETON_ALL_OWNED_SAFE_STD3_PASS` and `DESIGN_OPEN_H1_H6; NO_NODE_PROVED; ORIGINAL_THEOREM_INCOMPLETE`. It finished in 38 seconds with peak RSS 4,506,736 KiB. The replay audits imported module declarations and supplier references, not a fresh source rebuild. It is itself scratch, and its pass cannot repair any semantic design gap.

**ARGUED (file verification, not a Lean theorem).** The current source and object sha256 values match the author's accepted receipts for Geometry003, Target002, Skeleton002 and Audit001; each receipt reports exit0. This binds the inspected source versions to those objects without asserting a clean rebuild of their historical dependencies.

Reviewed input hashes (read-only snapshots; independently reproducible):

| Input | sha256 |
|---|---|
| SKELETON.md | `4e2022c3e972b6d771fbc96c367bc530b6030f3eaf591ffca5606884f37c7fe4` |
| REPORT.md | `7cffd69528a06a268d85d92a8d2e0e956563556a11ab62cbbb8b81e66fed84eb` |
| Section10Geometry.lean | `ef4470bc18909390cb67606edb6ffa90fb92a1a359e7310061a381b72e10616e` |
| Section10SkeletonTarget.lean | `870f06b6ec4850b22d04dc2f163564def06edb25216829b99744cfdfe2537a1b` |
| Section10Skeleton.lean | `db79092eb269483c31763ebec20db70001205963b269c5c9c34bf68688a8511a` |
| freedman1982.txt | `c193ad29becf7f8e5b9976b27db82086e5653db5fd7cf5ac55f31d8f0de875cf` |

