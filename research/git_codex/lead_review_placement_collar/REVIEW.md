# Independent review: placement contract and relative collar endpoint

LEAD-CX-REVIEW-PLACEMENT, 2026-11-11. Reviewer: Codex, under Claude's lead. Recommendations below are review findings, not dispatches. Reviewed sources were not edited. All writes and Lean probes are confined to this review scope; no Git state changes, installs, sub-agents, or session operations were used.

**Decision.** The placement package has a **BLOCKER for acceptance as the Theorem 5.1 contract for boundary-relative Whitney use**: its ambient-frontier equations exclude a genuine relative-open attaching collar when the ambient includes its physical boundary. Its conditional projection is correct. The collar endpoint is **PASS_WITH_SCOPE**, and its elementary consumers are **PASS**. Neither package supplies geometric existence or Casson standardness.

**Evidence convention.** **COMPILED** means an identified scratch run elaborated successfully with the supplied runner. It is diagnostic only, **not official proof evidence**, independent fresh-build acceptance, or a rebuilt dependency closure. **ARGUED** covers mathematical interpretation, source/declaration inspection, estimates, and filesystem/receipt checks. A compiled conditional obstruction is distinguished below from its argued geometric application. Every source-fidelity assessment and verdict in the tables is ARGUED unless its evidence cell explicitly says COMPILED.

**Locations.** Let A be `/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_placement_contract`, B be the adjacent `lead_collar_endpoint`, and I be `/Users/zeng/Lean4D-worktrees/integration/research`. Abbreviations:

| Label | File |
|---|---|
| PG | A/`source/PlacementGeometry.lean` |
| PT | A/`source/ControlledSBPlacementTarget.lean` |
| PP | A/`source/PlacementProjection.lean` |
| CE | B/`source/CollarEndpointTarget.lean` |
| CQ | B/`source/CommonQuotientTarget.lean` |
| CP | B/`source/CollarEndpoint.lean` |
| TC | adjacent `lead_threading_contract/source/ThreadingChartTarget.lean` |
| TR | adjacent `lead_review_threading/REVIEW.md` |
| F | `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/sources/freedman1982.txt` |

The current CLAUDE.md, leadership/handoff and bounded task/status entries were read. Historical coordination clauses were not treated as authority to dispatch or change priorities. A's TARGET_FREEZE.sha256 matched before substantive review. Both packages' final integrity checks are recorded at the end.

**Verdicts per package and frozen statement.** These distinguish acceptance of a definition as an honest obligation from acceptance as a faithful source theorem.

| Package / statement | Verdict | Accepted scope / reason |
|---|---|---|
| A, placement package as a whole | **BLOCKER** | Correct conditional projection; boundary-sensitive frontier defect prevents accepting the existence contract for its intended generality. |
| PG `BlockSpine`, `SpineData` | PASS_WITH_SCOPE | Concrete core/cylinder presentation obligations; neither constructed nor certified piecewise smooth. |
| PG `ZeroFramingCalibration` | PASS_WITH_SCOPE | Explicit finite tests, including the actual-edge test. Not a proof the raw model is geometric zero-framed. |
| PG `SmoothStage` | PASS_WITH_SCOPE | A chosen smooth atlas with the correct boundary set; not an identified original geometric plumbing atlas. |
| PG `SBDefiningData` | PASS_WITH_SCOPE | Strong finite/exterior/quotient presentation requirements; actual standard-slice and smooth compatibility remain to be proved. |
| PG `SBRetainedGeometry` | MAJOR | Its smooth maps/atlases do not by themselves certify the source's smooth embedding category or compatibility with all finite-stage smooth structures. See F2. |
| PG `RootCoordinates` | PASS_WITH_SCOPE | Explicit positive base rescaling and exact normal parameters; requires a genuinely calibrated marking comparison. |
| PT `SixStageGeometry` | PASS_WITH_SCOPE | Additional original-carrier data; no instance or coverage theorem for §10 towers. |
| PT `ControlledSBPlacement` | **BLOCKER** | `frontier_eq`/`frontier_boundary` use the topology of arbitrary N, including N with boundary. |
| PT `controlledSBPlacementTarget` | **BLOCKER** | Unproved proposition; not the printed universal theorem, and inherits the frontier defect. |
| PP projection, marked root equation, compactness/separation lemmas | PASS | COMPILED exact-source replay 001; these remain valid conditional theorems even if the supplied record cannot describe an intended instance. |
| B, collar package as a whole | PASS_WITH_SCOPE | Honest conditional endpoint; no geometric admissibility or actual common-quotient producer. |
| CE `FullCollarEquation` | PASS | Exact full prescribed-collar equation. |
| CE `CollarWindow`, `WindowDomain`, `windowInCollar`, `ShrunkCollarEquation`, `RelativeOnWindow` | PASS | Fixed restriction of the same collar; compact normal disk has strict room. COMPILED consumer replay 002 and bounds diagnostic 008/final checks. |
| CE `FullTransitionEquation`, `RelativeCollarNormalization` | PASS_WITH_SCOPE | Correct whole-handle extension obligation, equivalent to the desired full normalization once e₀ is supplied. Not a weak geometric criterion. |
| CE `WindowTransitionEquation`, `WindowAdmissible`, `ShrunkRelativeCollarNormalization` | PASS_WITH_SCOPE | Correct fixed-window/selected-window obligations. No arbitrary collar-extension theorem and no upgrade to the old full endpoint. |
| CE `normalizationStatement` | PASS | Correct conditional equivalence, COMPILED replay 002. |
| CQ `RelativeMajorantApproximation` | PASS_WITH_SCOPE | Exact relative source-majorant approximation; stronger than the existence of one approximant needed by the consumer. |
| CQ `CommonQuotientInput` | PASS_WITH_SCOPE | Same whole H, same X/P and same Y, with exact collar agreement. Does not identify actual design/gaps fibres. |
| CQ `AlignedApproximants` | PASS | Appropriate chosen maps and equations; no quotient is inverted. |
| CQ `commonQuotientProducer` | PASS_WITH_SCOPE | Honest unproved per-instance definition. |
| CQ `commonQuotientConsumerStatement` | PASS | Correct conditional implication, COMPILED replay 002. |
| CP normalization, window, compact restriction and common-quotient consumers | PASS | COMPILED exact-source replay 002; safety replay 006. |

**Findings by severity, with concrete fixes.**

| ID / severity | File and line | Finding and fix | Evidence |
|---|---|---|---|
| F1 / BLOCKER for source contract | PT:57–61, PT:90–94; A/SPEC.md:14 | Ambient frontier in a manifold *with boundary* omits a relatively open attaching face. Compute frontier in an explicitly boundaryless ambient/double of the tower, or use a proved intrinsic S–B frontier and its image. If the actual application chooses the whole boundaryless middle level as N, require and record that choice and separately retain containment in the sheets' exterior. Re-freeze after review; do not silently reinterpret Lean's `frontier`. | COMPILED conditional obstruction in final `ReviewChecks`; geometric application ARGUED below. |
| F2 / MAJOR source-category gap | PG:129–132,155–166,199–208; PT:31,67–72; A/SPEC.md:15,31 | `ContMDiff` plus a topological `IsEmbedding` does not assert an injective differential; chosen atlases are not connected to the original geometric finite-stage plumbing atlases. Add appropriate immersion/local diffeomorphism-on-image requirements and finite/retained atlas compatibility with a certified geometric realization. At unrounded corners use a rounded/corners or source piecewise smooth presentation; do not simply demand full-rank smooth inclusion of the unrounded polydisk. Until then describe these as smooth-map obligations in chosen atlases, not a certificate of source smooth embedding. | ARGUED signature inspection; no derivative counterexample compiled. |
| F3 / MAJOR coverage obligation, acknowledged in prose | PT:25–42,90–94; A/SPEC.md:25–37; PG:113–125,193–198 | The target quantifies over an entire infinitely extendable raw Q, all-node filling/spine data, a chosen smooth finite carrier, and a prescribed extended closed collar. It additionally asks for a raw retained-model comparison and an exact lift of that fixed collar. These are not the hypotheses/conclusions of bare 5.1. Split a source geometric theorem from raw-model and prescribed-collar adapters; prove the input-realization theorem for the actual §10 towers, or explicitly retain this only as a model-qualified research target. Resolve raw/corrected seams before asserting coverage. | ARGUED; no complete input instance constructed. |
| F4 / medium, genuine presentation work | PG:138–166; A/ROW8_STATE.md:38–45 | Strict relative-interior nesting and coherent smooth finite exteriors are not supplied by the existing set-inclusion/cap theorems. Supply geometric relative slice neighborhoods and compatible finite comparisons, or revise/reindex the presentation with proof. The `slice` field alone says homeomorphic to a compact handle, not standard-slice isotopic. | ARGUED; the type-level non-cast of inclusion to interior inclusion is also COMPILED. |
| F5 / medium, caller obligation rather than CP defect | CE:60–84; CQ:29–38; B/REPORT.md:69–74 | The full extension and exact full-collar approximations are strong geometric outputs. The extension criterion is equivalent to normalization, so renaming it “admissibility” does not make it a new sufficient geometric theorem. Prove it from an actual smooth/neat collar germ and the full extendable framing, usually on a compact normal window, or produce both relative approximations on the same freely chosen collar. | COMPILED equivalences/restrictions; geometric production ARGUED. The report already states this limitation. |
| F6 / low, optional modular improvement | CQ:33–38; CP:87–110 | The elementary composition uses neither quotient-map certificates nor arbitrary accuracy after a,b are chosen. An optional smaller input record of two aligned homeomorphisms would expose the minimal algebra; keep the richer record for the actual shrinking application. Properness and actual fibre identification belong in that producer, not as unexplained extra assumptions of the composition. | ARGUED source inspection; exact formula COMPILED. No correctness fix required. |

**(a) Field-by-field audit against p.393.** All source correspondences in this table are ARGUED. “Typed” means imported statements and their consumers elaborated; it does not prove existence.

| Output field(s), PT lines | Freedman sentence / assessment |
|---|---|
| `tree`,50 | Appropriate existential choice of a new finitely branching signed tree. It need not be Q. `defining.infinite` correctly records the infinitely extendable paths required on pp.393–394. Positivity is a chosen genuine-infinite scope; terminal/standard-disk cases are not covered by fiat. |
| `defining`,51 | Provides a native compact-handle decomposition quotient, not a type named K or a ball by definition. Regions are compact nonempty disjoint handle images, with whole branch continua in the relation. `finiteModel`, complete root equations and coherence are substantial outputs. Their intended realization by ramified Whitehead links and relative standard slices is pp.394–395 work still owed. Strict interior nesting is stronger than mere inclusion, but can be reasonable for suitably chosen relative geometric neighborhoods; no proof here that the supplied old regions admit it. |
| `retainedGeometry`,52 | Separates retained CH from positive frontier, requires Hausdorff K, density and a genuine excluded end, and compares the whole retained space to the raw candidate. This blocks the old finite compact-space substitute. It does not assume H ≃ X or Theorem 1.1. It does include an additional unproved model-comparison conclusion and the smooth-category caveat F2. |
| `root`,53 | Compares different root radii by a positive scalar, preserving every normal coordinate and matching full/open markings. This expresses a specific coordinate normalization, stronger than a setwise pair map, and must be justified by actual zero-framing/model choices. A nonzero normal twist cannot be erased by base-radius rescaling. |
| `intoTower`,54; `embedding`,55 | Correct direction: the whole compact K goes *inside the same old* Stage Q 5, followed by the fixed tower embedding. This is not an external successor-stage map. Compactness makes the supplied map closed in the Hausdorff stage (PP:36–42). |
| `negative_eq`,56 | Correct full closed attaching solid torus equation, including the normal rim; pointwise normalization is additional to printed set equality but appropriate after marking comparison. `root.full` is onto, so the equation covers the whole face. |
| `frontier_eq`,57–59 | In a suitable boundaryless surrounding space, RHS has the intended positive frontier plus the open negative face; the missing rim is already in positiveFrontier. For the actual quantified N it has F1. |
| `frontier_boundary`,60–61 | Expresses no extra contacts with the old *whole physical boundary*, rather than only disjointness from a free chosen set. It inherits F1 because it uses ambient rather than intrinsic/doubled frontier. |
| `four_spines`,62–66 | Correct number four, each as actual subsets of Stage Q 5. The first j+1 core images and j actual connecting cylinders are included (PG:84–90). Not abstract group identification. `SpineData` fixes the actual generator circle and uses the same block cylinder. A chosen topological cylinder is not yet the source's piecewise smooth spine presentation, so realization/compatibility is owed. Printed 4.4/4.5 preserving three does not alone prove this stronger statement. |
| `smooth_retained`,67–69 | Correct region of intended smoothness, with retained normal disk open, and the same ambient map. The source smooth embedding is not fully certified by smoothness plus topological embedding in unrelated chosen atlases; F2. |
| `smooth_regular`,70–72 | Correct intent of the stronger sentence “smooth except at non-manifold points.” PG:202 uses a local half-space-chart locus of K instead of arbitrarily naming the good set. It does not remove F2 or construct a compatible smooth structure there. |
| `collar`,73; `collar_embedding`,74 | Full supplied retained collar. Extra relative output, absent from the printed 5.1 statement. Neither standardness nor a return tube is assumed. |
| `collar_root`,75–78 | Full open attaching-coordinate equation with the selected root rescaling. The projection's root map has a proved pointwise comparison to the same retained model (PP:64–70). |
| `collar_frame`,79 | Exact agreement with the prescribed F.frame, including all normal coordinates. This preserves that map's framing if the original sheet-to-frame meaning is actually proved upstream. It does not manufacture that meaning. |
| `closedCollar`,80; `closedCollar_embedding`,81; `closedCollar_eq`,82; `collar_restrict`,83–84 | Lift the *same* larger closed original collar through the new K embedding and restrict to the retained collar. This rejects the earlier punctured-handle compression collar, but does not establish extendability of an arbitrary full collar transition in row 10, nor a theorem that every such chosen closed collar can be retained by the geometric construction. |

**ARGUED — input circularity and framing.** `G.zeroFraming`, `G.spines`, `G.smoothStage`, `G.tower_smooth` and `G.closedFrame` are hard original-carrier requirements, not constructed by this packet. None is literally the desired K embedding, controlled reembedding, standard open handle, or a supplied `RelativeOpenStandard`. The all-node finite ball tests are finite conclusions used to qualify the raw tower model, not infinite Casson recognition in disguise. Conversely, avoiding certain forbidden constant names in the safety audit does not establish noncircularity or existence: these geometric qualifications still need actual producers.

PG:120–125 correctly tests the standard-child filling induced by the *actual* attachments, retaining `markingTwist` in PG:103–107. The zero-child test alone cannot certify it. The existing raw/corrected full-torus formula in `CandidateTargets.lean:115–126` explains exactly why dropping that twist is invalid. No proof here shows the new raw actual-edge calibration is true or false. The already available corrected explicit tube/cap model cannot be substituted by a definitional cast.

**COMPILED — adversarial instantiation diagnostics.** Exact PP replay 001 and final ReviewChecks establish the following limits:

| Attempt | Result |
|---|---|
| Retained X is the compact finite Stage Q 5 | Rejected even through an arbitrary homeomorphism: `finite_retained_rejected`. |
| Retained X is any compact space | Rejected by the supplied density, Hausdorff K and excluded end: `compact_retained_rejected`. This argument uses supplied record properties, not a standardness theorem. |
| Retained X is empty | Rejected using the actual positive-radius root point with normal zero and its collar image; no extra nonempty-source hypothesis. |
| K is a singleton / its quotient collapses everything | Rejected by `singleton_K_rejected`: the collar yields a retained point, while the excluded end would equal it. |
| Defining region is empty | Rejected by `empty_region_rejected` at any selected vertex. |
| Feed `ModelTowerStandard Q 5` directly as the new nonempty record | `fail_if_success` checks the cast fails. The exported proposition is only True; this is not a theorem that the old result logically implies nonexistence of a placement. |
| Replace strict interior nesting by a supplied subset proof | The direct cast fails. This is a typing test only, not a theorem that geometric reindexing is impossible. |

**ARGUED.** These tests do not prove the entire input or output record is inhabited, or rule out every artificial interpretation of its chosen smooth structures. No complete SixStageGeometry or ControlledSBPlacement was constructed. In particular, a universally quantified target can still be vacuous on an unrealizable raw-model input class. Rejecting the easy compact substitute is useful but not an existence result.

**The frontier obstruction in detail.**

**COMPILED.** In `ReviewChecks.lean`, `root_in_ambient_frontier` derives directly from PT:57–59,75–79 that, for every open root parameter a,

```text
F.frame (rootInCollar F a) ∈ frontier (range (F.tower.e ∘ P.intoTower)).
```

The same record makes `range F.frame` a subset of that range. Hence if `range F.frame` is open in N, its root points lie in the interior of the range. `no_relative_open_frame` proves the contradiction; `no_relative_open_frame_unconditional_root` supplies a using the actual positive source constants. The contradiction uses no shrinking, metric, differentiability, or standardness result. The displayed successful theorem dependencies are only `propext`, `Classical.choice`, `Quot.sound`.

**ARGUED — why this matters, and its precise limit.** For a boundary-relative collar in the sheets' exterior, the outer radial boundary is in ∂N and the inward radial collar occupies an N-neighborhood of that boundary. The radial condition r>cut and open normal disk give a relatively open collar image there. An intrinsic boundary point of the placed compact handle can consequently be an *interior* point of its image relative to N. The elementary half-space example is a collar `[0,ε)` in `[0,∞)`: 0 is on its intrinsic boundary but not on its relative frontier. Thus Freedman's intrinsic/frontier notation cannot be replaced indiscriminately by `Set.frontier` in this N.

An especially useful sanity case is N equal to the old smooth finite tower, tower.e=id, with its usual root collar. Its smoothStage boundary is the physical boundary. A neat equal-dimensional boundary-preserving collar is relatively open, so the proposed equation has the same problem. This geometric use of collar openness/invariance of domain is ARGUED, not a compiled construction of G. I have **not** constructed an unconditional Lean counterexample to `controlledSBPlacementTarget`, nor proved that some admitted G exists. The BLOCKER is the demonstrated incompatibility with the intended boundary-relative interpretation. Choosing a boundaryless surrounding level/double correctly fixes this specific problem; merely changing a comment does not.

**(b) Is the existence statement Theorem 5.1, including §10 use?**

**ARGUED: no, as frozen.** The printed theorem (p.393, F:1552–1558) starts with a geometric six-stage pair and produces an S–B handle, its internal embedding, the attaching/frontier controls, smoothness and first-four-spine agreement. PT:90 is an unproved definition of a model-qualified, prescribed-collar strengthening; SPEC.md:25–37 correctly admits that distinction. In addition to F1, it has stronger presentation inputs and raw-model/coordinate/collar outputs. Proving this proposition would not by itself identify its input class with all towers of the printed theorem.

For §10, p.438 (F:3364–3379), a tower must be in the complement of the normally immersed sheets' open neighborhood; its core must project to the Whitney circle, and the specified parallel must have zero linking/intersection in the tower. Neither F.frame's name nor all-node finite ball calibration proves those sheet-level facts. One needs the actual `WhitneyAttachmentFromSheets` producer, a certified geometric finite-tower presentation, calibrated full-torus framing, and a compatible collar. The present package has none of those existence suppliers. The fixed infinite Q also requires positivity/extension data beyond the six visible layers; terminal or already-standard disk cases require a separate treatment or an actual reduction, not an assumption that §10 never produces them.

**ARGUED.** At p.450 (F:3875–3886), the actual use is to thread a topological 2-handle through each tower using **both** 5.1 and 1.1, then slide the chosen handle back along the gradient to its original level. Some towers remain in place. This calls for a compatible compact handle with an open normal neighborhood and the actual Whitney framing; it does not itself assert normalization on an arbitrary fixed full noncompact collar. The missing same-track return and ambient Whitney action remain separate from both reviewed packages.

First-four-spine control is sufficient in the intended source route to preserve the relevant lower geometry, but must be obtained from the strengthened shifted construction, not simply quoted from the printed three-spine 4.4/4.5 conclusions (pp.391–393). No no-go statement about Freedman's geometric theorem follows from a defective raw model or the frontier issue.

**(c) Five ROW8_STATE rows spot-checked.** Every declaration/scope check below is **ARGUED source inspection only**; these historical modules were not imported afresh or rebuilt for this review. Each named representative really exists at the cited source location. Other names in the selected rows were checked in the same source, with the qualification recorded below.

| ROW8_STATE line / row | Actual declaration and source location under I | Assessment |
|---|---|---|
| 13, zero-kink complement | `parallel_codex/reembedding_44/ZeroKinkCoreComplement.lean:66,96,124,145,164,172`: whole/complement/polar coordinates, meridian, winding, homotopy iff | PASS_WITH_SCOPE. The space is explicitly zeroSign. `meridian_homotopic_iff m k` really states based homotopy iff m=k. It is not a general tower linking-circle nullhomotopy. |
| 14, geometric dual meridian | `core_reembedding/GeometricDualMeridian.lean:27,32,38,44,83`; also :134 | PASS_WITH_SCOPE. The complement map requires `∀ x, f x ∈ S ↔ x=p`; the based contraction is then on the punctured sphere. `normalMeridian_nullhomotopic` additionally uses an embedded patch. The row correctly says the actual dual and matching tube are supplied inputs. |
| 16, finite marked pair | `parallel_codex/casson_design_realization/arbitrary_finite/FiniteMarkedPair.lean:286,309,321` | PASS_WITH_SCOPE. `finitePair` is a whole homeomorphism; `finitePair_outer` gives every corrected outer parameter, not just the central loop. Its `Filled` uses the corrected explicit-tube presentation (see `FilledBlockDecomposition.lean:17`), so it is not definitionally PT's raw FilledParent or edgeFill. The later ledger explicitly leaves this adapter/calibration open. No smooth theorem is stated. |
| 18, actual tree regions | Same packet `ActualTreeRegions.lean:24,33,44,47,52,99,117,127,141,171,182,198` | PASS_WITH_SCOPE. Regions are literal ranges of node cap embeddings; `region_nested` is ⊆, not ⊆interior. `actualRegions` supplies compact/nonempty/nested/disjoint data. Root survival/injectivity and whole connected branch fibres are present. Positivity, strict nesting, geometric Whitehead slices and raw-model comparison are not supplied. |
| 19, infinite corrected block quotient | Same packet `InfiniteCorrectedBlockQuotient.lean:19,51,77,83,88` | PASS_WITH_SCOPE. The quotient is generated by the independently defined complete corrected seams, and the whole complement homeomorphism has actual block and full root equations. `InfiniteCorrectedBlockRelation.lean:20–28` uses corrected child marks and explicit parent attachments. It is not the old raw candidate retained-space comparison and does not prove smoothness or an embedding in the old six-stage tower. |

**ARGUED.** These five rows are materially honest; no nonexistent representative or promoted deep theorem was found. The exact explicit-versus-raw model distinction is essential when reading “literal corrected filling.” The historical engineering percentage is not proof evidence, and no replacement percentage is justified by this survey.

**Remaining Theorem 5.1 work, in dependency order (eight statements).** All statements, source assignments, size estimates and start assessments below are **ARGUED**, not compiled targets or new allocations. Sizes refer to new substantive Lean, exclude existing imports, and are rough: S≤300, M≤1500, L>1500; DESIGN-OPEN means the geometric model/signature must first be settled. “Start now” never means the output is already available. F1 must be repaired in the final target before this decomposition is used as a delivery contract.

| # / needed statement | Inputs that actually exist | Freedman pages | Size | Can start now? |
|---|---|---|---|---|
| 1. Certified signed geometric model: full zero-framed seams, actual physical boundary and original-carrier/raw-or-corrected comparison, with a realizable collar | Actual corrected finite carriers/window/root comparisons; finitePair/outer; cap traces; raw/corrected diagnostic; current geometric target definitions | 378–380,393–395;438 for Whitney marking | DESIGN-OPEN | Yes: decide the carrier and prove/test one actual parent-child full-torus calibration. Not yet a universal input-realization theorem. |
| 2. Relative block mapping-cylinder and compatible finite smooth/spine realization, producing the literal lowerSpine and admissible six-stage geometry | Literal `coreDisk`, boundary/negative face, existing SDR, six mapping-cylinder consistency facts; local signed charts; #1 | 379,394–395 | L | Yes for one genuine block using current carriers. General smooth/coherent six-stage assembly depends on #1. An SDR is not the homeomorphism. |
| 3. General three-stage complement computation and distinguished dual: linking-circle nullhomotopy in T₃ minus C₁–₂, with full zero framing | Zero-kink complement calibration; conditional geometric-dual meridian and local Whitney tools; #1–2 | 387–388, Lemmas4.1–4.2 | L | A precise complement signature and bounded model case can start; full result awaits the certified model/spines. Nullity only in T₃ is insufficient. |
| 4. Internal relative Casson moves / 4.3 / six-to-seven reembedding 4.4, strengthened to preserve the actual first four spines | Clean local connected Whitney moves, actual complement/dual data from #3, #1–2 | 385–392 | L | Local source work can start. No full supplier until #3; external `step` has the wrong direction. |
| 5. Seven shifted iterations: six-to-thirteen Mitosis, complement/negligibility control and truncation to twelve with the needed π₁-null inclusion | #4 and real dual-sphere/piping inputs; finite-stage maps | 392–393,396 | L | Final theorem waits for #4. Preserve four-spine control through the actual shifted construction, not a change of indices in a three-spine statement. |
| 6. Boundary-fixed engulfing and controlled iteration: upper components in pairwise disjoint arbitrarily small four-balls, compatible relative collars/low spines | #5; actual smooth regular-neighborhood/spine data from #2; existing generic extension infrastructure only after its hypotheses | 396–397 | L | An independent precise engulfing theorem can be formulated now. The actual geometric application waits for #5; a compact-engulfing success assumption is not its proof. |
| 7. Coherent signed finite-exterior diffeomorphisms and S–B quotient/retained-model identification, including correct regular locus and framing | #1–2; actual relative slice sequence chosen compatibly with #5–6; finitePair, corrected block-union complement, Regions/fibre/end tools | 394–397, Theorem5.2 and proof5.1 | L | Quotient/root/topological adapters can start now. Strict geometric nesting, standard slices and coherent smooth comparisons remain real construction work. |
| 8. Extend the controlled retained union to compact K inside the old tower; prove correct intrinsic/doubled frontier, old-boundary contacts, four spines, smoothness and the chosen admissible collar lift; project to P | #5–7; generic shrinking-source/end-extension results and quotient ends; PP's existing conditional projection | 393,396–397 | M for final assembly **after** all preceding suppliers | Only elementary quotient lemmas/projection now. Actual limit embedding and collar lift wait for those suppliers. This excludes row10/1.1 shrinking and Whitney return/action. |

**(d) Collar endpoint, full versus shrunk, and common quotient.**

**COMPILED, replay 002 and final ReviewChecks.** With e₀:X≃H and transition A:H≃H, the equation `A(x)=e₀(P.collar x)` gives `e=e₀.trans A.symm`. Conversely a normalized s gives `A=s.e.symm.trans e₀`. These are inverse-existence implications and require no setwise pair assumption. `admissibility_independent` also checks that existence of an extension does not depend on which initial e₀ was chosen. It is the existence of a normalized whole-space map in another form, not a source of that existence.

**COMPILED.** Fixed-window normalization has the identical algebra. A full solution restricts to a window using the same map; a window record is not a term of `RelativeOpenStandard P`. `window_nonempty` checks that the numerical room conditions can be satisfied for each 0<ρ<normalRadius: take the original cut and any σ strictly between ρ and normalRadius. This proves only that windows exist, not that a transition extends on one. `compactCollarInWindow` uses norm≤ρ<σ on the radial subcollar of the *entire* compact normal disk; `window_compact_equation` is exactly the same e restricted there.

**ARGUED — geometric admissibility.** The extension equations include the whole attaching solid-torus parameters and normal coordinates, so they express the necessary framing-sensitive normalization once those coordinates have a geometric meaning. A producer from actual smooth/neat collars with the correct extendable framing can aim to prove such a result on a compact normal window via collar/germ identification and a justified ambient extension. Merely matching a core circle, counting winding in an abelianization, or having a setwise pair homeomorphism is inadequate. Addendum A (pp.361–362, F:215–226) supplies a homeomorphism smooth on *a* collar; it does not normalize an arbitrary fixed entire noncompact open-normal collar. The normalization and window existence theorems make no such false claim.

The prescribed ρ must also be chosen within the actual geometric neighborhood on which the frame comparison is available; the existential window cannot enlarge a bad normal region. Upstream choices of ρ and the frame must therefore be coordinated. CE's shrunk target retains this as a per-instance obligation and supplies no universal theorem. Its `RelativeOnWindow` output cannot satisfy the existing `ChosenHandle.exact_frame` on the old whole collar without a new restricted consumer or a proved reindexing. B/REPORT.md:29 already makes this distinction. No additional blocker in B was found.

**COMPILED — adapter correctness and completeness relative to its input.** `chooseAlignedApproximants` uses the positive constant majorant 1 to choose a:H≃Y and b:X≃Y. The relative clauses, not the error bound, give

```text
b(P.collar x) = qβ(P.collar x) = qα(x) = a(x).
e = b.trans a.symm,       e(P.collar x) = x.
```

`ofCommonQuotient` returns exactly `RelativeOpenStandard P` for the same P, X, Q and literal H. `ofCommonQuotient_formula` identifies its actual chosen maps. No inverse of qα or qβ appears. Same-Y, whole-domain and exact relative hypotheses are explicit; there is no hidden extra normalization or new choice of a placed handle. Composition needs no further assumption.

**ARGUED — what remains outside this complete adapter.** The record does not construct the actual four-dimensional α or β, show correct design/gaps fibres, give a collar-compatible identification of two separately presented quotients, or establish properness/countable-null/singular-set hypotheses needed to invoke the shrinking theorems. Those are geometric producers. F's proof of 1.1 on pp.412–413 (F:2297–2349) explicitly uses a collar disjoint from gaps⁺, a proper β, one-point compactifications, and relative splicing near the deleted attaching region. A relative approximation theorem on an annular Ambient or a compact ideal core is not an instance of CQ's whole-H field. A merely small error cannot replace exact collar equality. If those exact relative fields are supplied, a second normalization theorem is unnecessary.

**(e) Three most valuable bounded follow-ups, in order.** All are ARGUED recommendations to Claude, not authorizations or dispatches. They preserve the existing active lanes and frozen bytes until a separately authorized revision.

1. **Repair and re-freeze the boundary-aware placement statement.** Bound: one actual tower and its attaching face; choose intrinsic/doubled frontier or an explicitly boundaryless whole level, retain sheets-exterior containment, and give the relative-open-collar sanity lemma in both conventions. State exactly which geometric smooth-embedding/atlas compatibility is required. Inputs: PT/PG, the compiled obstruction, the existing physical-boundary maps and p.393/p.438. Deliverable: a reviewed revised target and surviving conditional projection, not a new 5.1 proof. S–M statement/adapter task; can start now.
2. **Resolve one nontrivial full parent-child calibration on the chosen raw/corrected carrier.** Bound: one kink in the parent and one kink in its actual child, with the signed cases, complete normal disk/rim and root marking. Construct the comparison needed for PG's actual `edgeFill` from the certified corrected explicit model, or exhibit a precise obstruction and propose the corrected replacement. Do not repeat only the zero-child finitePair theorem. Inputs: existing finitePair/outer, cap traces, actual raw attachment diagnostic and corrected seams. Deliverable: a real full-torus geometric/model lemma or a falsification that determines the carrier choice. DESIGN-OPEN investigation; start now.
3. **Construct a genuine block mapping-cylinder supplier, beginning with one nonzero-kink block.** Bound: PG.BlockSpine for the literal block/core/positive boundary, including core/free-end identities, exact corner and the *whole negative-cylinder* equation, with source piecewise smooth/rounded compatibility stated correctly. Inputs: literal core/boundary, existing SDR and the six consistency lemmas, p.379, plus the model decision in task2 for eventual multi-block use. Deliverable: an actual geometric supplier, followed by the generator-circle cylinder restriction, rather than another abstract certificate. Likely M–L for the genuine one-block geometry; can begin now. It directly unlocks the first substantive row8 complement calculation.

The literal-H/type-III completion and actual common-quotient bridge identified in TR remain DESIGN-OPEN on row10; B solves their final algebra only. This review does not claim that freezing another input record closes that bridge, nor ask active ideal shrinking authors to duplicate their work.

**Scratch verification and integrity.** All runs used exactly `python3 dev/probe/run.py dev/probe/<file>.lean` from this review directory. No output olean was requested. Runner/environment were unchanged: Lean4.35.0, autoImplicit=false, maxHeartbeats=8000000, 240 seconds / 8 GiB. Every failed attempt remains in `dev/probe/runs/`; no watchdog killed a run. Compiler errors from failed runs are not source-package defects or successful evidence.

| Run / archived snapshot directory under dev/probe/runs | SHA-256 of .lean.txt | Exit | Meaning |
|---|---|---:|---|
| `001-ReplayPlacement` | `703721d0df03ab64b283e4218c856e80ae1897ee19b94f6bd8f0f0582b5a286d` | 0 | Exact PP source replay. |
| `002-ReplayCollar` | `a363247d7281bb975fd8ee8d304f84e71f985a5b12dcf94bfc2fd88093bdd744` | 0 | Exact CP source replay. |
| `003-ReviewChecks` | `d589ee05effe560c8b97bbec01e0717287d7ba8d61c6df22554a317f02fee1cb` | 1 | Failed diagnostic: IsOpen lemma notation and radius arithmetic. |
| `004-ReviewChecks` | `c9b0b5fb3eb22daa6e263dc6520392c85697c3f52e3ae3906a8c9da899703fdc` | 1 | Failed diagnostic: unavailable midpoint lemma names. |
| `005-ReplayPlacementSafety` | `d5a4237c6a1c106e26c395bcb0976c263a229535426bff9e407f438b2f674044` | 0 | Placement all-owned safety replay: 285 declarations, std3. |
| `006-ReplayCollarSafety` | `b859fc81d9d5987f772e9cae53b25acc78dc73420b96a46197dbc41138e01918` | 0 | Collar all-owned safety replay: 119 declarations, std3. |
| `007-ReviewChecks` | `32cf5f7fcc5395810e8003aacf65d31799dcc48f4fbf460a97bdd525f41ee4a4` | 1 | Failed diagnostic: Exists elimination into a Type-valued window. |
| `008-ReviewChecks` | `701f967bf5768885644a85dbbf48e9da51d0680c22eaf051a9f5ae83dbfb97af` | 0 | Successful initial obstruction/normalization/window checks; one unused-section-variable warning. |
| `009-ReviewChecks` | `9382b4d75ca42492a68c716e820d78b2aad9220a7fd7d5fde3c333ca1d95103b` | 1 | Failed added nontriviality checks: rootKinks namespace. |
| `010-ReviewChecks` | `4d8ee32ddad5660dc487367e4b5aa58c87a3ae7903915e88ecdc194c84aaf2a3` | 1 | Failed root-point proof: local radius let needed explicit change. |
| `011-ReviewChecks` | `a2eca440966dbf9284ae4555af9890f40b497d0d22f910fedc310b2d8d84482d` | 0 | Final obstruction, nontriviality, normalization, window and cast checks; zero diagnostics. |

Current scratch `.lean` files match the successful replay hashes above; `ReviewChecks.lean` matches run011. The unchanged runner has SHA-256 `2fdf4e6e9dfb2c70b53b3617fc23a5fff80ab1acaaeb85ef308786d706a488c5`. Runs003/004/007/009/010 are preserved failures; none is counted as a passing file.

Exact-source replays of PP and CP passed, independently elaborating their bodies against the prepared target imports. Replays of the command-only author safety gates passed: **285** placement and **119** collar owned declarations, no owned axiom/unsafe/partial/implementedBy constant and only the three allowed transitive axioms. These audit the imported objects, including provenance checks; they do not rebuild every imported source. `dev/probe/input_integrity.json` separately records checked current-source/archived-snapshot/olean/log hashes against all eight final author receipts; all checks are true. This is ARGUED filesystem verification, not Lean evidence.

**ARGUED filesystem checks.** Placement freeze checked before substantive review and again at completion: both entries OK. Collar freeze also checked at completion: both entries OK. The hashes bind the files actually reviewed; scratch replays of PP/CP are byte-identical.

| Reviewed artifact | SHA-256 |
|---|---|
| A/TARGET_FREEZE.sha256 | `e70cdcb9e513cf00280894ec76496848740eaeada37e8ebea0c84c8eabd2f7ce` |
| PG | `6c3536e314857e2057ffc3e93ab50b3aa007e75145e1d388d180c09ddfd1adbc` |
| PT | `27ba3b3b90dad44246dae3249fce46d3ec9e859a4b913e4ce2862a4c0b71b94d` |
| PP | `703721d0df03ab64b283e4218c856e80ae1897ee19b94f6bd8f0f0582b5a286d` |
| A/SPEC.md | `b5aa31577eeee9f6da00b85d2700e261b1e0bec2f1c7eb57bb9f5323c8aaa365` |
| A/ROW8_STATE.md | `25a3f13ae637607ecfb27eb74f22c0820eacc558cfa897376e9d25fda04ac138` |
| B/TARGET_FREEZE.sha256 | `aa3a3970304916c1706798aae6519d2319304fe8ca4e914af1fe6b3564cdb617` |
| CE | `d783663801bffe7bea3a9d96f70a8abd5dc651d6c0c3ef25ef150d53952119cf` |
| CQ | `91a8ff1ce8952b0c6791a857975b4761ebdd42102b1573ef345bf6b1c34c1046` |
| CP | `a363247d7281bb975fd8ee8d304f84e71f985a5b12dcf94bfc2fd88093bdd744` |
| B/REPORT.md | `bca29b36c1fa3f955dea52810cb0b993180f12e2d8e1f3b13a03cf0cb8d7b246` |
| TC | `d7826ba72e21e399cd7f6b65e6cd2dfe482268524ab2ef608c441b81825a5ef1` |
| TR | `8ff88c59364258c37c55661687b5f4f1ebf5f08d23f92a8001781e428a6e1da9` |
| F | `c193ad29becf7f8e5b9976b27db82086e5653db5fd7cf5ac55f31d8f0de875cf` |

No result here proves actual SixStageGeometry, controlled reembedding, model correctness, geometric collar extension, actual α/β recognition, a return tube, a Whitney move, DET, the same-W proper product, or the original Poincaré theorem.
