**LEAD-CX-REVIEW-HANDLE — independent pre-proof review, 2026-11-11**

**Overall: PASS_WITH_SCOPE.** No BLOCKER or MAJOR correctness defect found in the frozen Lean statements. The model is a normalized standard open 2-handle; its generated relation has the intended ideal annular classes and one central product cell. The eight obligations appear mathematically true as stated, but several require substantial new proofs. This review does **not** establish Theorem 8.1, the frozen reduction, actual Casson standardness, or the consumer. Two minor documentation corrections are identified below.

**Meaning of evidence and verdicts.** COMPILED means a named lemma in the scratch runs below checked in the supplied environment; these probes are explicitly **not official evidence**, fresh dependency audits, or accepted project proofs. ARGUED means source-based mathematical reasoning, not a Lean proof in this review. In particular, every truth assessment of a frozen target below is ARGUED. PASS means no statement correction is recommended; PASS_WITH_SCOPE adds a material proof-library or actual-model scope boundary. Neither means the target has been proved. No frozen target was proved here. No sub-agents, installation, Git operation, or write outside this review directory was used.

**Inputs and independence.** The initial `shasum -a 256 -c TARGET_FREEZE.sha256` returned 0, with all three files OK, before reading their contents. I read SPEC, the three frozen modules, both sanity modules, the supplied local Freedman text, the Ambient targets and proofs REPORT, and the threading consumer. My independent assessment was recorded in `dev/probe/INDEPENDENT_VIEW.md` before reading the reviewed `PROOF_DAG.md`. I then compared it with that DAG. Exact input hashes are in `dev/probe/INPUT_HASHES.json`. Imported sanity modules were inspected and used, not freshly rebuilt. The given Ambient proof report is treated as a supplier report, not independently re-audited here.

**Verdict per frozen statement.** File abbreviations here and below: M = reviewed `source/IdealHandleModel.lean`; D = `source/IdealHandleDecomposition.lean`; T = `source/IdealHandleTargets.lean`; S = `SPEC.md`; G = `PROOF_DAG.md`. Their root is `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_ideal_handle_model`.

| Frozen statement | Location | Verdict | Evidence / main qualification |
|---|---|---|---|
| `idealTheorem81Target` | T:19 | PASS_WITH_SCOPE | ARGUED: correct ideal whole-handle relative ABH endpoint; not yet the actual map to `CH/{gaps+}`. |
| `annularSaturationTarget` | T:30 | PASS | ARGUED: height constancy for Wh plus strict disk/gap bounds and spatial support. Not proved here. |
| `typeIIIFlatTarget` | T:36 | PASS | ARGUED: product cell has an ambient Euclidean chart; closedness/frontier necessities checked separately. |
| `handleQuotientTopologyTarget` | T:41 | PASS_WITH_SCOPE | ARGUED: proper metrizable quotient and the commuting annular diagram are substantial new topology, not consequences of the relation sanity theorem alone. |
| `ambientManifoldTarget` | T:64 | PASS | ARGUED: circle local charts times real and complex charts; second countability. |
| `majorantOpenRestrictionTarget` | T:68 | PASS_WITH_SCOPE | ARGUED: manifold MSP plus its relative corollary; no complete supplier in the supplied results. |
| `majorantTransportTarget` | T:78 | PASS | ARGUED: fine approximation is invariant under homeomorphisms via continuous positive error minorants. |
| `annularCollarGluingTarget` | T:88 | PASS_WITH_SCOPE | ARGUED: controlled extension over the explicit singleton collar; requires an end-control/pasting proof. |
| `singleFlatCellCompletionTarget` | T:101 | PASS_WITH_SCOPE | ARGUED: controlled punctured approximation followed by single flat-cell shrinking; existing compact theorem does not directly supply it. |
| `idealTheorem81ReductionTarget` | T:111 | PASS_WITH_SCOPE | ARGUED: the premises suffice by the diagram below; Step 3 and all new tools remain explicit. |

**Findings, by severity, with concrete fixes.**

No BLOCKER or MAJOR frozen-statement defect was found. The following proof risks are implementation boundaries, not findings that the unproved statements are false.

1. **MINOR — incorrect repository type in the documented normalization.** S:72–79 calls `Plane` equal to `ℝ × ℝ` and writes the normalization into real/imaginary pairs. In the referenced actual library, `Poincare4D.KinkyPlumbing.Plane := ℂ` (`stable435/formal/Poincare4D/KinkyPlumbing.lean:32`) and `GlobalSelfPlumbing.Plane` is that abbreviation (`GlobalSelfPlumbing.lean:24`). **COMPILED:** `NormalizationCheck.lean` checks both type equalities by `rfl`. **Fix:** keep both factors complex and write `(b,n) ↦ ((R/4 : ℂ)*b, (N/4 : ℂ)*n)`, where R is the root outer radius and N the normal radius. Prove the subtype homeomorphism using their positivity and norm scaling. If real/imaginary coordinates are used for exposition, explicitly compose back with the complex coordinate equivalence. This does not invalidate M, D or T.

2. **MINOR — stale Ambient status in the DAG.** G:9 and G:25–27 still label c1/c2 UNPROVED/OPEN. The supplied `lead_ideal_whole_model_proofs/REPORT.md` reports `idealAmbientRelation_holds` and `idealAmbientLocalization_holds` proved at the same frozen targets, with the latter conditional on `idealStepThreeTarget`. **ARGUED (source inspection):** update the DAG to cite that proof package and distinguish author proof/audit status from acceptance. Preserve Step 3 as open; do not change the frozen reduction signature. S:107–108 is more carefully historical (“not proved in this phase”), but should link the later supplier to prevent confusion.

3. **High proof risk — generic MSP is a major dependency.** T:68–74 is a general theorem for all metrizable four-manifolds, all saturated opens, and a closed singleton-fibre relative set. **ARGUED:** it is justified by Freedman §7 Theorem 7.3 and Corollary 7.1, not by restricting an arbitrary approximating homeomorphism: such a homeomorphism need not take U onto q(U). **Concrete proof action:** supply a genuine relative MSP proof/library, or let the lead propose a narrower directly controlled annular restriction statement and re-review the corresponding reduction. The existing compact-core localization does not discharge this obligation. Do not allocate the current generic statement as routine Mathlib packaging.

4. **High proof risk — topology at the inner seam must precede recognition.** T:41–56 needs properness, metrizability, and the quotient diagram. **ARGUED:** neither `typeIII_exact_element` nor merely a closed equivalence relation with compact fibres proves this whole noncompact assertion. **Concrete proof action:** prove closed-map/upper-semicontinuity control at the retained radius-1 seam and on a handle exhaustion, then compact fibres and metrization; reuse Ambient quotient comparison on the saturated annulus. No compact support in H can be claimed by transporting all of `coreK`: the normal-radius-4 end is deleted.

5. **High proof risk — completion is not an application of the compact theorem to q.** T:101–107 has many possible nontrivial fibres off C, although their punctured quotient is ABH. `NullStarLikeRel.lean:120–145` treats a compact source/target and a map whose only nontrivial fibre is the flat cell. **ARGUED:** first construct a controlled extension F of one punctured homeomorphism with F(C) = y₀; then F has only that cell fibre and can be shrunk locally. **Concrete proof action:** prove end control, continuity, properness and error composition, and localize the single-flat-cell theorem. Do not silently apply its singleton-other-fibres hypothesis to the original q.

**(a) Handle, collars, and radial placement.**

**ARGUED:** H is `closedDisk(4) × openDisk(4)`. Its retained manifold boundary is `sphere(4) × openDisk(4)`, exactly the attaching region; it is noncompact despite bounded coordinates. This is Freedman's standard open 2-handle as a pair after positive radial rescaling. The collar is radial in the base factor and uses all retained normal radii. `collarRegion`, `attachingCollar`, and `protectedCollar` are different, intentionally: base norm >3, >7/2, and ≥7/2. The latter contains a neighborhood of the attaching boundary and has a positive buffer from CIII. The boundaryless-manifold restriction theorem should be applied to Ambient, never directly to H at its attaching boundary.

**COMPILED — `BoundaryChecks.radial_endpoints`, `excluded_endpoints`, `inner_seam_retained`, `outer_seam_deleted`:** `radial 0 = 1`, `radial 1 = 4`, neither height belongs to `annularDomain`; the raw point at t=0 with base norm ≤3 is a retained point of CIII; every raw point at t=1 is outside H. **COMPILED — `NecessaryConditions.raw_radial_limit`:** for fixed angle/base, the raw chart tends to its literal value as t tends to either endpoint (indeed any real height). Thus the inner limit lands on the radius-1 face; the outer limit exists in ℂ² but not in H.

**COMPILED — `BoundaryChecks.chart_range_exact`:** the imported range theorem gives exactly `{‖b‖<4, 1<‖n‖}` inside H. This is an annular coordinate region, not all of `H \ CIII` and not disjoint from the collar. **COMPILED:** `annulus_is_not_disjoint_from_collar` uses `(b,n)=(15/4,2)` in both the annulus and protected collar; `NecessaryConditions.complement_not_only_annulus` uses `(15/4,0)` outside CIII and in the large collar but outside the annulus. The attaching boundary `‖b‖=4` is also omitted by the chart. The imported `handle_cover` supplies the correct cover by annulus, CIII and collar. S:51–68 describes this accurately; no change to the chart domain is recommended.

**ARGUED:** the angle is the angle in the normal disk and t its radius parameter; w is the complex base coordinate. The design's retained Cantor heights are c in `(0,1)` and the complementary gap heights between them. Its c=0 endpoint is absorbed into the central cell, while c=1 is deleted with the outer normal boundary. Auxiliary Ambient heights outside `[0,1]` used by the finite padded stages are not additional handle levels. **COMPILED — `NecessaryConditions.padded_endpoints_are_not_annular`:** both -1/20 and 21/20 are in the root padded cell. Therefore a finite padded stage cannot simply be asserted to lie in this annular domain. S:68 is essential.

**(b) Exceptional element, closedness, frontier, collar.**

**ARGUED (primary source):** Freedman, printed p.426, local text lines 2884–2885, says: “The exceptional type III element is the smooth (with corners) 4-cell D′ × D′ ⊂ H.” The radius-3 base disk times the radius-1 normal disk is exactly such a normalized product, not a collection of disk fibres. Printed p.401, lines 1873–1893, chooses a collar in each disk; their normalized inner radii need not agree. Addendum A, printed p.362, lines 229–231, identifies its Casson-side counterpart as the central gap. This latter identification is not supplied by the coordinate definitions.

**COMPILED:** `BoundaryChecks.central_closed` proves CIII closed in H; `RelationChecks.class_shape` and the imported `typeIII_exact_element` show it is one exact equivalence class for arbitrary P and θ. `BoundaryChecks.seam_join` checks that all retained raw inner-seam points with base norm ≤3 are related, including different angles and base points. Distinct explicit central points are checked in `no_singletons_in_central_cell`; their membership in CIII is immediate from the defining inequalities (ARGUED).

**ARGUED:** CIII is compact and its frontier in H is precisely

`{(b,n) | ‖b‖≤3, ‖n‖≤1, and (‖b‖=3 or ‖n‖=1)}`.

Both faces and their corner are retained and lie in the interior of H. **COMPILED — `NecessaryConditions.frontier_faces`:** every frontier point belongs to that displayed set. The converse and compactness are ARGUED: strict inequalities give interior points; at either equality a small outward perturbation in that factor stays in H and leaves CIII. Closed bounded product disks are compact. A full flat Euclidean chart, as required by T:36, is stronger than these checks and was not constructed.

**COMPILED — `RelationChecks.collar_singleton_of_support`:** assuming exactly c1's strict `coreU` support for nontrivial Ambient pairs, every HandleAlphaRel pair with its first point in `collarRegion` is equal. Therefore for admissible designs and the supplied c1 theorem, the whole large collar, and hence the protected collar, misses every nondegenerate class (ARGUED application of c1). This is stronger than only checking disjointness from CIII. The imported sanity module separately proves CIII disjoint from the protected collar.

**ARGUED:** fixing all of `collarRegion` during central shrinking would be impossible: continuity would force agreement on its base-radius-3 frontier, where distinct points of CIII have one quotient value. The 7/2 buffer avoids that obstruction. The target fixes the buffered collar, not the larger one.

**(c) Relation and possible missing identifications.**

**COMPILED — `RelationChecks.class_shape`:** every related pair is either equal, an annular pair supplied by `HandleMinusGen`, or a pair of central-cell points. **COMPILED — `annular_relation_exact`:** for X,Y in Annular,

`HandleAlphaRel P θ (chart X) (chart Y) ↔ AmbientMinusRel P θ X Y`.

These checks use chart injectivity and disjointness from CIII, and do not assume annular saturation or admissibility. Thus the second equivalence closure creates no unintended annular mergers and no merger of an annular point with the central cell. Points outside these two regions remain singleton unless already equal.

**ARGUED:** the Ambient relation already includes the equivalence closure of Wh, entire disks, and **closed** holes. It therefore retains the hairs and endpoint Wh amalgamations of a hairy red cell; replacing it by three independent disjoint collapses would be incorrect. The lower/upper endpoints of every actual middle-third gap lie strictly between 0 and 1, so they remain in the annulus. The global endpoints 0 and 1 are different: all supported inner-seam points are central, all outer endpoint points are absent. There is no missing generator linking an interior type I/II element to CIII: disk heights stay strictly between 0 and 1, holes do too, and Wh classes have a single height. Sequences of classes may accumulate on CIII, which is a quotient-topology issue, not a request to add equivalence edges between distinct classes.

**ARGUED necessary conditions for saturation:** if a Wh generator relates distinct X,Y, arbitrarily short padded cells force equal heights, so neither can cross 0 or 1. A closed-hole generator stays in its gap `[l,r] ⊂ (0,1)`. For disks, the disk-family clause gives a y in `[l,r]` with `|t-y| < ε+κ ≤ ρ < r-l`. For a middle-third gap, `l ≥ r-l` and `1-r ≥ r-l`, hence `0<t<1`. c1 gives spatial norm <3 for distinct related points, hence <4. These properties persist through finite equivalence chains. This supplies a proof plan for T:30, not a proof of that frozen target here. It also explains why compact-core support alone, with height range (-1,2), is insufficient.

**ARGUED scope:** exactness for the explicit ideal relation is not exactness for the actual geometric `D(α)`. The heightwise actual/ideal Wh, disks, holes, seam and framing comparisons remain separate. Nothing in the two closure definitions establishes those comparisons automatically.

**(d) Target fidelity, truth and engineering size of the eight obligations.**

**ARGUED:** T:19–26 captures §7's positive continuous source-majorant definition of ABH, properness, and equality with q on a protected collar. Its existence clause prevents vacuity over metric realizations. Its canonical-quotient recognition follows from any one approximating homeomorphism and quotient uniqueness, so this is harmless redundancy, not an additional independent geometric conclusion. Requiring the approximation clause for every genuine metric realization is appropriate: quotient uniqueness plus fine-error transport handles a change of compatible realization/metric. The target is Theorem 8.1 **for this ideal relation**, stronger than bare recognition; it is not literally the actual `H → CH/{gaps+}` until the actual quotient diagram is proved. It does not include the smooth collar conclusion of Addendum A.

All truth assessments in the following table are **ARGUED, not COMPILED target proofs**. Sizes are rough new Lean source lines including useful auxiliaries, not confidence intervals or completion percentages. They exclude Step 3 and actual-model comparisons.

| Obligation | True as stated / proof route | Exists already? / appropriate proof level | Size estimate |
|---|---|---|---|
| `annularSaturationTarget` | Yes; the height and support argument above, followed by EqvGen induction. | Ideal-design gap/stage/disk lemmas plus Mathlib real analysis; no shrinking theorem needed. Suitable for a weaker prover with an explicit generator-by-generator plan. | 200–500 lines. |
| `typeIIIFlatTarget` | Yes; round Euclidean 4-ball → product disk by radial norm change, then an open bounded chart inside `{‖b‖<4, ‖n‖<4}`. Must map the whole closed ball onto CIII. | Mostly Mathlib coordinate/convex geometry; package into project's `IsFlatFourCell`. The existing star-like conversion consumes flatness, not its construction. Suitable with a precise chart plan. | 200–500 lines. |
| `handleQuotientTopologyTarget` | Yes; exact kernel, proper restricted Ambient quotient, controlled central extension, untouched collar and quotient uniqueness. No whole-H recognition is assumed. | Reuse project's quotient-support/comparison tools and ideal geometry; substantial generic topology. Not a weak-prover one-shot task; split seam closedness, properness/metrization, and annular diagram. | 700–1,600 lines. |
| `ambientManifoldTarget` | Yes; angle/circle local charts times ℝ and ℂ, with second countability. `IsFourManifold` has the needed boundaryless local charts; metric hypotheses supply separation. | Mathlib-level packaging plus existing `angleH`. Suitable for a weaker prover with chart choices specified. | 100–250 lines. |
| `majorantOpenRestrictionTarget` | Yes; MSP makes q restricted to saturated U ABH. Properness makes q(A) closed and q over q(A) a homeomorphism; apply the relative corollary inside q(U). An approximant at constant error 1 supplies Y's manifold structure. | New serious shrinking/manifold-deformation library. Existing compact relative shrinking/localization is not a supplier. Not suitable for a weak prover from a short plan. | At least 1,500–3,000 lines with deformation lemmas available; no defensible upper bound from the supplied stack if Edwards–Kirby must be formalized. |
| `majorantTransportTarget` | Yes; choose continuous positive source control depending on q(x), target-homeomorphism continuity and the prescribed error. ABH itself implies continuity of q if needed. | Mathlib metric paracompactness/error-minorant calculus. No shrinking construction. Suitable with a written selection lemma and composition plan; uniform continuity must not be substituted. | 200–500 lines. |
| `annularCollarGluingTarget` | Yes; choose annular errors vanishing toward its frontier in `H\CIII`, extend by q on the remaining collar points, then prove the extension is a homeomorphism with the desired error and fixed set. | Mostly controlled metric/topological extension using properness and explicit geometry, rather than a new Bing shrink. A weaker prover can handle separated lemmas after an expert specifies the inverse-continuity argument. Existing compact pasting does not directly apply. | 300–800 lines. |
| `singleFlatCellCompletionTarget` | Yes; extend a sufficiently controlled punctured homeomorphism by crushing C, then approximate this single-flat-cell map relative to A. C compact and disjoint from closed A allow local support avoiding A. | Project single-flat-cell shrinking plus new noncompact majorant/end-control and composition lemmas. Not plain Mathlib or a direct application of the compact theorem. | 600–1,300 lines after local shrinking tools; split into several modules. |

**ARGUED gluing detail:** the collar hypothesis does not explicitly assert that the entire collar is saturated. This is not a counterexample to T:88. Saturation of the annulus plus the handle cover and exact central fibre show that a point outside the annulus and CIII has its entire fibre in the nonannular collar; collar injectivity makes it singleton. Those are the points over which the annular approximant is extended by q. On the overlap, error control toward the nonannular frontier is needed; two unrelated homeomorphisms cannot simply be pasted. Protected annular points are already fixed. The explicit cover and y₀-fibre assumptions are doing real work here.

**ARGUED completion detail:** on `X\C`, choose a punctured approximant with error at most `dist(q(x),y₀)/2` and also below the final prescribed error budget. Then its image tends to y₀ when x tends to C, and `dist(q(x),y₀) ≤ 2 dist(h(x),y₀)` controls the converse end. Properness prevents an inverse sequence near y₀ from escaping to infinity; local compactness supplies the compact neighborhood needed in that argument. Extending h by y₀ on C yields a proper quotient with exactly one nontrivial fibre. The flat-cell chart provides local shrinking away from A. Controlled approximation of this extension, followed by the original error estimate, supplies the final ABH assertion. These steps justify the generic statement but are not formalized in this review.

**(e) Conditional reduction and whether a premise hides the conclusion.**

The following is **ARGUED**, not a proof of the frozen reduction. The small formal checks are identified explicitly.

1. Unpack the one supplied `AdmissibleDesign P θ` into the same path design, nonempty-path exclusion, ρ/ε/κ/W, disk-family and separator data. Keep `idealStepThreeTarget` explicit. Use the supplied c2 with those data to obtain a metric Ambient quotient `qa`. Its universal clause, extra closed set ∅ and any m (say 0), gives properness and `MajorantNearHomeomorphismRel qa coreUᶜ`.
2. `coreUᶜ` is closed. c1 makes every fibre through that set singleton. Ambient is locally compact and satisfies the manifold target. The annular domain is open by the sanity module; annular saturation and the exact quotient relation give `qa⁻¹(qa(D))=D`. Apply majorant restriction with A=`coreUᶜ`, U=D.
3. For any metric handle quotient q, T:41 provides properness, its exact central fibre, the open saturated annular image, collar facts, and `ht : qa(D) ≃ₜ q(annularImage)` commuting with the literal chart. Construct `j : Annular ≃ₜ annularImage` from the proved continuous open injective chart with its exact range. Transport the restricted approximation using source homeomorphism `j.symm` and target homeomorphism ht. The commuting equation identifies the resulting function with `imageRestriction q annularImage`.
4. The transported relative set contains the protected collar in the annulus: **COMPILED — `NecessaryConditions.protected_coordinates_fixed`** checks base norm ≥7/2 implies the annular coordinate is outside coreU. Weaken the fixed-set requirement to exactly that protected subset. This is elementary monotonicity, not a further shrinking theorem.
5. Apply annular-collar gluing, using q's properness, quotient property, central fibre and all collar/annulus hypotheses supplied by T:41. Obtain majorant approximation of q off CIII, fixing the protected collar there.
6. `protectedCollar` is closed and disjoint from CIII by the sanity module. Handle is locally compact (closed complex disk times open complex disk). Apply flatness and single-flat-cell completion to obtain the universal ABH clause for q on all H. Properness was already supplied by T:41.
7. Quotient existence comes directly from T:41. Choose that metric realization and one approximating homeomorphism (e.g. the majorant 1). Quotient uniqueness gives `e : Y ≃ₜ HandleAlphaQuotient P θ` satisfying `e(q x)=handleAlphaProjection P θ x`. Compose the chosen homeomorphism with e; its protected-collar equation follows. This produces the separate canonical recognition clause without demanding a metric on the canonical quotient in the target statement.

**COMPILED necessary condition — `NecessaryConditions.relative_fibres_singleton`:** if both x and y lie in a fixed set of a majorant approximation and q(x)=q(y), then x=y, because one approximating homeomorphism is injective. The support/collar checks above meet that necessary condition; the central cell is not in the protected set.

**ARGUED:** no premise is simply the conclusion renamed. The topology target includes the needed existence/properness part, not whole-handle recognition. Gluing assumes annular ABH and supplies only punctured ABH. Completion is a generic one-flat-fibre theorem whose geometric hypothesis is independently checkable. They are substantial parts of the proof, not free definitions. The global Ambient localization and Step 3 contain the difficult ideal type-I/II shrinking input. The reduction itself should be about 200–450 additional lines once its suppliers exist; its truth does not discharge those suppliers. The given Ambient report supplies c1 unconditionally and c2 conditional on Step 3; it does not remove Step 3.

**(f) Gap to the actual consumer.**

All statements in this paragraph are **ARGUED** from the primary source and the supplied consumer. `RelativeOpenStandard P` uses P for an actual placement, distinct from the path-design P above. It asks for `e : X ≃ₜ OpenHandle Q` and `∀ x : OpenCollar Q A.framed.cut, e (P.collar x) = x.val` on the **entire prescribed collar** (`CONSUMER_OF_ROWS_8_10.md:54–59`). The ideal target alone supplies neither that X nor that placement nor the homeomorphism.

The intervening work is:

- Finish Step 3 and the eight new obligations, or obtain a re-reviewed narrower proof route with the same ideal endpoint.
- Produce the actual S(Q) design from §§5–6, with the branch-dependent ordered six-stage packages, sibling endpoint reembeddings, common-prefix coherence, and the actual zero-framed disks/holes/Wh elements at each height. A repeated single-tree adapter does not supply this whole four-dimensional comparison.
- Identify the whole ideal standard-handle quotient with the actual α quotient, including the central cell, deleted normal end and attaching collar; establish the actual maps commute. A bare end-class bijection or quotient homeomorphism without source/relative control does not transfer the required approximation statement.
- Supply the actual β-side whole-space relative recognition into the **same** common quotient for the actual retained Casson space X. With `α' : OpenHandle Q ≃ₜ Y` and `β' : X ≃ₜ Y`, use `β'.trans α'.symm` and prove its collar equation. Do not invert the original noninjective α or β quotient maps.
- Prove the model/raw/corrected quotient and zero-framing comparisons, root-radius rescaling, and allowed collar normalization for the specific placement. Q may be the finite six-stage tower tree while the reembedded Casson tree is different. They must not be identified by notation.
- Match the prescribed collar width and parametrization. The ideal protected collar starts at normalized base radius 7/2 (ratio 7/8 of the outer radius); an arbitrary consumer cut need not give a collar contained in its rescaled image. Choose justified coordinate/collar normalization or prove stronger relative control. Pointwise attaching-boundary agreement, or a setwise pair homeomorphism, does not establish this full collar equation. Addendum A's smooth collar provenance is additional geometric data, not present in T:19.

Once the consumer's relative homeomorphism and actual placement are supplied, `chosenHandleOfRelative` is the elementary transport already reported by the threading package. Same-track return and H5 remain further consumers and are not consequences of this review.

**Scratch execution ledger.** Only the prescribed command form was used, with outputs in `dev/probe/objs` and archived runs under `dev/probe/runs`. The supplied runner uses Lean 4.35.0, 240-second and 8-GiB caps. No target proof, dependency rebuild or official receipt was produced. All successful runs below used about 3.8 GiB RSS and completed in 9–22 seconds. Printed axiom checks for the listed review lemmas reported only `propext`, `Classical.choice`, `Quot.sound`; this is not an all-owned transitive audit of imported suppliers.

| Final scratch file | sha256 | Command (relative to this review root) | Final run / exit |
|---|---|---|---|
| `dev/probe/BoundaryChecks.lean` | `9a814f4e62aace0ee0513bc847cd6792b96a1e14a77467c68c7d3a9df58a832e` | `python3 dev/probe/run.py dev/probe/BoundaryChecks.lean BoundaryChecks.olean` | `002-BoundaryChecks` / 0 |
| `dev/probe/RelationChecks.lean` | `3e12e3591d29c1a0d3066c5ffec40dfe8c73900aac781f31279ab61416495dcb` | `python3 dev/probe/run.py dev/probe/RelationChecks.lean RelationChecks.olean` | `003-RelationChecks` / 0 |
| `dev/probe/NecessaryConditions.lean` | `895282040f3aa44a9a89557dd33ce73f6b73459f72345c5431b8b7714618a5db` | `python3 dev/probe/run.py dev/probe/NecessaryConditions.lean NecessaryConditions.olean` | `004-NecessaryConditions` / 0 |
| `dev/probe/NormalizationCheck.lean` | `36ad7c3e88a47bb58e2bb2492fdc55099da56cbf9c15bb6281f0f68669412f46` | `python3 dev/probe/run.py dev/probe/NormalizationCheck.lean NormalizationCheck.olean` | `005-NormalizationCheck` / 0 |

Run `001-BoundaryChecks` exited 1: initial subtype witnesses needed unfolding of `handleSet`, and two exploratory `#check` names were absent. Its exact draft and log are archived. No conclusions rely on that run; successful run 002 supersedes it. Lean emitted automatic sorry warnings for failed declarations in that failed draft; no explicit sorry/admit was introduced, and successful final probes have none. Run 004 has only a deprecated `push_neg` tactic warning. A full archive hash/exit ledger is in `dev/probe/RUN_LEDGER.json`.

**Final freeze check.** At 2026-11-10T17:58:53.793208+00:00, the same `shasum -a 256 -c TARGET_FREEZE.sha256` returned 0:

```text
source/IdealHandleModel.lean: OK
source/IdealHandleDecomposition.lean: OK
source/IdealHandleTargets.lean: OK
```

The expected hashes at both checks were:

```text
70a90e006a0aca1b7e39cbf1a2fd65980cbc3a5d2cbfbb8f72f4e79e0cafac65  source/IdealHandleModel.lean
8702f9a0433f1025f28f8630518a3b99e2f65a408d785cd14a8374b28ce08fa8  source/IdealHandleDecomposition.lean
38f7b7e023d1f5a37cfc5ecac4f5763ee04e08454f3d31ad2ce65f8f15ff3c49  source/IdealHandleTargets.lean
```

All inputs in `dev/probe/INPUT_HASHES.json`, including both sanity sources, SPEC, DAG, primary text and supplier/consumer reports, still match the recorded hashes. The reviewed files and Git state were not modified.
