# LEAD-CX-H10B — explicit ideal design in an open handle

2026-11-11. **Definitions and statement freeze for review.** Only the coordinate and relation sanity facts are proved here. `idealTheorem81Target`, its conditional reduction, and all named new obligation targets are unproved definitions of propositions. The original theorem remains INCOMPLETE.

## 1. Source ledger and the intended conclusion

Line references below use these exact local files, with printed pages separately specified:

| Key | File |
|---|---|
| F | `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/sources/freedman1982.txt` |
| C | `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/core_casson_target/CandidateTargets.lean` |
| A | `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_ideal_adapter/SPEC.md` |
| AR | `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_review_adapter/REVIEW.md` |
| S | `/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_review_skeleton/REVIEW.md` |
| T | `/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_threading_contract/CONSUMER_OF_ROWS_8_10.md` |
| D | `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/actual_design_decomposition/source/DesignDecompositionTarget.lean` |
| I | `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/ideal_step_three/source/IdealAssemblyTarget.lean` |
| W | `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_ideal_whole_model/source/` |

Theorem 8.1, printed p.431, F:3080–3091, says that the proper quotient map `α : H → CH/{gaps+}` is approximable by homeomorphisms (ABH), with the relative boundary version also available. This is the **whole open handle**, including the exceptional type III element. In §6, printed pp.405–406, F:2022–2076, α and β have a common target; disks are added to the holes/gaps before crushing. The quotient maps are homeomorphisms near the attaching region. Theorem 1.1, printed p.361, F:187–190, recognizes the whole Casson-handle pair; Addendum A, F:215–218 and 225–231, additionally gives a smooth attaching collar and identifies the central gap. These latter smooth/geometric comparisons are not definitions of the ideal model.

ABH here has the source-majorant quantifier of §7, printed pp.413–414, F:2354–2382: for every continuous positive `η` on the source, a homeomorphism `h` satisfies `dist (q x) (h x) < η x`. Agreement relative to a collar means `h x = q x` there, since source points and quotient points have different types. `MajorantNearHomeomorphismRel` in W/`IdealAmbientLocalizationTarget.lean:21–25` makes this precise.

The frozen ideal target retains BOTH approximation and recognition. For every admissible ideal path design it requires a metric quotient realization, a homeomorphism from the handle to the canonical quotient agreeing with its projection on the protected collar, and properness plus majorant approximation for every metric realization of that exact quotient. The existence clause prevents a vacuous universal statement over absent metric realizations. Recognition alone would suffice for the eventual α/β composition, but the approximation clause records Theorem 8.1's actual content and its relative control.

## 2. The chosen normalized handle and chart

Definitions: `source/IdealHandleModel.lean:13–48`. Write a handle point as `(b,n) ∈ ℂ × ℂ`:

```
H = { (b,n) | ‖b‖ ≤ 4, ‖n‖ < 4 }.
attaching region = { ‖b‖ = 4 }.
collarRegion = { ‖b‖ > 3 }.
attachingCollar = { ‖b‖ > 7/2 }.
protectedCollar = { ‖b‖ ≥ 7/2 }.
CIII = { ‖b‖ ≤ 3, ‖n‖ ≤ 1 } ⊂ H.
```

The first disk is closed and the second disk is open. Thus H is bounded in these coordinates but is noncompact. Its physical boundary is the attaching boundary; the normal circle of radius 4 is deleted.

Freedman chooses a radial collar in EACH disk and denotes the remaining smaller disk by D′ (printed p.401, F:1873–1893). The radii 4, 3, 1 and 7/2 above are a normalization choice, not radii specified in the paper. Different inner radii in the two factors are permitted by independent radial rescaling. This choice leaves room for the ideal spatial frame of radius 3, and for a fixed attaching collar positively separated from the central cell. It makes the geometry explicit rather than requesting an unspecified embedding as a structure field.

In `Ambient = Real.Angle × ℝ × ℂ`, write `X=(a,t,w)`. The fourth-dimensional coordinate `t` is the radial Cantor coordinate in the **normal** disk, `a` its angular coordinate, and `w` the base-disk coordinate. The existing `angleH : Real.Angle ≃ₜ Circle` is from `actual_design_open_charts/source/DesignOpenCharts.lean:32–36`. Define

```
D = { (a,t,w) | 0 < t < 1, ‖w‖ < 4 },
J(a,t,w) = (w, (1+3t) · angleH(a)).
```

`chart : ↥D → H` is this literal formula with membership proofs. Its exact image is `{(b,n)∈H | ‖b‖<4, 1<‖n‖}`. The inverse is the normal argument via `angleH.symm`, radial coordinate `(‖n‖-1)/3`, and `w=b`. Normalization `n/‖n‖` removes the need for an angular branch cut.

| Ambient coordinate or region | Interpretation in this model |
|---|---|
| `0<t<1`, `‖w‖<4` | Exactly the chart domain. Cantor levels and complementary middle thirds become radii `1+3t`. |
| `t=0`, `‖w‖≤3` | Inner seam `‖n‖=1`, contained in CIII and absorbed into its one class. Not part of the annular chart. |
| `t=1` | Normal radius 4, removed from the open handle. The top endpoint is not a retained boundary point. |
| `t<0` or `t>1` | Auxiliary Ambient directions; excluded from this chart. Some values of the total raw formula happen to land in H, but are not used as coordinates. |
| `‖w‖≤3` | The old compact spatial frame, inside the base disk. Nontrivial Ambient classes are intended to have strict norm `<3` (phase-1 c1). |
| `3<‖w‖<4` | The unused base collar; all decomposition classes here must be singleton. |
| `‖w‖=4` | Retained attaching boundary, supplied by the collar rather than the annular chart. |
| `‖w‖>4` | Outside this handle model. |

The image omits the entire inner normal disk and the base boundary. `handle_cover` proves that the chart image, CIII and `collarRegion` cover H. They need not be pairwise disjoint: the annulus overlaps the base collar. CIII is disjoint from both the annular image and the collar. Thus no unexplained region is filled by an assumption.

The distinction between the two collars is necessary. CIII reaches `‖b‖=3`. Agreement on **all** `‖b‖>3` would, by continuity, force agreement on its boundary, identifying multiple boundary points of CIII under an allegedly injective approximant. The protected collar begins at 7/2. It is closed in H, contains the relative-open attaching collar and attaching region, and is disjoint from CIII.

The old compact core `[-1,2] × {‖w‖≤3}` is NOT wholly within D. Only its intersection with D transports to this handle. Restriction to the saturated annulus, inner-end completion, deletion of the outer end, and collar gluing are real additional obligations. Padding heights used to define finite stages are not new radial levels of the handle.

### Relation to the repository's standard handle

C:65–69 defines `StandardOpenHandle T` as `closedBall (0 : Plane) (outerRadius (rootKinks T)) × ball (0 : Plane) normalRadius`. C:41–63 gives its matching open attaching region and the retained candidate Casson space; C:75–89 distinguishes pair and marked targets. Our H is not definitionally that product of subtypes. Identifying ℂ with `Plane = ℝ × ℝ` by real/imaginary coordinates, the explicit normalization is

```
(b,n) ↦ ((outerRadius(rootKinks T)/4) · (re b, im b),
          (normalRadius/4) · (re n, im n)).
```

The inverse uses the reciprocal positive radii. This maps the base boundary and all collar equations with the same rescaling. It is an elementary future coordinate homeomorphism, not an actual Casson-standardness theorem and not an implicit equality of the finite tower tree with the reembedded infinite tree. No dependency on C or its old objects was added to the prepared Lean environment.

## 3. The exceptional element and the full ideal decomposition

Freedman's definition is the sentence on printed p.426, F:2884–2885: the exceptional type III element is the smooth, with corners, product 4-cell D′×D′. It is one whole decomposition element, not the angle circle, the axis, one disk, or a family of radial fibres. F:229–231 identifies its counterpart on the Casson side as the central gap. In our coordinates it is exactly CIII above, including both product boundary faces. Its normal radius-1 face meets the closure of the design annulus; the annular chart itself is disjoint from it.

Types I/II are recalled on printed pp.425–426, F:2855–2872. Type I consists of the unamalgamated generalized Whitehead continua. A type II element includes a diagonal solid torus (a closed hole), its threaded flat disk, and the incident Whitehead continua. Consequently separate independent collapses without an equivalence closure would be wrong.

The phase-1 `AmbientMinusRel P θ` is the equivalence closure of the Wh, disk and closed-hole generators (`W/IdealAmbientRelationTarget.lean:24–40`). The explicit handle relation is now:

1. `HandleMinusGen x y` holds if `x=chart X`, `y=chart Y` for annular representatives with `AmbientMinusRel P θ X Y`.
2. Add the pairs `x,y ∈ CIII`.
3. `HandleAlphaRel` is the equivalence closure of those pairs. Points outside the generators remain singleton elements.
4. `handleAlphaDecomposition` is the range of the equivalence classes, and `HandleAlphaQuotient` is `Quot (HandleAlphaGen P θ)` with its quotient topology. `handleAlphaProjection` is the canonical projection.

These are definitions in `source/IdealHandleDecomposition.lean:20–54`, with no chosen successful quotient, homeomorphism or shrinkability witness. `AdmissibleDesign`, lines13–18, merely packages the exact old path-design, nonempty-path exclusion, disk-family tolerance and separator predicates. It neither adds a manifold conclusion nor assumes the α theorem. Disk families with separation can be produced by `ideal_disk_sep/source/IdealDiskSep.lean:407–445` once the combinatorial input and positive tolerance are supplied.

The sanity proofs establish that CIII is nonempty, the annular chart is nonempty/injective/continuous/open with the stated range, and CIII misses every `handleTube`. Moreover `typeIII_exact_element` proves that the equivalence closure does not enlarge CIII, for arbitrary P and θ. This is a check on the definitions, not a quotient metrizability or shrinking theorem.

## 4. What still has to be proved for the ideal α theorem

The intended argument is the preliminary reduction of p.426, F:2886–2896, following the three Ambient factors. It does not identify the resulting ideal quotient with an actual `CH/{gaps+}` without a separate comparison.

The conditional target in `source/IdealHandleTargets.lean:111–115` has exactly these premises:

| Premise | Content and current supplier/status |
|---|---|
| `idealStepThreeTarget` | Explicit missing Step 3 input to the compact assembly. (E′)/(C′) do not by themselves supply the remaining (M). No whole Step 3 proof is claimed here. |
| phase-1 c1 `idealAmbientRelationTarget` | Exact generated relation of the composite on the core; nontrivial classes supported in coreU. Frozen in W, not proved in this phase. |
| phase-1 c2 `idealAmbientLocalizationTarget` | Metric Ambient quotient, properness, global relative majorant approximation, conditional on Step 3. Frozen in W, not proved here. Existing proved `idealAssembly_holds` (`IdealAssembly.lean:71`) supplies only its compact-core precursor; I:44–57 gives its exact inputs. |
| `annularSaturationTarget` | The restriction `0<t<1, ‖w‖<4` is saturated for the Ambient relation. Requires Wh height constancy, disk bounds, hole gap bounds and closure induction. Not supplied by coreU support alone. NEW. |
| `typeIIIFlatTarget` | Explicit product cell CIII has a full Euclidean flat 4-cell chart in H. Existing `IsFlatFourCell.nonempty_starLikeChart` converts such a proved fact to a star-like chart; it does not construct this product chart. NEW. |
| `handleQuotientTopologyTarget` | Metric quotient realization and properness; exact central fibre; open saturated annular image; untouched open collar; annular quotient homeomorphism commuting with the literal J. Takes c1 explicitly. No whole-quotient recognition is an input. NEW. |
| `ambientManifoldTarget` | Separable local Euclidean 4-charts for Ambient, via circle charts and products. A genuine geometric condition, no quotient recognition. NEW elementary packaging. |
| `majorantOpenRestrictionTarget` | Restrict ABH to saturated open subsets in the manifold setting of Theorem7.3. Source manifold and local compactness are explicit; target manifold follows from one approximating homeomorphism. The relative set is closed and consists of singleton fibres, as c1 supplies for coreUᶜ. NEW analytic/topological tool. |
| `majorantTransportTarget` | Transport majorant approximation through coordinate homeomorphisms. Requires continuous positive error control, not uniform continuity of an arbitrary homeomorphism. NEW packaging. |
| `annularCollarGluingTarget` | Add the untouched collar to approximate on `H\CIII`, fixing the protected collar. Stated only on this explicit handle, with quotient/injectivity and saturation hypotheses; no general locality theorem for arbitrary metric spaces is assumed. NEW. |
| `singleFlatCellCompletionTarget` | From proper quotient approximation off one flat cellular fibre, extend over it and approximate the remaining single-cell collapse, relative to a disjoint closed set. Generic, with actual flatness/properness hypotheses. NEW noncompact completion. |

Existing proved local ingredients include `idealStepOne_holds`, `idealStepTwo_holds`, `idealCore_holds`, `idealDiskSep_holds`, and the conditional `idealAssembly_holds`. Their signatures do not include any of the new global completion conclusions. `NullStarLikeRel.lean:120–145` proves `nearHomeomorphismRel_of_single_flatFourCell` for COMPACT spaces and constant errors. Its noncompact majorant upgrade, and the controlled extension at the removed-cell end, still need work.

Proposed reduction: take c2 with the empty extra closed set, restrict to D by saturation and majorant restriction, and transport through J and the annular quotient diagram. c1 ensures the large base collar is singleton. Use the buffered collar gluing to obtain approximation on `H\CIII`. Apply flat-cell completion with the closed protected collar. Finally quotient uniqueness transports a metric realization's homeomorphism to the canonical quotient. Every step after c2 is a named obligation or elementary quotient bookkeeping. No such reduction proof is included in this phase.

Theorem7.3 is stated for manifolds without boundary (F:2630–2633), not arbitrary locally compact spaces. The current target applies it on Ambient. The handle's attaching boundary is dealt with by the separately stated collar extension. The direct general restriction route uses Edwards–Kirby in Freedman's proof (F:2625–2629); footnote14, F:2650–2652 in this extraction, says that careful application-specific replacements can avoid it. This freeze does not claim the general tool is already in the Lean library or that the torus trick is unavoidable for this project. See PROOF_DAG for the resulting substantial open work.

## 5. Which branch/tree must be compared

The ideal **general** `IsPathDesign P` is branch-dependent. Only the adapter specialization `treeDesign T e = range (vertexPath T (e.length+1))` repeats one LevelTree at every Cantor cell of the same depth (A:98–130). Thus it is incorrect to describe all existing ideal theorems as one-tree theorems.

Freedman needs the associated dyadic tree S(Q), not simply that specialization. At each finite binary/Cantor word e, its label τ_e is an ordered family of SIX-stage towers with specified ordered sixth-stage generators. Appending either Cantor digit preserves the required number of components/generators. The branch at radius c determines its tree Q_c, six stages per edge; the all-2 branch is Q. For the two endpoints of a gap, the lower endpoint's eventually-all-2 tail must embed, with the given orderings, into the upper endpoint's τ-package by Theorem5.1 (F:1753–1797, printed pp.398–399). Trees at different gaps are therefore generally different. Agreement through n Cantor digits gives agreement of the first 6(n+1) stages, normalized at the attaching region (F:1822–1832). The solid-torus defining sequences are then placed at the corresponding radii and thickened coherently over Cantor cells (F:1883–1914).

The repository's root family compares `range(actualPoint T d w)` to `range(standardPoint T d w)`, with the SAME `Vertex T d` and its parent. Its end relation is defined by membership in every indexed tube (D:60–85). The ideal adapter compares those standard tubes to `pathMap(vertexPath T d w) '' stageT`, read through Parameters and the same rootCoface (A:80–95,123–130). These are three-dimensional root/end quotients. AR:18 and 104–108 explicitly identify the missing four-dimensional comparison.

The future **heightwise branch comparison** must therefore supply, for the ACTUAL S(Q) design, all of:

- a branch-dependent ideal P with the six-stage/cofinal word indexing, ancestry and same-index tube laws at each radius; local adapters must agree over shared Cantor prefixes;
- actual/ideal Wh class identification in four dimensions and the exact annular quotient diagram, with continuity in height, including gap endpoints;
- compatibility with the actual threaded disks, diagonal holes and their amalgamations, not merely an abstract end-class bijection;
- inner endpoint absorption into the central type III element, outer endpoint deletion in the retained open handle, and the same attaching/exterior marking throughout;
- a comparison of the full actual α decomposition quotient and the explicit ideal quotient, commuting with the relevant maps, together with sufficient source/relative control to transport recognition or approximation. A quotient homeomorphism alone does not automatically transport shrinkability.

This leaf also needs the original geometric zero-framed Casson/design comparison. No current root-family target supplies these heightwise data, and this packet does not invent an unspecified record asserting the desired whole-handle recognition. It fixes the ideal side of that comparison.

## 6. The actual consumer and the stopping boundary

At initial inspection T did not yet exist, so S:133–164 was used as directed. T became available during this run and was then read. Its exact consumer is now `RelativeOpenStandard P`: a CH-space-to-`OpenHandle Q` homeomorphism and the equation on the **whole prescribed collar**, T:44–80. `OpenPairStandard P` is the separate setwise pair statement. `CandidateMarkedStandard` fixes the attaching map only (C:79–83) and is still weaker than that collar equation.

The α/β route must identify a common whole-space quotient for the actual standard handle and actual retained Casson space, supply relative whole-space α and β homeomorphisms to it, and compose the β homeomorphism with the inverse α homeomorphism (T:74–84). It must preserve rescalings, zero-framed markings and the specific collar. It must not invert either original quotient map. The ideal target here supplies only the α model endpoint once proved and compared to that actual setup.

T:88–111 gives `chosenHandleOfRelative` and `modelCollarTransportTarget_holds` as elementary transports once a placement and `RelativeOpenStandard` are SUPPLIED. They do not produce that deep standardness input. Same-track return and the H5 action remain additional obligations (T:113–123). S:145–153 records the older weaker `ModelTowerStandard → HandleThrough` consumer; it is not a substitute for the new relative whole-space conclusion. The actual heightwise α comparison, actual β side, controlled reembedding, model/framing normalization and smooth Addendum-A provenance remain outside this packet.

STOP: source statements are compiled and hashed; sanity facts and the all-owned standard-axiom gate are compiled separately. Independent review must occur before any proof of the frozen recognition/reduction targets. No read of `lead_review_whole_model` and no write outside this new scope was used.
