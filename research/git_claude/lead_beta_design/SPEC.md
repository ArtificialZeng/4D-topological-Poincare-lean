# Actual β design, phase 1

Status: statements and plan only. `poincare_4d_topological` is INCOMPLETE.
Nothing here proves Freedman’s geometric β recognition or constructs its actual design.
All source references below are to numbered lines F in the supplied `freedman1982.txt`
(SHA256 `c193ad29becf7f8e5b9976b27db82086e5653db5fd7cf5ac55f31d8f0de875cf`).
“Compiled definition” means a well-typed statement, not a proved target.

## Source contract and two compactifications

1. **The initial Casson compactification.** For a signed, infinitely extendable tree T,
   the nested standard slices W_n have a limit whose connected components are indexed
   by End(T). Collapsing those components in the compact handle gives K_T; deleting
   its positive frontier gives the open Casson pair. The positive frontier retains
   the normal rim, including the corner rim, and the collapsed limiting components.
   These are p. 394–395, F:1579–1642; the controlled embedding and extension to ends
   are p. 396–397, F:1673–1720. This collapse is **not D(β)**.
2. **The compact design.** An associated dyadic tree S(T), labeled by finite ordered
   six-stage towers, is constructed using Theorem 5.1. The top all-two branch is T;
   the other branches are produced by reembedding. Agreement of labels yields the
   coherent frontiers, and a compact design Φ(S(T)) embeds in K_T, with its negative
   boundary and positive frontier mapped onto those of K_T. See p. 398–403,
   F:1736–1742, 1753–1821, 1862–1874, 1883–1917, 1950–1968.
   Thus T alone does not specify a literal geometric design without the extra choices
   of S(T), slices, embeddings, radial coordinates and disks. It specifies a family
   of allowable presentations. Choice independence would require a theorem;
   consumption can instead preserve the same S and disks throughout.
3. **Bare gaps.** In X = CH = K_T minus its positive frontier, the gaps are the
   closures **in X** of connected components of X minus g(Φ minus Fr⁺Φ). They
   include their frontier points on the embedded design; they are not just open
   components, cap-limit fibers, or ends. See p. 405, F:2022–2051.
4. **Augmentation.** The transported disjoint embedded flat disks kill the fundamental
   groups of the bare gaps. Except for the central hole on the α side, bare fibers
   have π₁ ≅ Z and cannot simply be declared shrinkable. Gaps⁺ are the connected
   components of the union of **closed bare gaps and transported disks**, not a
   separate collapse of each disk. See p. 406, F:2058–2078; p. 407, F:2121–2128;
   p. 409, F:2216–2230. Flatness is supplied only later in §8 (F:2077–2078).
   Disk boundaries lie in the middle-third-box frontiers (p. 406, F:2079–2085).
   The frozen relation uses connected components of the entire union; it does not
   replace components by finite incidence chains.
5. **D(β).** Collapse every gap⁺ to one point and leave every other point singleton.
   The whole quotient map β:X→Y is a proper map of pairs, a homeomorphism near
   the attaching region. There is a closed product collar W disjoint from the
   entire augmented support, and W is saturated. See p. 406, F:2069–2076;
   p. 412, F:2297–2306. Singleton fibers are included in the decomposition, as
   required by the definition p. 414, F:2374–2379. The relation on K in this package
   extends this X relation by singleton points on Fr⁺K. Its quotient is defined,
   but its Hausdorffness and its identification as the compact design quotient
   are **not asserted**. A gap compactness/closed-relation theorem is missing.
6. **The sphere compactification used for recognition.** Remove the attaching
   regions from X and Y and then take their one-point compactifications. Theorem
   2.1 identifies the source interior with ℝ⁴ (p. 381, F:1018–1027); Theorem 8.3 supplies this identification
   for the target interior. The result is a sphere map f:S⁴→S⁴. This one-point
   compactification is distinct from K_T and its potentially nonmanifold positive
   frontier (p. 412, F:2301–2309). We freeze the explicit relation on
   `OnePoint (X minus negative face)` as well, keeping infinity singleton. Continuity
   of the induced sphere map and its sphere identifications remain obligations.
7. **Recognition inputs.** Controlled §5 gaps and upper-diagonal disk supports make
   the augmented fibers countable null; S(β)⊆S(α), and the Cantor/Whitehead argument
   gives nowhere density. See p. 412–413, F:2310–2338. Countability does not imply
   nowhere density. The application uses the original countable-null version of
   Theorem 9.1 (p. 412, F:2286–2293). The printed theorem is the stronger tame-zero-
   dimensional singular-set version (p. 431–432, F:3095–3129).
8. **Relative recognition.** Apply the relative sphere theorem over the closed
   regular target set consisting of the compactified half-open attaching collar;
   fix infinity, remove it, and splice with β on W. See p. 413, F:2339–2349 and
   Corollary 7.1, p. 421, F:2681–2692. Noncompact ABH uses arbitrary positive
   continuous source majorants, not only constant errors (p. 413–414, F:2354–2374).
   This yields exactly the β approximation formula of `CommonQuotientTarget`.
   Extending from a smaller source collar to a prescribed larger one is not automatic.

## Existing Lean objects and the missing data

Paths: H = `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182`;
I = `/Users/zeng/Lean4D-worktrees/integration/research/parallel_codex`;
C3 = `/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex`.

| Datum | Existing declaration / source | Exact limit |
|---|---|---|
| Signed T; open candidate pair | `CoreCassonTarget.Tree`, `NoTerminalVertices`, `CandidateCassonSpace`, `attachingMap`, `StandardOpenHandle` in H/research/core_casson_target/CandidateTargets.lean | Raw/corrected zero-framing and marked geometric-model comparison remain open. A name “candidate” is not an actual CH certificate. |
| Standard slices, K, retained pair, attaching face (selected archived version below) | `PlacementContract.SBDefiningData`, `.K`, `.q`, `.positiveFrontier`, `.Retained`, `.closedAttaching`, `.openAttaching` in C3/lead_placement_contract/source/PlacementGeometry.lean | K/q/retained definition bodies are unchanged, but the prepared object uses the older ancestor records documented below. Existence is not proved. R1’s erroneous ambient-frontier placement fields are not used as inputs. |
| Geometric placement / correction | `PlacementContractR2.SourcePlacement` and `sourceTheorem51Target` in C3/lead_placement_contract_r2 | Read-only statement lane, not on this prepared import path; actual existence still open. This package makes no new copy. |
| Literal compact root regions | `CassonDesignRealization.ArbitraryTree.actualRegions`, `region_nested`, `rootOuter_not_mem_limit` in I/casson_design_realization/arbitrary_finite/ActualTreeRegions.lean | Compact whole cap images; nesting is inclusion, not the required Whitehead/strict/smooth design. Not β gaps. |
| Whole corrected block complement | `ArbitraryTree.InfiniteCorrected.homeomorph`, `homeomorph_root_outer` in InfiniteCorrectedBlockQuotient.lean, same directory | Complement of cap limit, retaining normal rims. Not an open retained CH or β quotient. |
| End decomposition | `CassonDecompositionEnds.Regions.setoid`, `endHomeomorph`, `extensionHomeomorph` in I/casson_decomposition_ends/{NestedDecomposition,QuotientEnds,ControlledQuotientExtension}.lean | Collapses branch fibers; does not construct D(β) or shrink its quotient map. |
| Diameter/end control | `CassonGeometricControl.ControlledRegions`, `exists_controlled_compactification` in I/casson_geometric_control/ActualTreeEnds.lean | Conditional shrinking-region geometry, not actual controlled gaps and upper-diagonal disks. |
| Associated S(T), compact Φ(S), marked embedding, disks | **Missing actual producer.** The phase-1 `BetaPresentation` is an explicit geometric input interface, not that producer. | No certified instance is claimed. |
| Relative flat-cell / star-like shrinking | `BingShrinking.nearHomeomorphismRel_of_countableNull_of_starLike`, `...of_flatTwoCells` in claude/research/git_claude/shrinking/NullStarLikeRel.lean; `StarLikeChart`, `IsFlatTwoCell` in StarLikeChart/FlatCellStar | Useful for α/disks; no proof that an unknown β gap is a star-like or flat-cell fiber. |
| Actual Theorem 9.1 tool | `CountableSphereShrinking.nearHomeomorphism_of_finite_largeFiberValues`, `exists_homeomorph_fixing_closed_of_finite_largeFiberValues` in I/countable_sphere_shrinking/CountableSphereShrinking.lean | Independently reviewed; no β application. This module itself is not on this prepared LEAN_PATH. The underlying `nearHomeomorphism_of_flat_singularValues` / `exists_homeomorph_approximating_flat_singularValues_fixing_closed` in `Poincare4D.AlternatingShrinking` / `RelativeSphereShrinking` are on the path. No environment repair is attempted. |
| Link 8 consumer | `CollarEndpoint.RelativeMajorantApproximation`, `CommonQuotientInput` in C3/lead_collar_endpoint/source/CommonQuotientTarget.lean | Requires metric SAME Y, exact prescribed full collar, quotient maps and relative approximations from BOTH sides. |

The ideal α theorem `idealTheorem81_holds` is accepted by the lead, but lives in a
separate overlay and is not imported. The parallel `lead_actual_alpha_design/SPEC.md`
was absent initially and appeared before our freeze; it was then read completely.
Its proposed `CantorTreeCode`, `pathDesignOf S`, `Phi_S`, `HandleAlphaQuotient` and
`designToAlpha` use the SAME selected S and theta; these cannot be imported across
the overlays here. Our third module therefore takes those types/maps as explicit
parameters and makes the actual embedding g an OUTPUT, with range equal to our
open design and the equation r(qβ(g(z)))=designToAlpha(z) for EVERY z in Phi_S.
It also requires g to match the normalized design collar pointwise. This is the
proposed meeting equation, not an implemented cross-overlay comparison. Its
protected ideal base collar starts at ratio 7/8; it does not justify an arbitrary
full prescribed collar. No ideal result is silently substituted for actual α or link 5.

## Frozen interface design

Namespace `Poincare4D.ActualBetaDesign`; at most three statement modules:

* `ActualBetaDecomposition`: `BetaPresentation D` specifies a closed embedded-design
  **image** in the existing K (containing its prescribed frontier and negative face),
  transported embedded flat disks lying in that image, and a nonempty-radius marked
  open attaching collar. Gaps and gap⁺ support are computed, never supplied as a
  relation. `betaSetoid` is a component-label kernel; points outside the support
  receive their own labels. `compactBetaSetoid` fixes Fr⁺K pointwise, and
  `sphereBetaSetoid` fixes infinity after deleting the negative face. The presentation
  includes no near-homeomorphism, properness, sphere identification, or conclusion
  field. Its closed subset is not yet certified as Φ(S(T)); this is explicit missing
  provenance, not a universal claim about arbitrary closed subsets.
* `ActualBetaRecognitionTarget`: given a presentation, a metric realization of its
  **quotient** (not a homeomorphism from X), and its quotient map, the per-instance
  `actualBetaRecognitionTarget` asks for properness and the EXACT existing
  `RelativeMajorantApproximation` on the entire supplied collar. A separate
  `betaSphereControlTarget` records the sphere-recognition inputs. No implication
  from arbitrary presentations to either proposition is asserted or proved.
* `ActualBetaCommonQuotientTarget`: a β-side identification with the supplied SAME
  tree-design Phi_S and Y(S,theta), including the whole-design representative
  equation and its marked collar, plus the direct β consumer
  obligation for a fixed `OpenCassonPlacement`. The identification is a homeomorphism
  of quotient spaces; it is not recognition X≃Y. The actual-alpha lane now proposes Y(S,theta), with existential choices
  under T and universal specialization for those same choices. Extracting a
  geometrically associated S(T) and constructing its realization are DESIGN-OPEN.
  No arbitrary type with a phantom T parameter is called a canonical quotient.

**Choice-independent tree description needed at link 5.** Choose an associated
S(T), construct A(S) and its heightwise Whitehead relation, then form Φ(S), attach
(the same) hole-killing disks and add one point for each unexplored gap⁺.
The map from Φ to this quotient, extended over those distinguished points, is the
abstract combinatorial design quotient. On the β side its fibers must be exactly
our computed gap⁺ components and singleton points. On the α side its fibers are
holes⁺, including the central four-cell. Constructing this whole topology and its
marked homeomorphism independently of choices remains open; the 3D end quotient
cannot supply it (p. 401–406, F:1873–1917, 1950–1968, 2046–2076).

Link 8 needs qβ on the SAME whole X used by P, a quotient-map certificate into the
SAME metric Y used by α, the full collar equation qα(x)=qβ(P.collar x), and
`RelativeMajorantApproximation qβ (range P.collar)`. Properness belongs to the
recognition theorem even though this elementary consumer does not store it.
Transport from the retained D-model to P.X and its normalized root/collar must be
explicit; it is not furnished by the bare candidate, an end homeomorphism, or by
geometric collar admissibility alone. Row 10 full-collar normalization remains a
separate obligation unless exact agreement is already supplied.

## Release boundary and explicit open bridges

The statement modules contain six elementary quotient/singleton sanity lemmas.
They contain no proof of any named unproved target and no instance of an actual
`BetaPresentation`. They do not prove that arbitrary input presentations are
Freedman designs. `betaSphereControlTarget` and the whole-space recognition target
are deliberately separate: the implication still needs the quotient/interior
one-point comparison, a properness proof, regular collar saturation, and a
relative decompactification/localization theorem that retains arbitrary positive
majorants. Uniform sphere approximation alone is not silently upgraded to that
noncompact formula. `PROOF_DAG.md` names these bridges.

The alpha SPEC snapshot read here has SHA256
`5c5e8fee7d62da62b654a19f343611ad513c242a596ffa9b732eda7f8982b22f`.
It is a concurrent phase-1 proposal, not a frozen imported supplier. No choice
independence theorem is required for consumption if both sides preserve the very
same S/theta; otherwise such a comparison theorem is missing.

Mathlib `IsProperMap` is the continuous/filter formulation. Its
`IsProperMap.isCompact_preimage` implication supplies Freedman’s compact-preimage
property; `isProperMap_iff_isClosedMap_and_compact_fibers` is a useful supplier
for the actual locally compact Hausdorff application. No properness is inferred
from the quotient-map certificate alone.

## Prepared dependency provenance — review before consumption

The import `PlacementGeometry` resolves to the prepared
`codex-4/research/git_codex/lead_section10_skeleton/objects/PlacementGeometry.olean`,
SHA256 `1c3d3b6975c2a47da8ade7cb7f637e12f4348258e3b8f3057f9fe0e84e5339a2`.
Its supplier inventory points to the source snapshot
`codex-3/research/git_codex/lead_placement_contract/build/PlacementGeometry-001.source.lean.txt`,
SHA256 `0ec8d8127187badc30ba158e5847fbf56ddcc830fa2380a21d35faf39d03ffa4`.
This was compared completely against current R1 source
(SHA256 `6c3536e314857e2057ffc3e93ab50b3aa007e75145e1d388d180c09ddfd1adbc`).
The K/q/limit/retained definitions themselves have no diff. The snapshot lacks
the later `BlockSpine.projection_edge`, `BlockSpine.negative_eq`, `EdgeFillSource`,
`edgeFillRel`, `EdgeFilled`, `ZeroFramingCalibration.edgeFill`, and `edge_outer_eq`.
Consequently the inherited `SBDefiningData` input is an OLDER, weaker ancestor
record, not the current R1 or R2 certified-framing contract. This packet uses no
claim supplied by those absent fields. Its targets are still unproved per-instance
obligations on the exact prepared type. Before any actual construction consumes
this freeze, the lead must prepare/review the stronger dependency and rebuild the
beta sources (or supply a separately reviewed comparison). No source, object,
environment or configuration outside this scope was repaired. This is a dependency
limitation of the provided environment, not a proof of the missing calibration.
