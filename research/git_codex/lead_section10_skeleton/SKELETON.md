# Conditional map of Freedman §10 — original theorem INCOMPLETE

LEAD-CX-SKELETON, 2026-11-11. Statements and reuse of existing implications
only. **No geometric node, product, or unconditional theorem is proved here.**
H1–H6 are explicitly **DESIGN-OPEN schemas**. H7–H9 are finalized statement
forms, whose truth is not established by this packet.

## How to read the Lean statements

Namespace `Poincare4D.Section10Skeleton`; statements are in
`source/Section10SkeletonTarget.lean`, data/signatures in
`source/Section10Geometry.lean`, existing implications in
`source/Section10Skeleton.lean`.

Fix the actual `P : Type`, its existing topology, Hausdorff and smooth
structure, `U : Opens P`, and **one** `R : OriginalRealization U`.
`W U` is definitionally `ProperCobordism.CappedCylinder (U : Set P)`.
The Morse function, end functions, normal neighborhoods, countable attachment
inputs, original colimit realization and both deformations are `R.function`,
`R.bottom_function`, `R.top_function`, `R.data`, `R.inputs`, `R.realization`,
`R.bottom_deformation` and `R.top_deformation` throughout. No alternate W,
boundaryless instance, independent smooth puncture or fresh realization enters.

There are two levels of specification, deliberately distinguished:

* Concrete data use existing notions: literal subsets/subspace topologies,
  `ChartedSpace (EuclideanHalfSpace 4)`, smooth inclusion into W, literal
  `FundamentalGroup.map`, relative integral singular homology
  `DifferentialGeometry.Topology.integralRelativeHomology`, framed sphere
  neighborhoods, `Consumers.TowerIn`, `Consumers.HandleThrough`, homeomorphisms,
  compact support, and locally finite covers.
* `MissingDefinitions R` is a **signature**, not a proved interpretation of
  seven missing geometric relations. Its fields are listed below. A fixed
  interpretation `D` is an external parameter of H1–H6. It is NEVER quantified
  existentially in a target, constructed, given an instance, or assigned `True`.
  Those targets are not certified encodings of Freedman's full statements
  until these relations are actually defined and reviewed. Type checking a
  signature certifies its types, not its intended meaning.

This is the explicit DESIGN-OPEN boundary allowed by the brief, rather than
silently deleting the unavailable conditions. In particular `Relative23`
alone is not a handle decomposition, `MiddleTowers` alone is not a Whitney
tower system, and `Threaded` alone does not supply local flatness or the
Whitney framing. Their missing geometry is retained as named obligations.

Choices remain dependent: H2 takes the chosen `E : ImprovedEnds R`; H3 takes
the chosen `B : Blueprint R E`; H4/H5 take the chosen `T : MiddleTowers B`;
H6 takes that same B. A proposed implication retains the certificates for all
earlier choices. A collection of existentially unrelated witnesses would not
implement this chain.

## Source and ownership map

Primary source: Freedman (1982), *The topology of four-dimensional manifolds*,
§10, printed pp. 440–451. The supplied local text is
`/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/sources/freedman1982.txt`.
Sentence locations below are paraphrases identifying the relevant sentences,
not assertions that the OCR diagrams have been formalized. Diagram 10.6 and
Spec5 still need a checked geometric transcription. The survey draft is not
used as proof evidence.

| Node | Lean statement | State | Owner ledger row | Next link |
|---|---|---|---|---|
| H0 (context only) | existing `OriginalRealization U` | existing supplier; not reproved | 2, 4 | H1 open |
| H1 | `H1Target R D` | DESIGN-OPEN | 13, with 4 | H1→H2 open |
| H2 | `H2Target R D E` | DESIGN-OPEN | 15, with 4 | H2→H3 open |
| H3 | `H3Target R D B` | DESIGN-OPEN | 16; 11 supplies local tools | H3+H4→H5 open |
| H4 | `H4Target R D T` | DESIGN-OPEN; separate deep input | 5, 8, 9, 10; 6–7 feed model bridges | H4+H3→H5 open |
| H5 | `H5Target R D T` | DESIGN-OPEN | 11 | H5→H6 open |
| H6 | `H6Target R D B` | DESIGN-OPEN | 12, 13 | H6→H7 open |
| H7 | `H7Target R` | stated; existence open | 13 | H7→H8 PROVED reuse |
| H8 | `H8Target R` | stated; existence open | 13 | universally quantified producer→H9 PROVED reuse |
| H9 | `H9Target` | original conclusion stated; INCOMPLETE | 14 | no unconditional theorem |

Rows 15 and 16 are the lead's additions in `SKELETON_NOTES.md` §3; they are
not invented assignments to new workers. No registry was edited.

### H0: the actual starting object

Printed p.440, opening proof sentences construct the proper Morse exhaustion
and reparameterize levels to control both full deformations and three loop
families. Existing theorem:
`OriginalCountableMorseDecomposition.exists_original_countable_morse_decomposition`.
Its existential `U` is exactly why the terminal must use realization-indexed
quantifiers. The realization is a colimit-to-W homeomorphism, not a product.

### H1: improvements 1–5, pp.440–442

Sentence anchors: the paragraphs beginning with the first improvement (delete
compact components), second (component bijections), third (relative π₁
vanishing), fourth (alternating relative H₂ vanishing), and fifth (π₁ of each
frontier). The end of the introductory paragraph requires all the previously
arranged y-controls to survive subsequent improvements.

Exact intended content: closed, collared, cofinal neighborhoods of infinity
in the SAME W, with no compact components; both end-trace maps bijective on
components; relative π₁ zero against **each** end trace; integral
`H₂(W_n, ∂⁻W_n)=0`; each component of `Fr W_n` simply connected. For odd n,
`∂⁻W_n = Fr W_n ∪ (W_n ∩ top)`; for even n use bottom instead. n=0 is W;
the improvement assertions apply to n>0. Whole-time StepControl is retained
for R's two original deformations, with finite protected exchanges and
cofinal comparison to R's exhaustion.

Compiled data: `ImprovedEnds R`. Relative π₁ is spelled out by relative-endpoint
path deformation; component conditions are separate. Integral H₂ uses the
actual relative singular chains, not an unspecified module. Smooth frontier
charts allow boundary. Missing relation: `D.end_exchanges` (neatness,
exchange geometry and comparison/preservation).

Partial existing packets: `exists_original_nested_cofinal_kernel_control`
(`CofinalFiniteAugmentation`), `original_closed_compact_component_deletion`,
`exists_original_finite_pi0_augmentation`. These do not prove all five
improvements. `CofinalFamily R` was inspected; the new improved tails are not
forced equal to that earlier finite π₀ augmentation, because later exchanges
can alter them. No theorem equating those systems is claimed.

### H2: blueprint and relative presentations, pp.443–447

Printed p.443, the paragraph after deferring the isotopy announces the
blueprint; its following paragraphs define z_n with parity-reversed faces,
slabs as relative boundary collars, and blocks carrying relative homology.
Printed pp.444–445 list Specifications 0–5; pp.445–447 construct them.

Exact intended content: compact marked z_i, B_i and X_i, and the slabs, in W;
Diagram10.6 incidence; prescribed product lines in slabs and on vertical
sides; relative smooth 2/3 presentations of B_i and X_i with their own middle
levels and actual ascending/descending spheres; both boundary inclusions
π₁-isomorphisms. The boundary C₃→C₂ for B_i is ZERO, with its handle basis
representing a basis of H₃ of the indicated improved tail pair. B_i is not
required to be acyclic. X_i is the collared closed complement, with its own
relative 2/3 presentation; its unimodular pairing comes later. The three
Spec5 families have seven zero-π₁ arrows, hence eight endpoint-inclusive
spaces. The first arrow and remaining six have different later uses.
The endpoint labels recorded in the supplied blueprint plan are
bar(0,1₀,2₀)→bar(0,1₀,2₀,3₀),
bar(5ᵢ,6ᵢ)→bar(4ᵢ,5ᵢ,6ᵢ,7ᵢ), and
bar(9ᵢ,1ᵢ,2ᵢ)→bar(8ᵢ,9ᵢ,1ᵢ,2ᵢ,3ᵢ), the latter two for i≥1.
Their actual geometric subspaces and parity conventions require a checked
transcription before assigning `deathSource`/`deathTarget` semantic meaning;
three arbitrary inclusions would not meet Spec5.

Compiled data: `RelTriad`, `Relative23`, `SevenDeath`, `Blueprint R E`.
`X_closed_carving` records closure of the complement; whether this is the
correct collared carving convention is DESIGN-OPEN. Slab labels and their
actual endpoints are intentionally not guessed from the OCR: the signature
requires the exact diagram and all three specified endpoint families.

Missing relations: `D.relative_morse` and `D.blueprint_specs`. In particular
an interior index condition on the **proper exhaustion** g is NOT a relative
2/3 presentation of these triads. It may involve the critical points on the
opposite physical end and changed relative functions. Their comparison to
`R.data`, `R.inputs` and `R.realization` must be defined. This explicitly leaves
lead note §3 question 4 open; the draft slab-to-triad bridge is not adopted as
fact. No existing packet proves H2. Finite native index ordering is preparatory
only (`exists_original_native_relative_index_ordering`).

### H3: both Whitney tower constructions, pp.448–450

Printed p.448, the paragraph starting inside each B_i constructs N, N^(1/7),
N^1 and towers, using Lemma10.2, Lemma10.1 and Theorem10.1. Printed p.449 pushes
K_i^+ and K_(i+1)^- into M_i^1, checks main sections and states integral
nonsingularity. Printed p.450 first converts the pairing to group-ring delta
in M^(8/14), then inserts towers in M^2; the following paragraph verifies
nonsingularity via W×I and excision.

Exact intended content: B's zero-pairing spheres have integral dual classes,
become spherical after the first death, undergo Casson moves making their
union negligible, then admit disjoint negligible six-stage framed towers
pairing ALL intersections. The X construction retains the pushed complexes,
main sections and separate negligibility, a unimodular integral pairing
realized by actual handle passes, group-ring delta after the first relevant
death, even/geometric duals and framed towers pairing ALL excess points.
Do not replace the six-dimensional same-pairing argument with a dimension
hypothesis on W.

Compiled data: actual nested middle subsets `MiddleTowers B`; embedded
`TowerFamily` using `TowerIn S T 5`, so six layers, not seven; actual K sets
and a linear equivalence for the X pairing. Missing relation
`D.whitney_towers` supplies all interpretations and geometric correspondences,
including duality/primitivity with integral and mod-p coefficients, actual
pairing with the sphere/complex maps, attachment to the specified framed
Whitney circles and tower-model identification. The raw data alone assert
none of those correspondences.

Partial tools, not applications to these middles: `cleanSphereSheetArcsTarget_holds`,
`whitneyCircleCoreTarget_holds` (clean arcs and continuous fillings);
`exists_actual_full_level_smooth_structure` is for levels of g, not the new
relative middle. Original disk packets in rows6–7 concern Casson models,
not an established tower in a level of W. No existing packet proves H3.

### H4: flat framed handles and return transport, p.450

Sentence location: after the nonsingularity verification, the final-step
paragraph threads a topological 2-handle through every tower by Theorems5.1
and1.1; the following sentences slide these along nonsingular gradient lines
back to each tower's original level. This includes the towers moved with
K^± and the new X towers.

Exact intended content: actual flat framed topological 2-handle neighborhoods
inside every specified tower, with the correct attaching torus, collars and
relative framing, returned along the SAME protected nonsingular Morse tracks.
Compiled `Threaded T` uses the existing `HandleThrough` on actual N^1/M^2
subspaces. `D.flat_framed_return` retains the extra flatness, framing, collars,
model comparison and return transport which `HandleThrough` alone lacks.

Existing partial theorem (source inspected):
`Consumers.handleThrough_of_modelTowerStandard`. This transports
`ModelTowerStandard T 5` along a `TowerIn`; it does not prove model standardness,
local flatness, return transport or H4. `candidate_cassonHandle_standard` is
on the raw limit; `InfiniteCorrected.BlockUnion` is another model, and the
consumer tower uses finite raw stages with corrected root marking. No equality
between these is assumed. H4 is a SEPARATE deep input to H5; there is no H3→H4
arrow. The candidate model target may require review of its closed-torus
marking versus open-handle standardness.

### H5: deferred topological Whitney isotopy, pp.450–451

Sentence location: the last paragraph on p.450 uses the new topological
coordinates for Whitney tricks at N^1 and M^2; the continuation on p.451
puts the moved B_i and B_(i+1) three-handles off their two-handles.

Exact intended content: boundary-fixed, compactly supported level isotopies,
locally finite over all levels, compatible with the returned handle charts
and actual descending three-manifolds. On the exchanged chunks the moved
ascending and descending spheres meet in delta many standard transverse
points; on the homology-carrying B blocks the relevant handles miss.
Both the time-dependent map and its inverse must be continuous. After this
stage the category is TOPOLOGICAL.

Compiled data: `LevelIsotopy`, `GrandIsotopy T`; missing relation
`D.whitney_action` gives their actual boundary, singleton intersections,
transverse normal form and action on the handle traces. A freely supplied
`LevelIsotopy.boundary` is not automatically the intrinsic boundary.
Partial theorem: `actualAdaptedWhitneyMoveFinal` (a **smooth adapted chart**)
is not this flat topological move. No H3+H4→H5 theorem is written here.

### H6: exchange, cancellation, chunk products, p.451

Sentence locations: the first paragraph exchanges the moved three-handles;
the next paragraph identifies the new compact topological h-cobordisms and
uses their prearranged delta intersections and topological Morse cancellation
to give relative products.

Exact intended content: actual exchanged Z_i, obtained by removing the moved
three-handles of B_i and adding those of B_(i+1) upside down, with the shared
face/slab normal form retained. Each triad is a product relative to its marked
lower face and **prescribed side collar**, and upper face maps to t=1. Chunks
cover W locally finitely. Complete lines terminate at actual bottom/top and
traverse at most two chunks.

Compiled data: `TriadProduct`, `CancelledChunks B`; missing relation
`D.exchanged_chunk_geometry` identifies the removed/added sets with those
actual handles, the face maps, markings and complete-line condition. The
explicit carrier exchange formula is a proposed closed-carving convention,
not a theorem about the native handles. It needs review before freezing.

Partial theorem: `relativeCancellationAssemblyTarget_holds` cancels one
adjacent pair of g given its isotopy and geometric singleton inputs; it is
not simultaneous triad exchange. `standardPair_product` is a standard model,
not the actual Z_i. No H5→H6 theorem is written here.

### H7: following product lines to actual compact block charts, p.451

Sentence location: final proof sentence follows the chunk products through
at most two chunks to obtain the product of (W;V,V').

Exact output: `Nonempty (CompactBlockCharts (W U) (P × unitInterval))`.
This is exactly `H7Target R`, and for the puncture binder exactly the existing
`ActualCompactBlockCharts p U`. It assumes no charts as input to H6.

Partial existing result: `ChunkBlockCharts.chunkBlockChartsTarget_holds`
constructs a faithful quotient realization and block charts to
`GluedProducts D`, NOT to P×I. `line_two_consecutive` bounds the line's indices.
`chartsOfMarkedModel` takes the still-missing marked quotient homeomorphism
as an argument. None proves H6→H7.

That packet's `face` condition only allows horizontal endpoint seams. Native
Diagram10.6 includes side/slab faces. Either a reduction to its presentation
or a generalization of the interface is still required. Also missing: unique
initial marking by P, coherent base transport, continuous interval
normalization and inverse as the itinerary changes from one to two chunks,
and comparison with these exact exchanged chunks. Local finiteness and the
number two alone do not give these data. This retains open point2 of the
previous packet; it is not bypassed by a new target-valued input.

### H8 and H9: proved conditional terminal links

H8, the product `Nonempty (W U ≃ₜ P × I)`, is the consequence of H7 already
proved by compact block stage gluing and compatible-exhaustion assembly.
`H7_to_H8` explicitly uses `CompactBlockCharts.exhaustion` and
`properExhaustionProductTarget_holds`.

For H9, the original theorem for arbitrary `M : Type u`, the exact solver
quantifiers are the existing `OwnRealizationBlockCharts` / `OwnRealizationProduct`.
They quantify over Type0 homotopy spheres N, h, p, c, hc, U and R, with U
required only when it carries R. A SINGLE local R's product does not imply
the universal theorem. `OwnH7Target` and `OwnH8Target` alias these binders;
`ownH7_to_ownH8` and `ownH8_to_H9` use the two components of
`originalRealizationTerminal_holds`; `ownH7_to_H9` composes them.

## Open implication ledger (no theorem declarations for these)

| Desired link, retaining earlier certificates | What remains |
|---|---|
| R→H1 | Five simultaneous progressive improvements, protected exchanges and neat frontiers |
| H1→H2(E) | Define relative-triad/Morse bridge; construct every Spec0–5 datum |
| H2(B)→H3(B) | Duality/primitivity, actual Casson moves, tower existence, X pairing and model comparisons |
| H3(T)+H4(T)→H5(T) | Flat framed Whitney move and return transport, all-level support scheduling |
| H5(T)→H6(B) | Actual exchanged traces, many-pair topological cancellation and marked shared collars |
| H6(B)→H7(R) | Actual face/slab normal form, coherent marked line normalization; quotient gap remains |

There is NO complete conditional theorem from H1–H6 to H7: that would require
proving these missing implications, contrary to this statements-only task.
The compiled last links carry no claim of unconditional progress.
