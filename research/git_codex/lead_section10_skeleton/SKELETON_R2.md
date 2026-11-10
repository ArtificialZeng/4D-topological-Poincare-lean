# Freedman §10 conditional skeleton, revision 2

**Original theorem INCOMPLETE. No geometric node or unconditional theorem is
proved.** R2 corrects the independently reviewed statements; the remaining
geometric supplier interfaces are DESIGN-OPEN. Every R1 file is preserved
byte-for-byte, including the historical (superseded) root reports. Current R2
reports are `revision2/REPORT.md` and `revision2/HANDOFF.md`.

Review read completely: `codex-3/research/git_codex/lead_review_skeleton/REVIEW.md`,
2026-11-11, especially “Findings by severity and concrete fixes” and design
package 2. R1 commit reported by the lead: `a43a6b24f`; no Git operation was
performed. The source anchors below use the supplied local Freedman text,
not the survey as mathematical evidence.

## Changes against R1

All names below are in `Poincare4D.Section10SkeletonR2`. New mathematical
modules end in `R2`; none replaces or redefines an R1 constant.

| Node | R2 statement / changes and reason | Remaining DESIGN-OPEN work |
|---|---|---|
| H1 | `H1TargetR2`. Retains `ImprovedEnds.raw` invariants and a chosen, parity-preserving proper subsequence with direct **closed-tail** control for both whole deformations and all three loop families. R1 directly controlled interior tails. | Protected progressive exchange traces, neatness/rounding, preservation by the actual exchanges. |
| H2 | `H2TargetR2`. Names the external `lead_triad_interface` supplier and retains the blueprint/Spec0–5 obligation. No new compact-triad interface is implemented here. | Supplied by scope **lead_triad_interface**: genuine compact triads, relative presentations and modifications of R, intrinsic faces, incidence and handle-to-homology comparisons. Spec0–5 diagram transcription still open. |
| H3 | `H3TargetR2`. Replaces R1 MiddleTowers completely; never extends it. D is paired with honest X ascenders **plus actual component types** of K_i⁺ and K_(i+1)⁻. The map is defined from finite signed intersections and nonsingularity means this map is bijective. M¹/M^(8/14)/M² are named; no arbitrary fourteen-death requirement. | Actual surgeries/push tracks, main-section geometry, orientation/sign interpretation, duals, negligibility, tower attachments/framing and mini-slabs. Separate `ExchangedBoundaryIdentificationTargetR2` remains OPEN. |
| H4 | `H4TargetR2`. Chooses a **Type-level** `ReturnedHandlesR2 T`, retaining each threaded chart and returned map, its destination and allowed support region. | Full framing/collars, controlled open-pair standardness/reembedding and same-track return supplied by **lead_threading_contract**. The R2 record is only an export port, not that contract. |
| H5 | `H5TargetR2 ... H` is indexed by THAT returned-handle record. Its `WhitneyActionR2 H` contains ambient W isotopies, intrinsic-boundary/physical-end protection, supports inside H's regions, concrete off-B equations and augmented geometric delta with standard transverse-point charts. | Compatibility of those formulas/extensions with the supplied returned charts, actual nonsingular tracks and relative handle traces. No Whitney trick is proved. |
| H6 | `H6TargetR2 ... I` is indexed by THAT action. Removed/added sets are **defined** as unions of images of the chosen B handle traces under I's endpoint maps. No arbitrary independent removed/added fields remain. | Actual collared exchange and topological presentations from lead_triad_interface; relative finite cancellation, shared-face transitions and complete terminating trajectories. |
| H7 | `H7TargetR2`, definitionally the reviewed faithful R1 compact-block-chart target. | H6→H7 remains open, including marked interval normalization across side/slab seams and itinerary changes. |
| H8 | `H8TargetR2`, unchanged unmarked same-W product; final conditional implication retained. | Product existence open. This is the specialized terminal input, **not** the fully relative general proper h-cobordism theorem extending a prescribed side product. |
| H9 | `H9TargetR2`, unchanged universe-polymorphic original conclusion; Own quantifiers unchanged. | Original theorem INCOMPLETE; no universal producer of H7/H8 exists in this packet. |

## 1. Augmented X pairing: exact indices and map

Freedman p.449, text lines3821–3843: push K_i⁺ and K_(i+1)⁻ into M_i¹;
the total A collection consists of honest X ascenders and the immersed K
components possessing main sections. Printed p.450, lines3855–3874 compares
this pairing with the exchanged six-dimensional chunk's boundary map.

`KFamilyR2` supplies actual subsets `plus i`, `minus i` of literal `W U`.
The index set is definitionally

```text
AIndexR2 Q K i = Fin Q.two ⊕
  (ConnectedComponents (K.plus i) ⊕ ConnectedComponents (K.minus (i+1)))
DIndex = Fin Q.three
```

Finiteness is supplied on those actual connected-component types; arbitrary
Fin counts are not used as replacements. Each component's domain is
`{x : K.plus i | ConnectedComponents.mk x = c}` (and similarly for minus).
The chosen main-section subset stays in that very domain. `XSystemR2`
retains the two continuous push maps and transports Q's honest ascending
and descending spheres through the literal inclusion of Q.middle into M¹.
Its A maps are derived from these maps, rather than fresh unrelated lists.
The origin of these K subsets in the actual B surgeries, and preservation of
components by the genuine nonsingular pushes, remain geometric obligations.

`SignedIntersectionsR2 F` retains finite intersection sets whose underlying
sets equal the intersections of those actual D/A images, selected main-section
preimages, and ±1 signs at the hits. Define

```text
entry(k,a) = sum of sign(k,a,p) over the retained hits(k,a)
intersectionMap(v)(a) = sum over k : Fin Q.three of entry(k,a) * v(k)
Nonsingular = Function.Bijective intersectionMap
```

The second equality is a compiled coordinate lemma. The raw ±1 signs do not
by themselves certify oriented local intersection signs; their geometric
interpretation remains part of `whitney_geometry`. We do not claim these
records or nonsingularity have been produced.

The actual D handle passes are separately retained: `passBasis`,
`passMatching`, their algebraic delta equation, and the chosen
`passedDescending` maps in M². The signed map above is computed **before**
these passes; the Whitney action moves the retained post-pass maps. Its
matching is the retained passMatching, not a newly chosen correspondence.
Actual realization of those maps/basis changes by handle passes remains in
`whitney_geometry`, as do geometric signs and group-ring comparisons. This
prevents asking an isotopy alone to perform the algebraic change of basis.

The target no longer contains an independently supplied equivalence
`(Fin Xthree → ℤ) ≃ₗ (Fin Xtwo → ℤ)`. It does not assert Xthree=Xtwo. Its
expected rank equality is with the **whole augmented A** collection.

The boundary comparison is a SEPARATE OPEN statement:
`SignedIntersectionsR2.ExchangedBoundaryIdentificationTargetR2 q C d a`
compares **C.boundary** after the supplied D/A handle-generator equivalences
with `q.intersectionMap`, coordinate by coordinate. Here C is the supplied
exchanged-chunk relative presentation (using the existing R1 `Relative23`
prototype as the export port, not implementing the new triad contract). Its
actual filtration/boundary provenance belongs to **lead_triad_interface**.
No arbitrary free map δ replaces C.boundary. No C, identifications, or
comparison theorem is fabricated here; the triad supplier must supply and
validate that actual boundary-map side. No theorem of that target is given.
Nonsingularity remains an unproved output node, whose eventual proof owes the
six-dimensional comparison/excision and actual handle passes.

## 2. Chosen data and nonvacuous action

`MiddleTowersR2` retains B towers in N¹ and their pushed copies in the actual
threading levels, with the same model-tree indices. It retains X towers in M².
`ChosenReturnR2` is a Type-level export of a chosen embedded handle chart,
its corrected-root attachment equation and image containment, and a chosen
embedded returned map into its original level. `ReturnedHandlesR2 T` chooses
these for every tower and retains the intended original level and extended
support regions. It deliberately does **not** implement or prove the full
framed threading/return contract: that belongs to **lead_threading_contract**.
That supplier must validate THESE chart/returned maps and regions.

The successive targets take actual witnesses, rather than only B/T:

```text
H4(T) outputs H : ReturnedHandlesR2 T
H5(H) outputs I : WhitneyActionR2 H
H6(I) outputs C : CancelledChunksR2 I
```

`WhitneyActionR2` contains actual ambient 5D extensions with both joint
continuities, fixed bottom/top and compact supports locally finite in W.
It fixes the intrinsic boundary obtained from the selected smooth four-piece's
charted structure, rather than an arbitrary boundary set in an isotopy record.
Their comparison to genuine neat embedded pieces still belongs to the triad
supplier. Its level-preservation equations and support inclusions are concrete.

The action equations are mandatory regardless of how pending relations are
interpreted. For B: the moved descending image misses each actual ascender.
For X: the honest A sphere is fixed, K_i⁺ is moved by the chosen B_i map,
K_(i+1)⁻ by the chosen B_(i+1) map, and the retained post-pass D by the chosen X_i map. Matching
indices meet in exactly one point with an explicit standard transverse chart
in M²; unmatched pairs are disjoint. The matching is with augmented A, not
X's honest ascenders alone. `return_action_compatibility` still owes the
geometric chart formulas, transport and collar extension about these same maps.

The old construction that put identity homeomorphisms and empty supports
into every raw action no longer discharges these fields for arbitrary sources.
The conditional lemmas `action_moves_B_intersectionR2` and
`action_moves_X_excessR2` say that every indicated initial B intersection,
and every excess X intersection with the actual already-moved A, must move
at the endpoint. **An already-clean configuration may legitimately use the
identity.** Adding unconditional nonidentity would wrongly strengthen the
geometry and exclude the no-op case; the repair is action equations, not an
artificial nontriviality axiom.

`WhitneyActionR2.movedTrace`, `.removed` and `.added` use the exact B endpoint
maps and T's selected handle traces. `CancelledChunksR2 I.exchange` uses those
definitions directly; C cannot choose independent exchange sets. Actual
identification of T's trace exports with relative handles, collar conventions
and cancellation remain open. There are no H5→H6 or H6→H7 theorems.

## 3. Closed tails and selected proper subsequence

Printed pp.440–442 require all-time deformation and all three loop controls
on the intended closed neighborhoods. R1 StepControl directly supplied these
outside closure(complement(tail)), hence on interior tails.

`ClosedTailControlR2 R A B` explicitly asserts both whole deformations send
**every point of closed B** into A and all three loop families in B have
nullhomotopies in A, with the original physical-end inclusions.
`closedTailControl_of_bufferR2 E a b` proves this from R1's E.control and
`a+2≤b`: nesting puts the entire closed tail b inside interior(tail(a+1)),
where E.control a applies, and the output lies inside tail a.

`BufferedControlsR2 E` stores the actual selected indices, strictness,
cofinality, index0=0, parity, a two-step buffer and the direct closed controls.
`bufferedControlsR2 E` supplies the explicit selection **3n** conditionally
on E. Factor2 would lose the alternating physical-end parity. The triple
selection preserves n mod2. This is only a buffering/reindexing lemma;
protected exchange traces and preservation under each actual exchange are
still required by `protected_exchanges`. It proves no improved ends exist.

## 4. Correct standardness description

The actual source read is
`/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/core_casson_target/CandidateTargets.lean`,
lines41–89. Its relevant definitions, quoted literally:

```lean
def retainedSet (T : Tree) : Set (InfiniteBranchingPlumbingTower.Limit T) :=
  (InfiniteBranchingPlumbingTower.Boundary.physicalBoundaryLimit T)ᶜ ∪
    range (rootOpenMark T)

abbrev CandidateCassonSpace (T : Tree) := retainedSet T

abbrev StandardOpenHandle (T : Tree) :=
  closedBall (0 : Plane) (outerRadius (rootKinks T)) × ball (0 : Plane) normalRadius

def CandidatePairStandard (T : Tree) : Prop :=
  ∃ h : CandidateCassonSpace T ≃ₜ StandardOpenHandle T,
    h '' range (attachingMap T) = range (standardAttachingMap T)

def candidate_cassonHandle_standard : Prop :=
  ∀ T : Tree, NoTerminalVertices T → CandidatePairStandard T
```

The ambient space is built from the raw limit, but this target is already a
**retained open pair with open normal disk**. R1's suggestion to repair an
open-versus-closed normal-disk issue in this candidate was stale.
`CandidateMarkedStandard` is a distinct stronger parameter-preserving target.
Remaining bridges: genuine zero-framed geometric Casson handles to this pair,
comparison with corrected models, controlled reembedding into the actual tower,
and relative marking/collar adjustment to the actual Whitney framing. These
are supplied by the deep row8/10 lanes and **lead_threading_contract**, not
proved or redundantly redesigned here. The separate finite
`ModelTowerStandard` consumer still needs its own marking audit.

## 5. Supplier boundaries and open implications

The external `PendingGeometryR2 R` has named fields
`lead_triad_interface` and `lead_threading_contract`. These are required
exports of OTHER sessions; we neither implement their contracts nor assert
their delivery. The other still-pending relations remain explicitly indexed
by E/B/T/H/I/C. Their permissive interpretations cannot remove the concrete
pairing index types, actual witness binders, action equations or moved traces.
They remain signatures, not certified semantics or production interpretations.

Open links: R→H1, H1→H2, H2→H3, geometry+deep standardness→H4,
H3+H4→H5, H5→H6, H6→H7. Each retains its chosen witnesses. H3→H4 is not
asserted. The separate augmented/exchanged boundary identification is OPEN.
No global P×I coordinate or compact target charts have been added to H6 inputs.

Retained proved links: H7→H8, OwnH7→OwnH8, OwnH8→H9, OwnH7→H9. Own aliases
retain the exact existing terminal quantifiers. H8 is the unmarked same-U
product adequate for this project's Poincaré terminal; it does **not** encode
the fully relative general Theorem10.3. Original theorem remains INCOMPLETE.
