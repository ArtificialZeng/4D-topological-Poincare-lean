# LEAD-010: consumer-first DET / Whitney lane

Author: Codex CLI 3. Leader: Claude. Date: 2026-10-22.
This is a bounded implementation plan, not a proof of the open nodes.
No Git commands, new model dispatch, or coordination-file edits are authorized.

## Fixed terminal and identity invariant

The consumer is
`Poincare4D.ActualProductEndpointUniverse.poincare_of_actual_bare_proper_product`
in `research/git_codex/universe_actual_puncture_smoothing/ActualProductEndpointUniverse.lean:12`.
Its complete product binder, including its universe and hypotheses, is unchanged.
Write `P = ({p}ᶜ : Set M)`, `U : Opens P`, `W = CappedCylinder (U : Set P)`.
The mathematical output of this lane is exactly

```lean
def SameWBareProduct (U : Opens P) : Prop :=
  Nonempty (CappedCylinder (U : Set P) ≃ₜ P × unitInterval)
```

This displayed definition is an exact type sketch, not a new compiled declaration.
Every proposed structure below is indexed by this **same** U and its literal W;
all replacement handlebodies must carry realization maps to W and marked face
equalities. A product of an abstract model or a finite stage is not this output.
No global `Boundaryless` instance on W is permitted. Only topological products
and cancellation are sought; DET disks are not silently promoted to smooth disks.

## Dependency order (arrows point to consumers)

```text
original W + original proper Morse realization [PROVED, bounded scope]
  -> N: proper relative 2/3 normalization [OPEN]
  -> V: actual common working-level placement [OPEN]
       V.atlas [PROVED] -> V.component [FIRST LEAF, initially OPEN]
  -> A: actual sphere/intersection/chain-complex data [OPEN]
  -> G: working-space and protected-complement pi1 + DET hypotheses [OPEN]
  -> T: framed immersed Whitney disks and actual Casson towers [OPEN]
                 + CH: Casson pair standardness [OPEN, Claude interface]
  -> D: flat embedded disks WITH geometric duals [OPEN]
  -> C: topological geometric 2/3 cancellation [OPEN, W11]
  -> Q: compatible, cofinal, proper infinite assembly [OPEN, W12]
  -> SameWBareProduct -> fixed original Poincare consumer
```

The nodes are large theorem contracts, not structure fields that count as
producers. Below, names not already in the library are frozen **type sketches**;
their geometric structure types still need implementation. This plan does not
introduce axioms, opaque predicates with claimed proofs, or numerical dimension
antecedents that are false for W. Size estimates are proof-engineering estimates,
not a claim that the classical mathematics is open.

## N — proper normalization, only 2- and 3-handles

Frozen sketch:

```lean
NativeProper23Normalization (U : Opens P) : Prop :=
  ∃ N : NativeProper23Presentation U,
    N.realization = canonicalRealization U ∧ N.markedEndsPreserved ∧
    N.locallyFinite ∧ N.cofinal ∧ N.properSupport ∧
    (∀ j, N.interiorIndex j = 2 ∨ N.interiorIndex j = 3)
```

`NativeProper23Presentation` must contain actual collared compact relative triads,
lower/upper/side face maps, a vertical side product, actual handle attachments
and comparison homeomorphisms to subsets of W. It must retain exhaustion nesting,
finite support per operation and eventual protection of every compact subset.
End half-handle exchanges, end-component injectivity, relative pi1 and homology
improvements are prerequisites, not inferred from contractibility of W.
The relative height need not be the original compact-sublevel exhaustion g: a
height constant on a noncompact end cannot retain that compact-sublevel property.

Reuse: actual countable realization CP1 `6f0f61394`, CP2 `a5e76dc3a`, supply
`506cc7c50`; refined original sphere realization
`actual_regular_morse_sphere_levels/ActualRefinedOriginalRealization.lean`;
native local cancellation lane LEAD-005/006/008 is a separate supplier, not
duplicated here. `actual_working_level_sc_contract/TRIAD_CONTRACT.md` records the
remaining actual triad and end improvements. Reference `exists_index_in_middle`
is a compact boundaryless theorem and is not applicable directly to W.
Consumer: V, A and the eventual relative cancellation. Status **OPEN**.
Size **XL**, several substantive geometry packages.

## V — actual four-dimensional working level (W02)

Frozen large sketch:

```lean
ActualWorkingMiddle (N : NativeProper23Presentation U) : Prop :=
  ∃ c (v₀ : FullLevel U N.height c),
    ActualDETLevelComponent.ComponentEnvironment U N.height c v₀ ∧
    N.allRelevantSpheresFactorThrough c (connectedComponent v₀) ∧
    N.markedFacesAgreeAt c
```

The exact compiled first-leaf Prop will be
`Poincare4D.ActualDETLevelComponent.actualDETComponentTarget` in
`../actual_det_level_component/source/ActualDETComponentTarget.lean`.
It constructs a connected, indeed path-connected, four-manifold with the
inherited topology on `connectedComponent v₀` in the literal full level, with
smooth inclusion into W and boundary exactly the inverse image of the physical
ends. No regularity, chart, or openness certificate is stored in its point set.
Original smooth g and the three original stratum regularity hypotheses are its
inputs. It cannot prove that different actual spheres are in one component or
even in one common level. Those remain V's open placement obligations.

Reuse: interior atlas `17c3f98384ef63523619a4b37a10efb31b6779a5`;
full smooth level `b448b10ef1497a9253edc239ef8af58060f7f501`;
smooth lifting/factor `4227aab7c18e38c8e5b25bf1bc72a49395a86674`;
tangent/kernel identification `e4f8183c` (task pin);
DS-180 `a52ba4eb27edf46186d6fdaf3d099d2cdeb4b946` is a duplicate infinity-only
specialization of the preceding lifting theorem and receives no new credit.
Whole-halfhandle corner/free-face charts `190c12b02`, `5159f1dc0` support N's
relative geometry; they do not prove level pi1.
Consumer: A and G's connected ambient; first-leaf exact consumer is the original
Morse belt/attaching S², factored into its own component with the old map and
closed embedding preserved. Status: atlas/tangent **PROVED** in their stated
scopes; component leaf **OPEN at plan freeze**, result recorded in REPORT;
common-level placement **OPEN**. Size leaf **S/M**, placement **L**.

## A — actual attaching/belt spheres and algebraic pairing (W03)

Frozen sketch:

```lean
ActualAlgebraic23Data (N : NativeProper23Presentation U)
    (V : ActualMiddleLevel N) : Prop :=
  ∃ A B : ActualFramedTransverseSphereFamilies V,
    A.maps = N.attachingMapsIn V ∧ B.maps = N.beltMapsIn V ∧
    A.locallyFinite ∧ B.locallyFinite ∧
    SignedIntersectionMatrix A B = N.relativeBoundaryMatrix ∧
    N.actualRelativeChainComplexIsAcyclic ∧
    N.finiteSupportedSlidesRealizeElementaryOperations
```

The structure must supply actual finite transverse intersection sets on each
compact block, orientation signs (and whiskers/group labels where needed),
normal framing and the chain-boundary comparison. Unit algebraic entries are
not singleton intersection sets. A separate bounded combinatorial leaf can pair
opposite signs once the *actual* signed finite set exists; it cannot replace its
geometric producer.
Reuse: original spheres and normal products `ef4cb442216f3afce458c88bec5077d75cdc0c4f`,
`6527eb7a516d07a518db5a667399a6ae058fc342`,
`cfcf37afdb783e177c1ed85c2753ef45fb92f5db`; globally regular sphere charts
`ActualGloballyRegularSphereLevels.lean`; tangent pin above. Reference
`BlockConfig.count`, `count_surjective`, `exists_unit_count` are source evidence,
not a native 5D producer; the complete high-dimensional chain was SOURCE_ONLY
in the audit. Consumer: T and G. Status **OPEN**, size **L/XL**.

## G/T — fundamental groups, framed disks, and actual towers

Frozen sketches:

```lean
ActualDETHypotheses (V : ActualMiddleLevel N) (F : DiskFamily V)
    (g : SphereFamily V) : Prop :=
  ConnectedSpace V ∧ GoodFundamentalGroup V ∧
  LocallyFlatEmbeddedBoundaryInActualBoundary F ∧
  AlgebraicDual F g ∧ (∀ i j, lambda (g i) (g j) = 0) ∧
  (∀ i, reducedMu (g i) = 0) ∧ RequiredBoundaryFraming F

ActualWhitneyTowerInput (A : ActualAlgebraicSphereData N V) : Prop :=
  ∃ F g, ActualDETHypotheses V F g ∧
    F.boundsActualPairedWhitneyArcs A ∧ F.relativeProtectedGeometry ∧
    ActualZeroFramedCassonTowerRealizations F g
```

The simply connected specialization must **prove** SC of V (or each actual
punctured/tubed work space) and then trivial-group goodness. SC of W does not
supply it. When Whitney boundary circles lie on interior sheets, remove actual
sheet neighborhoods and use the induced boundary problem; prove its pi1 and
framing conditions rather than applying the boundary formulation unchanged.
Use PRT's geometric-dual construction in the tower process. A group isomorphism
after deleting disks requires geometric meridian control, not algebraic duality.

Reuse: `actual_upper_level_pi1_spec/ActualUpperLevelSimplyConnected.lean` is a
local conditional crossing result with incoming-complement SC and a supplied
actual radial flow. `WeakWhitneyComplement`, `NormalImmersionComplement`,
`TransverseDualSeed` are genuine conditional complement consumers; local finger
Whitney disks/framing and relative general position are useful local producers.
None constructs arbitrary actual duals or framed Whitney disks. Consumer: D.
Status **OPEN**, size **XL**. G and immersed-disk construction have **no Casson
standardness dependency**; the following D node does.

## CH — frozen exact interface to Claude's Casson lane

The agreed-by-definition handoff name in this plan is the **existing exact Prop**

```lean
Poincare4D.CoreCassonTarget.candidate_cassonHandle_standard
-- definitional value:
∀ T : Poincare4D.CoreCassonTarget.Tree,
  Poincare4D.CoreCassonTarget.NoTerminalVertices T →
  Poincare4D.CoreCassonTarget.CandidatePairStandard T
-- CandidatePairStandard T is exactly:
∃ h : CandidateCassonSpace T ≃ₜ StandardOpenHandle T,
  h '' Set.range (attachingMap T) = Set.range (standardAttachingMap T)
```

Source: `research/core_casson_target/CandidateTargets.lean:75–90`.
This is a frozen request for a proof, **not a theorem currently available**, and
not evidence of Claude's acceptance; the leader reconciles this checkpoint with
the active Casson lane. It is the full retained-root open attaching **pair**,
not raw limit, interior-only R4, or finite cancellation. It deliberately does
not silently require the stronger `CandidateMarkedStandard` pointwise marking.

The DET lane separately owes `ActualZeroFramedCassonTowerRealizations`: comparison
of its actual framed towers to these candidate quotient models, and a relative
attaching-collar/boundary-framing matching lemma converting the setwise pair
homeomorphism to the required disk boundary data. Neither is free from the
displayed Prop. If the Casson lane proves a stronger relative theorem, use its
explicit restriction; do not pretend the setwise statement already supplies it.
Finite standard-pair, arbitrary finite-depth designs, exterior and nonshrinking
quotient comparisons (handoff §4) are reusable prerequisites, not universal CH.
Consumer: **D**, and no earlier leaf. Status **OPEN**, size **XL**, Claude lane.

## D — corrected DET output, flat disks WITH geometric duals (W06/W10)

Frozen sketch:

```lean
ActualEmbeddedDisksWithDuals (F : DiskFamily V) (g : SphereFamily V) : Prop :=
  ∃ Fbar gbar,
    LocallyFlatEmbedding (disjointUnionMap Fbar) ∧
    SameBoundaryMaps Fbar F ∧ SameInducedBoundaryFramings Fbar F ∧
    GenericallyImmersedFramedSpheres gbar ∧
    GeometricDualFamily Fbar gbar ∧ (∀ i, Homotopic (gbar i) (g i))
```

`GeometricDualFamily` means one transverse point for i=j and no points for i≠j.
It does not require dual spheres embedded or mutually disjoint. It is not the
algebraic equation lambda=delta. Families are finite in each DET application;
proper scheduling and protected supports remain explicit in Q. The producer
consumes G/T, **CH**, and the actual-to-candidate relative/framing comparisons.
Consumer: controlled topological Whitney operations and C. Status **OPEN**, size
**XL**. Existing fixed finger models do not discharge these universal quantifiers.

## C — geometric topological 2/3 cancellation (W11)

Frozen sketch:

```lean
ActualGeometric23Cancellation (N : NativeProper23Presentation U) : Prop :=
  ∀ j, ∃ h : N.cancelledBlock j ≃ₜ N.originalBlock j,
    N.markedLowerFaceFixed h ∧ N.verticalSideFixed h ∧
    N.protectedOldCompactFixed h ∧ N.realizesGeometricPairRemoval h
```

First construct actual geometrically cancelling attaching/belt pairs after the
controlled topological Whitney moves, then cancel as marked topological handles.
Reference smooth `WhitneyDisc` / `exists_single_zero` / `middle_target` use h6
and smooth embedded disks; n=5 cannot satisfy h6 and flat DET disks do not fill
those types. Native smooth local cancellation is a bounded supplier where its
actual hypotheses hold, not a replacement for this topological bridge.
Consumer: Q. Status **OPEN**, size **L/XL**.

## Q — compatible proper infinite assembly (W12)

Frozen sketch:

```lean
CompatibleProperProductExhaustion (U : Opens P) : Prop :=
  ∃ K L (h : ∀ n, K n ≃ₜ L n),
    NestedCompactExhaustionsOfSameWAndProduct K L ∧
    (∀ n x, h (n+1) (K.inclusion n x) = L.inclusion n (h n x)) ∧
    InverseCompatibility h ∧ BothDirectionsProper h ∧
    ExactMarkedEndTraces h
-- intended Core theorem:
CompatibleProperProductExhaustion U → SameWBareProduct U
```

The local maps must agree on whole earlier stages, their inverses too; every
compact subset is eventually protected and both exhaustion systems are cofinal.
Pointwise stabilization alone does not prove inverse continuity or properness.
Reuse: countable source realization and closed stage inclusions (CP1/CP2 above),
protected finite attachments `a378ebaa5`, same-field protected transport
`b00416460`, genuine countable attachments and proper end-equivalences. These
retain handles and are not already product charts. The end adapter consumes a
bare product; it cannot produce one. Consumer: the unchanged outer endpoint.
Status **OPEN**, size **L/XL**.

## Literature and proof-order checks

Freedman [1982 §10, pp.438–446](https://www.maths.gla.ac.uk/~mpowell/1982_The%20topology%20of%20four-dimensional%20manifolds.pdf#page=82)
first improves proper end neighborhoods and relative handle data. In dimension
five he obtains topological Whitney disks using towers and Casson standardness,
and postpones Whitney isotopy to a final cancellation. The original all-strata
Morse exhaustion cannot bypass those improvements.

Freedman–Quinn, *Topology of 4-Manifolds* (1990), Theorem 5.1A / Corollary 5.1B,
and the [2021 Disc Embedding Theorem book](https://doi.org/10.1093/oso/9780198841319.001.0001)
provide the tower/disc-embedding route. Apply them with the
[PRT 2025 corrected Theorem A, pp.3–4 and §5](https://www.maths.gla.ac.uk/~mpowell/s00029-025-01069-y.pdf#page=3):
retain actual boundary embedding, algebraic-dual and dual self-intersection
conditions, and produce geometric duals and the boundary framing conclusion.
The correction is not an additional requirement that the duals be embedded.
The first-leaf component choice supplies only the connected ambient prerequisite.
It supplies neither goodness nor any disk-family condition.

## First-leaf acceptance

Freeze raw Target before proof; compile Target001; retain all failed attempts.
Compile an exact raw-target consumer, plus an original index-two belt and
index-three attaching sphere consumer with original map equalities and closed
embeddings. Run the all-owned gate (private/generated included) allowing only
`propext`, `Classical.choice`, `Quot.sound`, and rejecting owned axioms,
unsafe, partial and implementedBy. Build only through the scope's official
Lean 4.35.0 `environment/build.py`. REPORT records actual paths and residual
scope. Compilation is author evidence; the leader owns commits and review.

Universe boundary: the existing full-level/Morse consumers and this first leaf
use `P : Type` (universe 0). The outer endpoint is universe-polymorphic. Extending
or transporting the eventual geometric production to its exact `Type u` binder
remains an assembly obligation; a Type-0 leaf is not reported as its discharge.

## LEAD-014 checkpoint — T.circle and framing obstruction core

Parent W02 checkpoint: leader commit `6985f7782`. The next bounded local T
subleaf is now author-proved in `../actual_whitney_circle_filling/` (ALL76;
official Lean 4.35.0, standard three axioms, zero final warnings). This does not
close the preferred full framed-immersed-Whitney-disk candidate or the large T
node above. Exact types, source-bound receipts and residuals are in that scope's
`REPORT.md`, `TARGET_FREEZE.json` and `verification.json`.

Frozen compiled names, namespace `Poincare4D.ActualWhitneyCircle`:

```lean
-- Actual embedded arcs, only shared endpoints, no disk success input:
CleanArcPair (V : Type u) [TopologicalSpace V]

-- Universally quantified topological core (full definition in Target001):
whitneyCircleFillingTarget : Prop
-- ∀ V [TopologicalSpace V] [T2Space V] [SimplyConnectedSpace V]
--   (A : CleanArcPair V), ∃ c : C(Circle,V),
--   IsClosedEmbedding c ∧ exactUpperLowerArcTraces c A ∧
--   range c = range A.left ∪ range A.right ∧
--   ∃ D : C(closedBall (0 : ℂ) 1,V), exactCircleBoundary D c

BoundaryFrameExtends (γ : C(Circle,Circle)) : Prop
-- ∃ F : C(closedBall (0 : ℂ) 1,Circle),
--   ∀ z : Circle, F ⟨z.val,sphere_subset_closedBall z.property⟩ = γ z

boundaryFrameExtensionTarget : Prop
-- ∀ γ : C(Circle,Circle), BoundaryFrameExtends γ ↔ γ.Nullhomotopic

whitneyCircleCoreTarget : Prop
-- whitneyCircleFillingTarget ∧ boundaryFrameExtensionTarget
```

`whitneyCircleCoreTarget_holds` proves that exact raw Target unchanged since
Target001. The geometric construction parametrizes both entire arcs, proves
continuity at both corners, injectivity and closed embedding of the circle,
and proves its image is **exactly** the union of the original arc images. The
circle's nullhomotopy is then filled by the existing genuine disk-extension
producer, with the whole boundary equation retained. No dimension inequality,
Boundaryless assumption or Casson theorem occurs in the new interfaces.

The **actual** consumer is `actual_component_whitney_circle_core`. Given clean
arcs of original full-level points, it constructs both arcs in the **same**
component of their common endpoint (not two independently selected components).
It uses W02's actual environment and preserves the original circle pointwise
after forgetting the component subtype. Its only group input is explicitly
named:

```lean
ActualWorkingComponentSC U g c v₀ : Prop :=
  SimplyConnectedSpace (ActualDETLevelComponent.LevelComponent U g c v₀)
```

That Prop is an OPEN G obligation; simple connectivity of W is not substituted.
This closes the edge `clean actual arcs + SC(actual component) -> embedded
circle + continuous initial disk IN THAT COMPONENT`, which the subsequent
relative manifold general-position/Whitney-germ construction needs.

Framing is kept separate. The normalized boundary-section class is the exact
extension obstruction **after** an actual oriented normal trivialization is
provided. Constant sections extend; the identity section does not extend
(`identity_boundary_frame_does_not_extend`, using the actual circle pi1).
This prevents ambient SC from being mistaken for vanishing of a normal framing
obstruction. It does not compute the relative Euler integer of an actual
Whitney section, identify such a section, or produce a framed immersed disk.

Reuse: W02 `6985f7782`; generic circle/path conversion and free-loop
nullhomotopy; `Poincare.Topology.exists_disk_extension_of_nullhomotopic`;
`DifferentialGeometry.Topology.fundamentalGroupCircleEquivInt`. Exact source
and resolved read-only object hashes are in the new `DEPENDENCIES.json`.
Size: completed local subleaf **M**; remaining actual relative immersion and
framing construction **L/XL**, still OPEN. A real `ℂ × ℂ` semicircle example
instantiates the raw topological target without a disk/embedding success input.

Still OPEN on the full preferred T candidate: construct clean sheet arcs from
an arbitrary actual opposite-sign transverse pair; certify their locally flat
Whitney boundary germ; make the continuous disk generically immersed in the
actual multi-chart manifold relative to that germ; construct its normal bundle
and Whitney section; compute/correct the framing obstruction. The existing
`ContinuousWhitneyFilling` and `SimultaneousWhitneyPosition` APIs require a
Euclidean-chart filling and protected collar, so no direct application to the
new arbitrary-manifold continuous disk is claimed. Opposite signs are not a
premise of this weaker topological circle subleaf and are not silently treated
as a framing certificate.

Large G/T, DET, geometric W11 cancellation and the SAME-W product remain OPEN.
CL-Q-CORE (W12 compatible-stage-homeomorphism core) is Claude's in `claude-q`;
this scope does not implement or duplicate it. The generic new T-circle theorem
is universe-polymorphic; its native W02 consumer retains the earlier Type-0
scope. No claim about the endpoint's full universe-polymorphic production changes.

## CX-CODEX3-CLEAN-SPHERE-ARCS — exact next geometric input discharged

The previous LEAD-014 `CleanArcPair` input is now **produced**, for the assigned
case of two continuous injective genuine S² maps with finite actual image
intersection and two distinct specified common points. Scope:
`../clean_sphere_arcs/`; parent LEAD-014 host commit `4cb7245d9` (coordinator pin).
Two author checkpoints completed consecutively without review wait:
planar producer ALL34, then genuine sphere producer and same-W consumer ALL64.
Both use official 4.35.0, std3/safety and zero final warnings.

Exact frozen compiled Props in `Poincare4D.CleanSphereArcs`:

```lean
planarCleanArcTarget : Prop
-- Finite forbidden set in R×R, distinct permitted endpoints:
-- produce an explicit injective two-segment polygon, avoiding the whole set.

sphereFiniteAvoidanceTarget : Prop
-- Same finite-avoidance arc assertion on
-- Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1.

cleanSphereSheetArcsTarget : Prop
-- ∀ V [TopologicalSpace V] [T2Space V] (f g : C(SphereTwo,V)),
-- Injective f -> Injective g -> (range f ∩ range g).Finite ->
-- ∀ x y, x∈range f∩range g -> y∈range f∩range g -> x≠y ->
-- ∃ A : ActualWhitneyCircle.CleanArcPair V,
--   SphereSheetArcConclusion f g x y A
```

`SphereSheetArcConclusion` retains both exact endpoints, left/right traces in
the original entire sheet ranges, and avoidance of the entire common image by
both arc interiors. `cleanSphereSheetArcsTarget_holds` proves this raw Target;
clean arcs are not an input. Both individual arc injectivities and their
cross-only-at-shared-endpoints condition are internally proved.

The proof edge is now:

```text
finite bad affine lines -> actual noncollinear elbow
 -> literal injective two-segment finite-avoidance plane arc [CP1]
 -> actual stereographic pole outside finite source points and endpoints
 -> injective finite-avoidance arc on genuine S²
 -> original sphere-image arcs, avoiding other actual common points
 -> CleanArcPair on original ambient V [CP2]
 -> native_clean_sphere_whitney_core [actual same-W consumer]
```

The native consumer accepts original `CellBoundary 3` maps to the same literal
`FullLevel U g c`; `cellSphereHomeomorph` reuses W02's known genuine sphere
parametrization and `range_comp_homeomorph` proves equality of entire original
sheet ranges. Only source coordinates are changed. The ambient level/component
and every mapped point remain original. Applying the prior
`actual_component_whitney_circle_core` no longer needs a supplied CleanArcPair.

Retained OPEN inputs: actual common-level sphere maps/injectivity and finite
intersection production from the Morse/handle data (W03), the named
`ActualWorkingComponentSC`, local-flat/Whitney boundary germ, generic immersed
filling and framing. This is the injective-sphere case, not a theorem for
arbitrary self-intersecting immersed sheets. It neither produces a framed disk
from the continuous filling nor closes DET/cancellation/product. The generic
ambient result is Type u; the native consumer inherits the previous Type-0
scope. Root's bottom/top/modification, reaches_bottom, DS203 and W12 work were
not duplicated. Exact receipts and the two checkpoint records are in the new
scope's `REPORT.md` and `verification.json`.
