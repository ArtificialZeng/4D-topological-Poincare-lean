# I3 leaves after continuation 6

**Assigned leaves open before and after this run · 2 → 0.** The linked
reduction has one open hypothesis, the delegated half-cut update.
The accepted linked interior update and contour finiteness supply the
other scheduler inputs.

## Closed here

- **NON-VACUOUS** anchoredBoundaryExtensionLeaf_holds supplies a fresh
  actual anchored entry for every request. The original controlled disks
  supply the batch through original_disks_produce_anchored_collars.
  The new reads avoid all projections of the old boundary images, which
  suffices for the prescribed subset of older marks.
  [Official receipt](r6/build/I3CAnchoredExtension-001.json)
- **NON-VACUOUS** boundaryEncounterSelectionLeaf_holds selects from the
  actual finite contour family. The doubled disk gives each
  boundary-touching component an embedded arc with both endpoints on
  the unit circle. Among the upper intervals the shortest gives a
  crosscut cap whose interior is contour-free. The existing circle
  theorem gives the alternative whenever an internal component exists.
  The linked state has an actual producer through
  I3U.linked_initial_of_anchored_collars_and_finite_contours.
  [Official receipt](r6/linked/build/I3CBoundaryEncounter-001.json)
- **NON-VACUOUS comparison** for the two cut-update counter-instances.
  In the complexity-one interior case the cut data force the entire
  active disk contour to be interior. In the half case the supplied
  BoundaryCut gives the selector's boundary-cut branch. This establishes
  why that counterexample does not refute encounter selection.
  [Compiled comparison](r6/linked/source/I3CSelectionTruth.lean)

## Current reduction

```lean
i3GeometryW_of_linked_half_cut_update (R : OriginalRealization U) :
  I3U.LinkedHalfCutUpdateLeaf R → i3GeometryW R
```

The proof applies the linked selector derived from the stronger geometric
selector on arbitrary ExchangeState values. The reduction has an open
hypothesis and leaves the unconditional target open.
[Linked reduction](r6/linked/source/I3CConclusion6.lean)
[Throwing audit receipt](r6/linked/build/I3CAudit6-001.json)

## Remaining delegated leaf

I3U.LinkedHalfCutUpdateLeaf R is **OPEN**. Its linked input states are
supplied by the canonical linked initializer. Its result must preserve
marked reads while reducing complexity after the pair of moves.
[Worker's current contract](../lead_h1_i3_cutupdate_r16/source/I3UHalfUpdate.lean)

```lean
def LinkedHalfCutUpdateLeaf (R : OriginalRealization U) : Prop :=
  ∀ (m b n : ℕ) (X : Set (W U)) (N : NeatFrontier U X)
    (S : ExchangeState (H1.band R m b) n N), ExchangeGeometry.MarkedReads S.geometry →
    ∀ C : BoundaryCut S.geometry,
      ∃ M : HalfExchange (H1.band R m b) N,
        M.side = (S.geometry.presentation.mark C.i).side ∧
        M.site.disk = (S.geometry.boundary C.i).upper '' Icc C.a C.d ∧
        ∀ r : M.Result, InvUpTo 2 n r.tail →
          ∃ (E' : ExchangeGeometry (H1.band R m b) r.neat) (i : Fin E'.presentation.count)
            (D : InteriorCutCircle r.neat (E'.disk i).read)
            (M' : InteriorExchange (H1.band R m b) r.neat),
            M'.mode = M.mode ∧ M'.site.disk = (E'.disk i).read '' D.closedCut ∧
            ∀ r' : M'.Result, InvUpTo 2 n r'.tail →
              ∃ S' : ExchangeState (H1.band R m b) n r'.neat, S'.complexity < S.complexity ∧
                ExchangeGeometry.MarkedReads S'.geometry
```

---

## Historical continuation 5 ledger

The ledger below describes the earlier unlinked reduction.
The current dispositions and linked contract are above.


## Continuation 5 result

**Open I3 leaves before and after this run: 5 → 4.** The original local-charts leaf and its finiteness consequence are proved. The remaining obligations are `AnchoredBoundaryExtensionLeaf R` for the original boundary-separation leaf, `BoundaryEncounterSelectionLeaf R`, `InteriorCutUpdateLeaf R`, and `HalfCutUpdateLeaf R`.

The strongest compiled reduction is in `I3CContourClosure`. Its official build checks the reduction and the T2 witness with the three standard axioms. [Reduction and axiom receipt](build/I3CContourClosure-001.log)

```lean
theorem i3GeometryW_of_boundary_extension_and_cut_updates (R : OriginalRealization U)
    (hExt : AnchoredBoundaryExtensionLeaf R) (hSelect : BoundaryEncounterSelectionLeaf R)
    (hInterior : InteriorCutUpdateLeaf R) (hHalf : HalfCutUpdateLeaf R) :
    i3GeometryW R
```

## Exact contracts

Names are in `Poincare4D.H1.Handle.I3C` with the usual native manifold instances and `{U : Opens P}`. Source module names below locate the definitions. Each remaining leaf is **OPEN**. The status below describes the actual inputs with available constructors and the remaining geometric obligation.

### DisjointAnchoredBoundariesLeaf

`disjoint_anchored_boundaries_of_extension` reduces this original open obligation to one-entry avoidance.

`I3CCollarSeparation`. **NON-VACUOUS input.** `original_disks_produce_anchored_collars` produces all individual regular anchored collars from the actual marked disks. `disjoint_anchored_collars_of_at_most_one_mark` discharges the separation for at most one mark. For arbitrary finite families, simultaneous boundary separation remains open. Once given, `anchored_shells_disjoint_of_boundary_disjoint` produces a common thinner collection of disjoint shells without changing the supplying boundary reads.

```lean
def AnchoredCollarBatch.disjointBoundaries {A : Presentation X}
    (F : AnchoredCollarBatch R m b N A) : Prop :=
  Pairwise (fun i j => Disjoint ((F.admitted i).diskTwo.seed '' sphere 0 1)
    ((F.admitted j).diskTwo.seed '' sphere 0 1))

def DisjointAnchoredBoundariesLeaf (R : OriginalRealization U) : Prop :=
  ∀ (m b : ℕ) (X : Set (W U)) (N : NeatFrontier U X) (A : Presentation X),
    OriginalDisks R m b A → ∃ F : AnchoredCollarBatch R m b N A, F.disjointBoundaries
```

### AnchoredBoundaryExtensionLeaf

**OPEN.** The compiled finite induction keeps every already placed entry and replaces only the new one. `actual_entry_with_empty_old_family` supplies the actual starting entry and `original_disks_produce_distinct_anchored_feet` supplies globally distinct tagged feet on the actual full family. The supported chart translation misses compact old curve pieces in dimensions four and five. The missing global step pastes the supported moves into a new actual marked collar with its fixed tip germs and comparison homotopies. [Entry reduction](source/I3CAnchoredBoundaryExtension.lean) [Supported chart step](source/I3CSupportedArcAvoidance.lean)

```lean
def AnchoredBoundaryExtensionLeaf (R : OriginalRealization U) : Prop :=
  ∀ (m b : ℕ) (X : Set (W U)) (N : NeatFrontier U X) (A : Presentation X),
    OriginalDisks R m b A →
    ∀ (F : AnchoredCollarBatch R m b N A) (J : Finset (Fin A.count)),
      F.separatedOn J → ∀ i ∉ J,
        ∃ D : AnchoredBoundaryEntry R m b N A i,
          ∀ j ∈ J, Disjoint D.image (F.entry j).image

```

### AnchoredContourFinitenessLeaf

`I3CExchangeClose`. This is **CLOSED** by `anchoredContourFinitenessLeaf_holds` in `I3CContourClosure`. **NON-VACUOUS input where the shells are separated.** The actual producer is `embedded_batch_of_disjoint_anchored_collars`. Its shell-disjointness input is inhabited for each actual presentation of size at most one. The level set is the entire closed-disk preimage of the current frontier, including crossings on the physical side.

```lean
def AnchoredContourFinitenessLeaf (R : OriginalRealization U) : Prop :=
  ∀ (m b : ℕ) (X : Set (W U)) (N : NeatFrontier U X) (A : Presentation X)
    (D : AnchoredEmbeddedBatch R m b N A), Finite D.exchangeGeometry.Components
```

### AnchoredContourLocalChartsLeaf

`I3CContourLocalCharts`. **CLOSED, NON-VACUOUS.** `anchoredContourLocalChartsLeaf_holds` applies the interior regular-zero chart to the open disk. At a boundary hit the strict lower edge implies that the source point is on the open upper semicircle. The radial product chart preserves the closed-disk condition. Extending the scalar read across the radial endpoint preserves its one-sided values exactly, and the marked upper derivative gives an inverse-function chart carrying the level to a half interval. `original_single_mark_disks_have_finite_contours` instantiates the result on the actual anchored disks, including the singleton case. [Official local-charts receipt](build/I3CContourLocalCharts-001.json) [Finiteness and witness receipt](build/I3CContourClosure-001.json)

```lean
def AnchoredContourLocalChartsLeaf (R : OriginalRealization U) : Prop :=
  ∀ (m b : ℕ) (X : Set (W U)) (N : NeatFrontier U X) (A : Presentation X)
    (D : AnchoredEmbeddedBatch R m b N A) (i : Fin A.count),
      Nonempty (LocallyConnectedSpace (diskFrontierPreimage N (D.disk i).read))

```

### BoundaryEncounterSelectionLeaf

`I3CInnermostCircle`. **OPEN** on exchange states where every disk with a contour hits its own unit circle. `innermost_circle_of_finite_interior_contours` compiles the selection in the case where some intersecting disk has all contours in the open disk. It isolates each compact component and applies planar innermost selection to the finite disjoint circles. `innermost_exchange_selection_of_boundary_encounters` proves the full selection leaf from the following residue. [Official selection receipt](build/I3CInnermostCircle-001.json)

```lean
def BoundaryEncounterSelectionLeaf (R : OriginalRealization U) : Prop :=
  ∀ (m b n : ℕ) (X : Set (W U)) (N : NeatFrontier U X)
    (S : ExchangeState (H1.band R m b) n N), 0 < S.complexity →
    (∀ i : Fin S.geometry.presentation.count,
      (diskFrontierPreimage N (S.geometry.disk i).read).Nonempty →
        ¬ diskFrontierPreimage N (S.geometry.disk i).read ⊆ cutBall) →
    SettledExchange n X ∨
      (∃ i : Fin S.geometry.presentation.count,
        Nonempty (InteriorCutCircle N (S.geometry.disk i).read)) ∨
      Nonempty (BoundaryCut S.geometry)

```

### Cut selection and updates

`I3CExchangeSelection`. Initial `ExchangeState` is produced by `initial_exchange_state_of_collars_and_finite_contours` from actual marked data, the simultaneous embedding theorem and the indicated open conditions. The actual selected interior cut supplies a smooth request and an exact core in any prescribed open support containing the cut. `isolated_exchange_of_actual_interior_cut` chooses a support for the actual family and proves, for every result `r`, the exact equality
`E.observed ∩ frontier r.tail = E.observed ∩ (frontier X \ M.site.disk)`. The proof gets the safe sign in a neighborhood of the original circle from its regular Jordan level, and separates the compact parts of the embedded family before choosing the window. [Official isolation receipt](build/I3CActualInteriorWindow-001.json)

A supplied boundary cut has an actual half-index-one site on its flat interval. Boundary-encounter selection (especially recognizing the innermost half-disk) and the marked state transfer after every result remain open. `InnermostExchangeSelectionLeaf` is the full intermediate selection type. The new presentation must satisfy its `spans` field for every side-to-side path in the new tail, and its `retained` field must compare the selected disk reads with that presentation. The update must also supply the new regularity data. State and constructor types are tracked in `I3CExchangeState`, `I3CInteriorCutContract` and `I3CExchangeSelection`.

```lean
def InnermostExchangeSelectionLeaf (R : OriginalRealization U) : Prop :=
  ∀ (m b n : ℕ) (X : Set (W U)) (N : NeatFrontier U X)
    (S : ExchangeState (H1.band R m b) n N), 0 < S.complexity →
    SettledExchange n X ∨
      (∃ i : Fin S.geometry.presentation.count,
        Nonempty (InteriorCutCircle N (S.geometry.disk i).read)) ∨
      Nonempty (BoundaryCut S.geometry)

/-- Choose a controlled support for the actual interior cut. For every
possible result rebuild the marked data with a smaller contour count. -/
def InteriorCutUpdateLeaf (R : OriginalRealization U) : Prop :=
  ∀ (m b n : ℕ) (X : Set (W U)) (N : NeatFrontier U X)
    (S : ExchangeState (H1.band R m b) n N) (i : Fin S.geometry.presentation.count)
    (C : InteriorCutCircle N (S.geometry.disk i).read) (mode : Mode)
    (Q : InteriorDiskRequest (H1.band R m b) X N mode),
    Q.seed '' cutDisk = (S.geometry.disk i).read '' C.closedCut →
    ∃ M : InteriorExchange (H1.band R m b) N, M.mode = mode ∧ M.site.disk = Q.seed '' cutDisk ∧
      ∀ r : M.Result, InvUpTo 2 n r.tail →
        ∃ S' : ExchangeState (H1.band R m b) n r.neat, S'.complexity < S.complexity

/-- The first support realizes the actual flat arc. After each result the
second support realizes an actual remaining circle cut in the same mode. -/
def HalfCutUpdateLeaf (R : OriginalRealization U) : Prop :=
  ∀ (m b n : ℕ) (X : Set (W U)) (N : NeatFrontier U X)
    (S : ExchangeState (H1.band R m b) n N) (C : BoundaryCut S.geometry),
    ∃ M : HalfExchange (H1.band R m b) N,
      M.side = (S.geometry.presentation.mark C.i).side ∧
      M.site.disk = (S.geometry.boundary C.i).upper '' Icc C.a C.d ∧
      ∀ r : M.Result, InvUpTo 2 n r.tail →
        ∃ (E' : ExchangeGeometry (H1.band R m b) r.neat) (i : Fin E'.presentation.count)
          (D : InteriorCutCircle r.neat (E'.disk i).read)
          (M' : InteriorExchange (H1.band R m b) r.neat),
          M'.mode = M.mode ∧ M'.site.disk = (E'.disk i).read '' D.closedCut ∧
          ∀ r' : M'.Result, InvUpTo 2 n r'.tail →
            ∃ S' : ExchangeState (H1.band R m b) n r'.neat, S'.complexity < S.complexity

```

## Continuation 5 exchange results

- **NON-VACUOUS** `innermost_circle_when_some_component_is_interior` selects a literal internal Jordan cut even if other components of the same disk meet its boundary. Its input is the actual finite level family. The earlier round cylinder witness realizes an internal component. After this case, the outstanding selector must recognize an innermost allowed half disk when all components reach the boundary. [Mixed-case selection receipt](build/I3CMixedCircleSelection-001.json)
- **NON-VACUOUS** `isolated_exchange_of_requested_cut` supplies a site in the mode of every supplied request with the same literal cut image. The actual frontier-deletion equation holds for every allowed result. `isolated_interior_cut_strictly_decreases_observed_count` proves that the contour count on the selected unchanged disk read drops for every result of an isolated interior cut. The interior update still owes a new regular marked state and a comparison of its full complexity, including the new presentation's `spans` and `retained` fields. [Exact requested exchange receipt](build/I3CRequestedInteriorExchange-001.json) [Actual count receipt](build/I3CActualInteriorCount-001.json)
- **CONDITIONAL** `isolated_half_exchange_of_boundary_cut` supplies the half site and a support that leaves the other disks' frontier reads unchanged for every allowed result. The actual boundary-cut producer remains open. The active disk must acquire a valid same-mode interior cut after the first result, and the marked state comparison must hold after the second. [Half support receipt](build/I3CHalfCutIsolation-001.json)

## Actual input producers

- **NON-VACUOUS** `actual_admitted_annulus_of_prepared_pair`, `actual_admitted_collared_disk` and `original_disks_produce_anchored_collars` start with the actual prepared embeddings and original controlled contractions. The new upper arc agrees outside the perturbation interval. The old lower arc, endpoints, whiskers and original contraction are retained. The based change of the upper arc is in the same physical side and band. The fill agrees with the new regular annulus on the specified shell, the embedded result agrees there on a thinner shell, and `retained_anchored_batch_gives_relations` recovers the original classes in the tail.
- **NON-VACUOUS** `interior_request_of_actual_circle_cut` is an actual-object producer. It uses a selected isolated crossing circle with its genuine closed Jordan region. Both site disk and attaching sphere must read the exact old cut images. The native cylinder witness `cut_witness_produces_interior_request` realizes the radius-`1/2` cut. `cut_witness_has_literal_exchange_result` certifies a genuine result of its exact site. [Official receipt](build/I3CInteriorCutWitness-001.json)
- `BoundaryCut.supplies_half_index_one` takes the actual flat cap interval and curved frontier arc from a supplied boundary cut. The type has no compiled producer from the relevant original exchange state yet. `half_then_interior_step` uses a half index-one site, then a separate interior index-two site of the same mode. Both result types have certified inhabitants from `handleNeatTargetR2_holds`.
- **NON-VACUOUS** `schedule_decreasing_exchanges` computes a common bound of twice the initial contour count before observing results. Empty support is used only for settled padding, and each real step preserves the required `InvUpTo 2` clauses.

## Non-vacuity by proof group

| Compiled proof group | Status and producing data |
|---|---|
| `I3CArcScalar`, `I3CArcStability`, `I3CArcCompact`, `I3CArcLevel`, `I3CArcRegularize`, `I3CUpperCrossings` | **NON-VACUOUS** on the actual prepared tip pair and full upper arc. These are used by `actual_admitted_annulus_of_prepared_pair` before choosing the new annulus. |
| `I3CShellRegular`, `I3CMarkedBoundaryRegular`, `I3CAnchoredCollars`, `I3CAnchoredFamily`, `I3CAnchoredRetention` | **NON-VACUOUS** from `finite_original_side_disks_in_band` and the accepted marked strip and filling proofs. The lower marked edge and each whisker come from the original anchored contraction. |
| `I3CCollarSeparation`, `I3CContourCompact`, `I3CInnermostCircle` | **NON-VACUOUS** reductions. The actual embedded family is supplied by `embedded_batch_of_disjoint_anchored_collars`. The singleton collar data and the concrete native circular contour give positive instances. Simultaneous boundary separation remains open. The local charts are now proved for the actual anchored family. |
| `I3CCutRadial`, `I3CInteriorCutRequest`, `I3CActualInteriorExchange`, `I3CExchangeClearance`, `I3CInteriorSafeSide`, `I3CActualInteriorWindow`, `I3CInteriorCutWitness` | **NON-VACUOUS** interior cut and exchange. `innermost_circle_of_finite_interior_contours` supplies the cut in its branch, and the native witness realizes a regular radius-`1/2` cut and a handle result. |
| `I3CHalfArcSite`, `I3CExchangeMoves`, `I3CExchangeScheduler`, `I3CExchangeState`, `I3CExchangeSelection`, `I3CExchangeRoute` | **NON-VACUOUS** for the compiled result-inhabitant, invariant and scheduling implications. The honest inputs to the half branch are a supplied boundary cut and actual half result. The original-state producer for the boundary cut and the route through every second result are open. |
