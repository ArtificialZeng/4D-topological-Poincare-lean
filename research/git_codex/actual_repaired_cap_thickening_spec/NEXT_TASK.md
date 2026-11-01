# One executable bounded next producer: selected new cells + selected normal seed → new global G

This is a proposed exact contract, **not compiled or proved here**. Root should freeze its actual Lean raw before proof. The current original-only factory raw4638 is not a proved dependency of this contract. No new agents/tasks are started by this specification.

## Chosen-data public raw

Imports should use the actual first providers pinned in SOURCE_PINS.json: RepairedFiniteMain, UnitCommonOrientationTarget, SmoothCoordinatesTarget, GlobalPlumbingTarget, PlumbingPastingUniform, FinitePlumbingRoomsConsumer and IsolatedDoublePointTarget (plus the listed construction lemmas for the implementation). Namespace opens below abbreviate only existing types.

```lean
-- Existing namespaces:
-- ManifoldRelativeImmersion, ActualOriginalSameCapBoundaryFrame,
-- ActualIntegerFramingObstruction, ActualUnitCapSelfPairPreservation,
-- ActualRepairedCapNativeLedger, ActualRepairedCapFinitePlumbing,
-- ActualOriginalFiniteSelfPlumbing, ActualOriginalFiniteMixedPlumbing,
-- ActualOriginalIsolatedMixedPlumbing, OriginalRawGenericWhitneyFilling,
-- ActualGlobalPlumbingCompatibility, ActualFinitePlumbingRooms.

∀ (X : Type) [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  (cap g : ℂ → X) (C : Set ℂ) (hc : ContMDiff IPlane JFour ∞ cap)
  (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (beta : ℂ)
  (M : MarkedBoundaryFrame cap c beta)
  (Dold : ActualIntegerFramingData cap hc disk (Homeomorph.refl _) M.sigma)
  (theta0 : Circle) (a : ℝ) (U : Set X) (caller : ℝ)
  (R : UnitSelfGClearRepairData M Dold g C theta0 a U caller),
  NativeCapLedger cap g C →
  ∀ (m : ℤ) (D : RepairedFinitePlumbingData R m),
  let f := (R.repaired.F.L m).capNew
  let B := (R.repaired.F.Match m).integer.coordinates
  let SF := D.selfFamily
  ∃ (P : IsolatedDoublePointPacket f disk)
    (e : P.representatives ≃ SelfCenters f disk)
    (G : CompatiblePlumbingData f disk P),
    G.jets.free.v = B.frame ∧
    G.jets.free.Omega ⊆ (B.room.omega : Set ℂ) ∧
    (∀ i : P.representatives,
      (e i).val = f i.val.val.1 ∧
      i.val.val.1 = SF.leftPoint (e i) ∧
      i.val.val.2 = SF.rightPoint (e i)) ∧
    (∀ i : P.representatives,
      (P.normal_form i).chart =
        ((SF.localData (e i)).localData.plumbing.normalForm).chart ∧
      (P.normal_form i).radius =
        ((SF.localData (e i)).localData.plumbing.normalForm).radius) ∧
    (∀ i : P.representatives,
      P.target i ⊆ selfCell (SF.localData (e i))) ∧
    (∀ i : P.representatives,
      closedRoom P i G.jets.rooms.radius ⊆ selfCell (SF.localData (e i))) ∧
    (∀ i : P.representatives,
      Disjoint (P.target i)
        (⋃ p : MixedPairs f g disk C, mixedCell (D.Q.localData p)))
```

`D` is the already proved, specifically chosen finite-plumbing output, not a favorable unproved new chart premise. Keeping it explicit forces SAME Q/self cells and parameter markings. The public raw accepts no successful new P/G, physical thickening, free frame, GL matrix, nullity, newcap general-position assumption or nonempty source-pair hypothesis. The honest OLD native ledger lets the implementation internally invoke the actual native chosen supplier for no-self-triples etc. `B` already supplies all new physical immersion/interior/free-frame input, so no additional old Hint/caller U interior is needed at this stage after R/Match exist.

The normal-form comparison uses chart and radius rather than an ill-typed direct dependent normal-form equality: stored SF's common image is `(e i).val`, whereas P's expected common image is `f i.val.val.1`. Transport along the displayed actual physical equality is part of the implementation. Ordered left/right parameters are not silently swapped. D.Q is retained literally, with its existing recognition and source markings; the contract asserts only honest self-target avoidance of its entire actual support, not unproved mixed-map matching by G.H.

## Bounded leaf DAG

**Leaf 1 — given genuine B coordinates, make the physical free seed.** Freeze a generic given-coordinate target:

```lean
∀ (X : Type) [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  (d : ℂ → X) (hd : ContMDiff IPlane JFour ∞ d)
  (S : Set ℂ) (hS : IsCompact S)
  (B : ActualSmoothNormalTrivialization.SmoothNormalCoordinateData d hd S),
  ∃ F : ActualGlobalPlumbingCompatibility.FreeImmersion d S,
    F.v = B.frame ∧ F.Omega ⊆ (B.room.omega : Set ℂ)
```

No independent ContractibleSpace input is required once actual B is given. The existing proofs already provide everything after initial frame selection:

1. Take O=B.room.omega, rank/interior=B.room fields, v=B.frame, smoothness=B.frame_smooth (explicit actual-model type bridge as necessary), and the actual pointwise quotient basis B.basis/B.basis_eq.
2. Apply existing `native_normal_block` at every z. This constructs actual full CLE; do not assume one or rebuild quotient topology/free frame.
3. `subordinateNativeAtlasTarget_holds` chooses the real finite atlas/cutoffs; `constructed_normal_family_smooth` gives literal masterFamily H and global zero-section equation.
4. `weighted_master_normal_first_jet` and `native_product_jet_equiv` give the actual full mfderiv of H with precisely that v.
5. `uniform_native_full_rank_room` shrinks the product room to a genuine uniform positive radius with actual rank throughout. Package the existing FreeImmersion fields. The proof is the body of NormalThickeningZeroJetCore + ActualImmersedNormalThickeningCore with only their initial frame factory replaced by real B data.

This is the first recommended actual proof leaf. It is an API extraction, not a missing normal-frame or inverse-function theorem.

**Leaf 2 — selected SF to an exact packet P.** For q:SelfCenters f disk, make the literal self-pair `(SF.leftPoint q,SF.rightPoint q)` using SF.left_mem/right_mem/source_distinct/left_value/right_value. Let representatives be precisely the range of these pairs. Prove its finite physical-center equivalence, one actual source-swap orbit each, and actual matching-endpoint bijection using SF.all_preimages and canonical source swap. The finite involution bijection proof can be factored from FiniteMatchingRepresentatives for this fixed representative set; do not call its chooser and then pretend the set/order was unchanged.

For each representative, retain SF's SAME normal form (transporting its actual common physical equality). Build an open neighborhood inside its true old self cell with the same chart's open polydisk and old source neighborhood. Use **existing** `compact_two_branch_exclusion f fSmooth.continuous disk isCompact noTriples pair pairProperty sameNF U hU centerU`. It returns exactly the open source branches and whole-disk no-hidden-sheet laws required by IsolatedDoublePointPacket. No new local normal form or IFT is needed. Pairwise target separation and mixed-support avoidance are inherited by subset from SF.neighborhoods_disjoint and SF.avoids_existing_mixed. Empty sets give empty representatives; no nonempty premise is allowed.

**Leaf 3 — given F/P, retain them through real global compatibility.** Factor only the selection lines of existing proofs; all substantive suppliers already exist:

* `finitePlumbingRoomsTarget_holds` on SAME P keeps SAME charts and supplies genuine uniform closed rooms and full-source preimage equations. Their `room_subset_target` gives the displayed old-cell containment.
* Given F from Leaf 1, repeat GlobalPlumbingMain after its free-H factory: `actual_branch_jet` for left and swapped right charts constructs real triangular changes/center jets; package J with J.free=F and SAME P/rooms.
* Given that J, repeat PlumbingPastingFamily after its J factory: invoke existing `actual_supported_branch_piece` for each branch, preserving J exactly; package W with W.J=J.
* Existing `assemble_actual_family W` and `complete_actual_assembly ...` provide full G, and the latter literally sets G.jets=W.J. No new convex-jet/gluing/rank proof is needed, no successful assembled-family input is exposed publicly.

The real whole-foot equations are those already in CompatiblePlumbingData.left_matches/right_matches and actual_transition. Preserve them exactly; both native tangent transports and actual full center-jet comparisons must remain, and signs must be actual normalDet values.

## Canonical realization after this bounded producer

This is a separate already-proved consumer call, not another missing construction. With a real ambient orientation `oX`, apply
`ActualCanonicalPlumbingRealization.actualCanonicalPlumbingRealizationTarget_holds X f fSmooth disk isCompact P G oX`, supplying disk contractibility internally by convexity. It returns literal finalMap and canonical signedSwap using the actual `decide(normalDet(G.jets.left i).change < 0)`, SAME P and rooms, correct radii/intersections, frontier-fibre equation and actual realized cuts. Do not force all signs positive or claim independent prescribed Whitney identity.

Do not require canonical G'.jets.free.v=B.frame: the actual canonical consumer reconstructs final frame columns from the final physical H. Likewise G.H's entire-foot vertical derivative is not generally the seed B.frame. The correct preserved seed is G.jets.free, plus real center jets and full physical matching equations. Any later global gauge comparison to B must be separately proved; HasNonzeroExtension of the actual quotient section remains intrinsic and is not a fabricated free-frame equality.

The later original-only wrapper must internally consume the actually completed root original factory when available, then actual finite/native suppliers and this chosen-data contract. Raw4638 alone is a frozen target and is not accepted as its proof. This source-only task neither implements that wrapper nor independently accepts the writer's finite packet.
