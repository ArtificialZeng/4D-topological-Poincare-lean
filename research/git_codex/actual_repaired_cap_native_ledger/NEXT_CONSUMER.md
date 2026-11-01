# Exact next consumer boundary (source-checked; no dispatch)

The present packet transfers the true native generic ledger on the SAME returned `R.repaired.F.L m`. It does not construct new plumbing rooms or copy an old full Ready record.

1. `ActualOriginalIsolatedMixedPlumbing.isolatedMixedPlumbingTarget` (source `actual_original_isolated_mixed_plumbing/source/IsolatedMixedPlumbingTarget.lean`) requires the two actual maps globally smooth, compact source sets, both chosen source points in the interiors, the common physical image interior, true transported `nativeDifference` surjectivity, and unique preimages in BOTH entire source sets. The two mixed triple exclusions of the new ledger supply unique preimages at a true mixed hit. The ledger's `mixed_difference` preserves the literal product-source native difference and `mixed_transverse` preserves its surjectivity. An adapter must connect this product-source definition to the transported `nativeDifference` already used by the generic isolated producer; it may reuse the existing original mixed derivative algebra, with actual point equalities and tangent transports. Source-interior hypotheses require true cap/opposing boundary avoidance, not merely annular injectivity. `C` must actually be compact; opposing `g` must actually be smooth.

2. `ActualOriginalInteriorSelfPlumbing.isolatedSelfPlumbingTarget` and `interiorSelfPlumbingTarget` (source `actual_original_interior_self_plumbing/source/InteriorSelfPlumbingTarget.lean`) consume actual smooth cap, compact disk, physical interior, `NativeSelfTransverse`, and no self triples. `self_difference_surjective` is already directly provided here. BoundarySelfClean excludes every distinct self-pair from the circle, so disk pair points are genuinely interior. No-self-triples supplies precisely the two complete source preimages. The physical-interior condition on new cap follows separately from old physical interior plus caller `U` interior and actual `L.changed_in_U`, with `R.repaired.subset_U` then `R.room.subset_U`; it is not copied without these facts.

3. `ActualOriginalFiniteMixedPlumbing.finiteMixedPlumbingTarget` (`.../FiniteMixedPlumbingTarget.lean`, actual producer `finiteMixedPlumbingTarget_holds` in `FiniteMixedPlumbingCore.lean`) consumes actual finite mixed ordered pairs, physical mixed-pair image injection, and a genuine pointwise `IsolatedMixedPlumbing` for each actual pair. The first two are supplied here, including empty source-pair sets; pointwise rooms must still be supplied by step 1.

4. `ActualOriginalFiniteSelfPlumbing.finiteSelfPlumbingTarget` (`.../SelfPhysicalFamilyTarget.lean`, actual producer `finiteSelfPlumbingTarget_holds` in `FiniteSelfPhysicalCore.lean`) takes an already actual finite mixed family Q, finite actual self double images, no self triples and true `FullSelfPlumbingOn`. This packet supplies the finite images and no triples; step 2 must first produce true full-source self plumbing, after actual source/physical interior obligations have been discharged.

The future original `T/hT/w` consumer must extract the OLD ledger and the actual old cap/marked chart/room feeds from its precise Ready theorem. The current primitive theorem has those honest old fields as explicit inputs and discharges only the formerly explicit unique-anchor success condition from OLD BoundarySelfClean. It supplies SAME R/F ALL m. This is not a completed original T/hT/w consumer and does not assert old full annulus/normal two-disk/free thickening/torus effects, independent Whitney framing, DET, Casson standardness, handle cancellation or the original Poincare theorem.

## Bounded executable successor contract

Fix the SAME chosen `R : UnitSelfGClearRepairData M Dold g C theta0 a U caller` and the SAME `m`. Inputs should be the already explicit OLD `NativeCapLedger cap g C`, `ContMDiff IPlane JFour ∞ g`, `IsCompact C`, OLD `∀ z∈disk, JFour.IsInteriorPoint (cap z)`, caller `∀ p∈U, JFour.IsInteriorPoint p`, and the following honest OLD source geometry:

```lean
hOldMixedInterior : ∀ x∈disk, ∀ y∈C, cap x=g y →
  x∈interior disk ∧ y∈interior C
```

This is not successful plumbing or a new-cap condition. For original closed-ball `C`, derive it from actual OLD Ready `hAvoid` and `hBoundary` using the already proven
`ActualOriginalIsolatedMixedPlumbing.mixed_source_interiors cap g Rradius a ha hAvoid hBoundary`.
For generic arbitrary `C`, it is the minimal explicit old source-location input; compactness alone does not imply it. Do not assume newcap retains a whole collar.

Define `f := (R.repaired.F.L m).capNew`. The bounded output can be exactly:

```lean
∃ Q : ActualOriginalFiniteMixedPlumbing.FiniteMixedPlumbingFamily f g disk C,
  (∀ p : ActualOriginalFiniteMixedPlumbing.MixedPairs f g disk C,
    Nonempty (ActualOriginalClosedMixedPairs.ClosedMixedPairRecognition (Q.localData p))) ∧
  ActualOriginalBoundarySelfCleaning.FullSelfPlumbingOn f disk ∧
  Nonempty (ActualOriginalFiniteSelfPlumbing.FiniteSelfPlumbingFamily f g disk C Q)
```

No new successful chart, room, local/finite plumbing, canonical thickening `G`, whole-annulus or old homotopy input is needed. All families use SAME `f/g/disk/C` and the returned SAME `Q`; include empty pair sets.

Implementation is bounded to the following adapters and existing calls:

* `f` smooth and disk immersion are literally `L.smooth` and `L.immersion`. Disk compactness is `isCompact_closedBall _ _`; `g` smooth and `C` compact must come from actual original Ready or explicit old inputs.
* New physical interior: if `f z=cap z`, use OLD physical interior. Otherwise `L.changed_in_U z hne` places `f z` in `R.repaired.O`; apply `R.repaired.subset_U`, then `R.room.subset_U`, then caller physical-interior hypothesis. These are actual literal same-R room inclusions, not replacement witnesses.
* True self-pair source interior is already supplied by `ActualOriginalBoundarySelfCleaning.boundary_clean_pair_interior f ledger.generic.boundary_clean x y hx hy hxy heq` (`FixedBoundaryEnrichment.lean`). Two-source completeness is `ActualOriginalInteriorSelfPlumbing.no_self_triples_two_preimages`; its inputs are the actual no-triple property, not an assumed successful two-preimage chart.
* At any true new mixed hit, `(R.repaired.mixed m x hx y hy).mp heq` is an OLD hit. Apply `hOldMixedInterior` directly to the SAME x/y. Derive both whole-source unique preimages by `ActualOriginalIsolatedMixedPlumbing.mixed_source_unique f g disk C ledger.generic.two_cap_one_g ledger.generic.one_cap_two_g`. No new collar is claimed.
* Convert new `PlaneMixedSurjectiveOn` to the literal transported `nativeDifference` by the existing chain rule pattern in `OriginalMixedTransportCore.lean:89`: `mfderiv_comp (x,y)` with actual `L.smooth` and `hg`, `mfderiv_fst`, `mfderiv_snd`, and actual `transport_apply`. Existing `plane_ranges_complementary` plus `nativeComplementaryDifferenceTarget_holds` then supplies true native surjectivity; do not reprove the inverse function theorem. This is a short native derivative adapter, not a remaining deep theorem.
* Call actual `isolatedMixedPlumbingTarget_holds`, then `finiteMixedPlumbingTarget_holds` with ledger finite mixed pairs and `mixed_image_injective`; call `finiteMixedPairRecognitionTarget_holds` for actual `Q`.
* Call `interiorSelfPlumbingTarget_holds` with actual smoothness/compactness/physical interior/self transverse/no triples. Convert it to `FullSelfPlumbingOn` with `boundary_clean_pair_interior`, then call actual `finiteSelfPlumbingTarget_holds` with that SAME Q and ledger finite physical double images.

A primitive successor may first call the present `actual_repaired_cap_native_ledger_primitive`; the original T/hT/w-only layer must separately extract all OLD feeds from exact current Ready. It cannot copy old `G/H`, old normal2disk, entire annulus or relative replacement fixed collar to the new cap. This note is a proposed next contract, not an asserted compiled new raw or producer.
