# Exact consumer required from rows 8 and 10

LEAD-CX-THREADING, 2026-11-11. **Specification, not an existence proof. Original theorem INCOMPLETE.** Read with SPEC.md's primary page/line ledger and HANDOFF.md's frozen hashes.

## Fixed objects and ownership of the gaps

Fix one `R : OriginalRealization U`, its actual `W = CappedCylinder U`, one actual smooth middle subspace `S : Set W`, and one **geometrically justified** prescribed framed Whitney tower `A : ActualFramedTower R S Q`. The H3 sheet/Whitney-circle/framing producer must supply A with the correct prescribed `A.framed.frame` (`WhitneyAttachmentFromSheets` in SPEC.md). Our record checks full coordinate compatibility with that frame; it does not derive the frame from arbitrary sheets.

Q is the six-stage **finite tower** tree. The reembedded Casson handle may have a different infinite tree T and root normalization. No statement equates these trees, raw/corrected quotients or their root framings without a comparison theorem.

Choose `ρ : ℝ` and `hρ : 0 < ρ ∧ ρ < GlobalSelfPlumbing.normalRadius`. The positive smaller closed normal disk leaves an open normal neighborhood around its core. It is not the entire closed normal disk of the existing full-radius ModelTowerStandard target.

## Row 8 — controlled placement in the same tower

The consumer type already present in Lean is:

```lean
OpenCassonPlacement A.framed X
```

Here X is the **entire retained open Casson space**, with its topology, not a compact stage, design exterior, boundary sphere or end quotient. Row8 must deliver a chosen placement P with:

- `P.intoTower : C(X, Stage Q 5)` and an embedding certificate;
- its actual attaching map from the normalized open root solid torus;
- a chosen open collar lift `P.collar`, its embedding, and pointwise agreement with that attaching map on the root;
- the exact equation `A.framed.tower.e (P.intoTower (P.collar x)) = A.framed.frame x` for **all collar coordinates** x.

The displayed embedding is weaker than the whole controlled theorem. The missing geometric producer, `ControlledSBPlacement`, must also establish the S–B compactification/frontier condition, smooth retained part, matching first four spines and the actual relative attaching region of Theorem5.1 (p.393, F:1552–1558). These are not fields replaced by an arbitrary Prop in this package. They are named missing geometry that must be proved before presenting the resulting retained-space P as row8's actual supplier.

If X is presented through an existing infinite model, `GeometricCassonModelComparison` must identify the retained actual pair and zero-framed attaching/collar coordinates with that model. For example, the existing candidate space is the retained subtype

```lean
CoreCassonTarget.CandidateCassonSpace T
```

of the raw infinite limit, and its standard target is

```lean
CoreCassonTarget.StandardOpenHandle T
```

with **open** normal disk. This is a useful candidate pair interface, not a theorem that the quotient equals the geometric zero-framed construction. Corrected-model and root-coordinate normalization comparisons are explicit additional outputs. Q and T can differ.

## Row 10 — whole open pair recognition with the prescribed collar

For that very P, the exact Type-level consumer is:

```lean
RelativeOpenStandard P
```

Its fields are exactly:

```lean
 e : X ≃ₜ OpenHandle Q
 collar_eq : ∀ x : OpenCollar Q A.framed.cut, e (P.collar x) = x.val
```

This is the **post-adjustment** relative coordinate conclusion needed here. The underlying open-pair statement is the separate proposition `OpenPairStandard P`, a homeomorphism taking the entire attaching region onto the standard one. Theorem1.1 gives the geometric open-pair conclusion; Addendum A gives a smooth collar (pp.361–362, F:187–190,215–218,225–226). A specific prescribed parametrization requires `RelativeCollarNormalization`, including the framing/extendability check. This package asserts no universal implication from an arbitrary setwise pair homeomorphism to the displayed full collar equation. A wrong attaching twist may obstruct it.

For the candidate model, the closest existing statements are exactly:

```lean
CoreCassonTarget.candidate_cassonHandle_standard
-- = ∀ T, NoTerminalVertices T → CandidatePairStandard T
CoreCassonTarget.CandidatePairStandard T
-- = ∃ h, h '' range (attachingMap T) = range (standardAttachingMap T)
CoreCassonTarget.CandidateMarkedStandard T
-- = ∃ h, ∀ a, h (attachingMap T a) = standardAttachingMap T a
```

They are definitions of unproved targets. MarkedStandard fixes the attaching map pointwise but still does not state agreement on an entire collar, its actual zero-framed geometric origin, placement in Q's six-stage tower or same-track return. SPEC.md transcribes their exact declarations and source hashes.

## What the α/β lane must ultimately provide

Its measured endpoint is the **actual relative whole-space** `RelativeOpenStandard P` above, after actual-model comparisons; not an ideal compact-core result alone. A valid eventual route must provide all of:

1. The actual zero-framed Casson pair X, a common full decomposition quotient for the standard handle and X, and maps identifying the actual designs, including their attaching regions and type III behavior. An exterior-only comparison or a boundary end-quotient is insufficient.
2. The α and β whole-space approximations/recognition with relative control on the prescribed attaching collar. If actual approximating homeomorphisms are `α' : OpenHandle Q ≃ₜ Y` and `β' : X ≃ₜ Y`, the desired homeomorphism is `β'.trans α'.symm`; prove its collar equation for the specified P. Do not invert the original quotient maps as though they were homeomorphisms.
3. The model-to-actual and raw/corrected framing comparisons and the allowable collar normalization. Any root-radius rescaling must appear in the attaching/collar equations, not be silently dropped.

The ideal α-side statements `idealHoleETarget`, `idealHoleCTarget`, `idealHoleMTarget`, `idealStepThreeTarget` concern star-like charts and comparisons in **ideal compact-core quotients**. The proved conditional `idealAssembly_holds` still takes star-like charts as an input and yields relative near-homeomorphisms on that core. Even completion of all these targets does not by itself prove the whole-space recognition or this marked pair consumer.

The adapter targets `oneStepAdapterTarget`, `treeTubeAdapterTarget`, `decompositionAdapterTarget` compare supported finite shears, parameter/root-boundary tube systems and canonical root end-relations. Their exact target statements do not supply four-dimensional actual designs/height disks/holes, global recognition, or the above relative whole-space homeomorphism. The adapter HANDOFF phase2 reports the one-step and tree/path bridge proved; the full tree-tube and decomposition targets remain distinct obligations. This specification does not relabel their completion as Casson standardness.

## Elementary transport that this package does prove

With P and a **supplied** `s : RelativeOpenStandard P`, the compiled construction is:

```lean
chosenHandleOfRelative P s ρ hρ : ChosenHandle A.framed ρ hρ
```

It is literally the inverse of s.e followed by P.intoTower followed by the actual tower embedding, restricted to the smaller compact normal disk. The exact formula is:

```lean
(chosenHandleOfRelative P s ρ hρ).openChart z =
  A.framed.tower.e (P.intoTower (s.e.symm z))
```

The full collar equation and compact restriction remain attached to this chosen chart. The generic supplied-model version is `chosenHandleOfModel`; its frozen theorem is `modelCollarTransportTarget_holds`. Neither theorem supplies P or s.

The named **unproved** actual-open-pair-to-chart obligation in the frozen module is:

```lean
openCassonPairToChartObligation P ρ hρ
-- ∃ s : RelativeOpenStandard P, ∃ C : ChosenHandle A.framed ρ hρ,
--   ∀ z, C.openChart z = A.framed.tower.e (P.intoTower (s.e.symm z))
```

No theorem here proves that proposition for an actual P. Row10's required chosen s is exactly the deep remaining input; the extra chart is obtained by elementary transport once s exists.

## Return and the H5 handoff are additional consumers

Fix one `Φ : LocalMorseFlow R`, original/destination actual framed tower `B`, and the chosen source chart C above. The exact open existence statement is:

```lean
actualReturnObligation Φ A B C protectedSet
```

It asks for a `SameTrackTube R Φ` and a `ReturnedHandle A B C tube`. The selected Φ.height must come from the actual relative handle presentation and its H2 comparison with R; it may differ from R.function, and its geometric provenance is not inferred by this package. The flow-box equations refer to Φ, its integral curves to the same chosen vector field, and its nonzero height derivative to the same selected Φ.height on the actual W. The selected height is required smooth on the flow-box target and the selected vector field explicitly nonzero there. Its entire segment must avoid the specified protected set. The returned chart is not reselected independently of C or the tube. `returned_on_same_track` only derives the endpoint formula from supplied data; it is not a return producer.

`OriginalMorseReturnTube` must still compare the actual relative Morse construction to this R-indexed local flow and construct those protected tubes. Our contract assumes no complete global flow. The compact image, rather than all of its noncompact open extension, must fit in the tube. H5 must use the returned compact chart with its inherited local flat normal neighborhood and target collar, retain the actual maps, and prove the ambient topological Whitney action and protected support extension. Global simultaneous support scheduling remains outside this one-tower package.
