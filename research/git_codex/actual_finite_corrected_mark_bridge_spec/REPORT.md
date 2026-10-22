# Raw outer marking versus corrected Casson attaching marking

**Verdict: the reparametrization is available, but the original prescribed-framing identification is MISSING.** No new proof, compiler call, source mutation, task dispatch or assertion of zero framing was made. Exactly twelve targeted existing mathematical source files were inspected/pinned in SOURCE_PINS.json. This is a bounded signature/data-flow diagnosis, not a whole-project absence audit.

## 1. Exact existing objects and downstream consumer

`Poincare4D.FiniteCorrectedOuterMark.correction sign : ℤ` is literally
`(-2 : ℤ) * ∑ k : Fin n, (if sign k then (-1 : ℤ) else 1)`.
`markingTwist sign = FiniteOuterTorusTwist.outerTwist n (correction sign)` is an actual homeomorphism of the WHOLE closed outer solid torus. `correctedMark sign = FiniteKinkPlumbing.outerMark sign ∘ markingTwist sign`. Its `markingTwist_normal_parameter` and `correctedMark_product_formula` retain every closed normal parameter; `range_correctedMark` proves equal ranges but does not prove equality of marked parametrizations. The file explicitly disclaims a preferred/Kirby zero framing.

The actual Casson consumer is `CoreFramedTubeBridge.correctedChildMark` in `ExplicitCorrectedAttachment.lean` (the sigma-family using `correctedMark (childSign k)`). `FiniteCorrectedWindows` composes each window parent with the ENTIRE corrected mark. Claude's `ThreeStageSmoothAtlas.outsideArcSeamChartTarget` and `seamAtlasTarget` refer to the same original corrected seams and use the full normal factor `exp(2πiτ)^correction`. Replacing this by an equal center-circle map or merely an equal range changes the gluing contract.

The just-proved original finite-level theorem instead realizes the raw `FiniteKinkPlumbing.outerMark` by the SAME pre-normalization `G.H`, SAME selected e and χ. It has no prescribed Whitney section or Euler-integer premise/conclusion.

## 2. What follows without new geometry

For any realized map J, `J (correctedMark sign p) = J (outerMark sign (markingTwist sign p))` follows by definition. Applying the existing raw whole-torus equation at the twisted parameter gives the actual original H at a TWISTED normal argument. This is useful bookkeeping but is not the missing original framing theorem; assigning it as a new hard mathematical producer would be filler.

There is already a stronger exact REPARAMETRIZATION supplier: `CoreFramedTubeBridge.reparamHomeomorph : CorrectedNext parentSign count childSign ≃ₜ FiniteKinkMarkedAttachment.Space childSign (inverseTwistedAttachMap parentSign count childSign)`. It is the identity on the entire parent and every entire child; `inverseTwistedAttachMap` changes the parent tube to `explicitAttachMap ∘ markingTwist.symm`. Thus even this whole-quotient bookkeeping is not new work. It does not show that the ORIGINAL native parent attaching tube has that changed parametrization or that its prescribed framing is zero. The next actual comparison must verify that genuine native attachment law, not assume it.

In the existing original realization χ is reflected and linear on the whole chosen normal disk. Therefore conjugating the model phase twist by χ gives the conjugate phase power in original normal coordinates. One must retain that reflection when eventually writing a pointwise original corrected-mark formula; silently using the same exponent on both sides is unsafe. No phase-coordinate/actual-Circle sign convention was inferred beyond the literal `markingTwist_normal_parameter`; no unverified sign formula is certified here.

## 3. Existing winding/count results do not close the actual original identification

`FiniteBoundaryWinding.signedCount_eq_actual_normalWinding` proves the MODEL equation
`FiniteSignedCount.signedCount sign f w = boundaryNormalWinding f + 2*Σ kinkSign`,
under the actual specified model graph, constant-near-ports, finite-zero and derivative hypotheses. `signedCount_zero_iff_winding` therefore characterizes winding `correction sign` for a ZERO-count model graph. `FiniteCorrectedSection.normalIndex_eq_signed_sum` constructs/computes a particular model field with exactly the required index. These are substantive proved model theorems, not assertions that an independently prescribed original Whitney section is that field.

`FiniteCorrectedOuterMark.fieldBoundary_homotopic_correctedParallel` gives a ONE-WAY complement homotopy after the explicit model hypotheses AND `hcount : signedCount ... = 0`. The comment expressly disclaims a framing comparison or ambient isotopy. That zero-count assumption cannot be inserted as the missing original conclusion.

`ActualIntegerFramingObstruction.actualIntegerFramingTarget_holds` constructs a genuine integer for an INDEPENDENT `sigma : ActualBoundarySection d S E`, internally constructs global real-linear coordinates and proves extension iff integer zero. It proves no equality of that integer with `correction sign`. Coordinate changes alone, or the ability to twist an arbitrary sigma's coordinates, do not identify the same prescribed sigma with a model zero-count field.

The actual original sigma is `ActualWholeWhitneyBoundarySection.prescribedActualBoundarySection B e he θ`; its values are literal quotient classes of the produced `actualFrontierLift`. The inspected `same_beta_whole_section_consumer` requires `EndpointCompatibility E`; the expanded original producer exposes the concrete forward-determinant-product < 0 condition. The finite plumbing/marked theorem does not silently produce this condition or a chosen θ. Even when θ is available, its integer value is not computed by the model sign-sum theorem.

## 4. First genuine hard leaf / specification readiness

The missing original theorem is an **actual relative normal-Euler / push-off self-intersection formula**, with the SAME beta/G/native orientation, the independently prescribed `sigma` above and its actual boundary collar. It must relate the genuine native signed intersections of a relative push-off to the integer of the actual quotient boundary section and twice the actual self-double-point signs. Only an independently justified zero of THAT relative intersection invariant would imply the corrected zero-count framing. A desired integer equality or zero-count certificate must not become an input merely to make this application work.

A faithful next contract must therefore first name/define the actual relative push-off and its native intersection sign sum. The inspected twelve-file interface set contains only the model `FiniteSignedCount.signedCount` and the original boundary integer; it contains no typed original relative self-intersection count connecting those objects. Thus I cannot honestly freeze a complete raw original correction theorem from these interfaces alone. This is a precise missing object/interface, not a claim that the classical mathematical theorem is open, or a projectwide proof-absence claim.

A useful exact next C4 investigation/producer boundary is: given SAME beta/G and an independently prescribed actual sigma, construct its ORIGINAL relative push-off in G's native thickening, retain the literal boundary section, classify all intersections with beta (normal-section zeros plus BOTH incidences per original double point), and prove the native determinant-sign transport to the existing finite model count. Current J is only a closed topological embedding; it does not by itself transport native derivative signs. Genuine native chart/frame compatibility or an already proved equivalent supplier is required. Check the existing oriented-plumbing/frame suppliers before implementing this leaf to avoid duplicating local sign calculations. Do not dispatch a vague “prove framing” task or a bare model-count restatement.

After that actual-count producer, use the existing boundary integer/degree machinery for the relative Euler formula, prove any required zero-count from actual geometry, and then construct the full parametrized attaching-collar comparison. A free global normal frame chosen to make sigma look constant is prohibited. Equality of winding yields an appropriate loop homotopy; it is still weaker than the full marked solid-torus/collar map required by the Casson seam.

## 5. Concrete honest disposition

- Raw-to-corrected reparametrization: existing definitions already suffice; not recommended as new work.
- Model winding + kink-sign count: already proved; no reimplementation.
- Actual original σ integer: existing independent-section invariant; retain its actual value, do not set it to zero.
- Original σ ↔ corrected attaching framing: **MISSING genuine geometric comparison**.
- New ready-to-run raw Lean target: **not fabricated** while the original relative-count object and boundary-incidence contract are unspecified.
- No global Whitney framing ±1, original zero framing, Casson standardness, DET or original theorem completion is claimed.
