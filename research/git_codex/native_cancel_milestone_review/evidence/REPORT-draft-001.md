# Native cancellation milestone review

**PASS for the exact local selected-pair node, under its visible raw inputs.** No defect requiring a foreign-source repair was found. This is an independent CLI3 semantic review of the specified cancellation assembly, using the authors' existing official Lean 4.35.0 kernel/std3/safety evidence. Human semantic confirmation is **NOT_REVIEWED**. The original four-dimensional topological Poincaré theorem remains **OPEN**.

Task: `CX-CODEX3-NATIVE-CANCEL-MILESTONE-REVIEW`; dispatch `review18ac5200b` is user-reported, not Git-inspected. This reviewer did not author the selected cancellation packets. Its preceding signed Whitney work is outside this review. The small common-height diagnostic below is reviewer-authored; its compilation is an assembly check, not a second independent review of that diagnostic.

## Exact accepted scope

On the literal `W = CappedCylinder (U : Set P)`, original `OriginalMorseData U g f₀ f₁` and an already supplied low `RawCancelPair g a b` give one cancelled height `h` with:

* `ModifiedWithin g a b h`, a genuine five-model MorseStrip and no critical point in the open band;
* native smoothness, compact sublevels and closed-band noncriticality;
* equality to original `g` on an **open** set containing both entire literal physical ends;
* the literal existing `OriginalMorseData U h f₀ f₁`, preserving both boundary functions;
* one homeomorphism from the original `{g=a} × [a,b]` onto the original `{g∈[a,b]}`, with new `h` as forward and inverse height coordinate, lower identity, exact old endpoint levels, and separate bottom/top membership equivalences;
* on either physical end, the pointwise formula `(H (x,t)).val = data.F.flow (a-t.val) x.val`, for every closed-interval parameter, including `a` and `b`.

The common-height diagnostic actually composes these properties for **one h**. It never identifies independent existential cancellation choices. The product is topological; no marked thick-handle/trace comparison is asserted.

The high-pair packet additionally passes for its own stated selected 5/4 pair and deterministic reversed-flow good-pair input. It proves cancellation, exact survivor/germ/index data and original Morse/end preservation in the original numerical window. Its frozen targets do **not** themselves promise the prescribed original-F product for high pairs; the product acceptance above is exactly the low `RawCancelPair` interface. The countable packet passes as conditional preservation for an already selected, disjoint, numerically locally finite family; no countable product gluing is inferred.

All these native interfaces use `P : Type` (Type 0). No outer universe transport is certified here.

## Raw inputs that remain visible

`NativeFiniteDisjointCancelTarget.lean:23` defines the actual `RawCancelPair`: original p/q, original D/F, ε>0, `F.nativeGoodPairAt`, old chart radius inequalities `r₀²<2ε` and `8ε<rm²`, and `g(p)+2ε<g(q)`. These are substantive geometric inputs, not selected by the Final. `NativeCommonEpsilonBridge.lean:56` defines good-pair as index 0/1 plus one actual q-arm in p's original basin and the other arm outside it. `NativeIndexZeroBasinTube.lean:30` uses nonnegative time under the actual F and the retained old chart/rm. No successful cancellation or desired modification occurs in that raw record.

The restriction target (`native_pair_restriction/source/NativePairRestrictionTarget.lean:44`) separately assumes `a≤a₁<a₂≤b`, both full selected R′ chart images inside the smaller open cut, and disjointness of every other old r₀-small chart image from the closed cut. Adjacency of critical values alone does not supply clearance for arbitrarily fixed old radii.

The high target (`native_high_pair_cancel/source/NativeHighPairTarget.lean:51`) assumes original chart indices 5 and 4, an original MorseStrip, good-pair on **the deterministic reversedFlow**, the old radius bounds and `-g(p)+2ε<-g(q)`. It does not produce arbitrary high pairs.

The countable Final (`cancel_original_morse_data/source/CancelOriginalMorseFinalTarget.lean:21`) retains Nat-indexed raw pairs, pairwise disjoint **closed** numerical windows, and numerical local finiteness. No all-pair selection, separation or scheduling theorem follows merely from that Final.

## Proof-body findings

| Issue | Actual checked argument and location | Finding |
|---|---|---|
| Same field and flow in transit | `native_cancel_chosen_transit/source/NativeCancelChosenTransit.lean:31` constructs SourceData/Transit from the original canonical parameters, retaining field/Φ by `rfl`. Existing actual `NativeBottomFinal` bottom/top producers fill the reach fields. | PASS; no new reach or stay hypothesis. The already passed bottom/top chain was reused, not duplicated. |
| Noncompact ends | `native_cancel_interior_badset/source/NativeCancelInteriorBadSet.lean:32` uses carrier plus both old closed small balls. Compactness makes the bad set closed; native chart interiority separates it from both physical ends. | PASS; neither entire end is assumed compact. |
| Genuine open tube | `native_cancel_end_tube_neighborhood/source/NativeEndTubeNeighborhood.lean:12` takes the complement of the closed projection of the orbit preimage over the compact time subtype `[-L,L]`. End invariance proves inclusion of every end point. | PASS; this is a compact-time projection, not an arbitrary infinite intersection of open sets. |
| Actual finite hit bound | `native_cancel_avoiding_transit/source/NativeAvoidingTransit.lean:94` and `:116` bound the actual chosen τ₀/τ₁ by `L=b-a`. First-hit strictness and trapping keep the whole pre-hit segment in the band; unit-rate integration contradicts a later first hit. Backward integration rebases the same flow. | PASS; the bound is not used circularly to assume avoidance until the hit. |
| Calibration identity | `NativeAvoidingTransit.lean:138` integrates to those actual hits. `native_relative_cancel_modification/source/NativeRelativeCancelTransit.lean:77` identifies `T.g x` with the old scalar profile and applies that profile's inverse. The outside-open-band branch is already literal identity. | PASS; `native_cancel_end_neighborhood/source/NativeCancelEndNeighborhood.lean:33` applies this to one open O and one calibrated T. |
| Native/five models | `native_relative_critical_swap/NativeFieldModelTransport.lean:24` changes the tangent coordinates on the identical W. Rate, criticality and smoothness are transported by the actual derivative/continuous linear equivalence. Native boundary uniqueness/completeness APIs use the native corner model. | PASS; fiveModel is the transported native model, not a claim that W is boundaryless Euclidean5. No Boundaryless W instance is introduced. |
| Original Morse/end record | `cancel_original_morse_data/source/CancelOriginalOpenEndsCore.lean:50` explicitly fills the existing literal record. Old smooth/proper/Morse fields of f₀/f₁ stay unchanged; the old three neighborhoods are intersected with the produced open equality set. Noncriticality uses germ equality; both original neighborhood product formulas transfer there. | PASS; `ActualMorseInputs.lean:22` is the original record, not a weakened surrogate. |
| Countable open equality | `CancelOriginalOpenEndsCore.lean:24` defines `Bᵢ=g⁻¹([aᵢ,bᵢ])∩Oᵢᶜ`, proves local finiteness and closedness of their union, and fixes every correction on its open complement. The literal finsum assembly is retained. | PASS; the single chosen family supplies local outputs, ambient preservation and the record together. |
| Compact sublevels | `CancelOriginalSublevels.lean:12` obtains an old global lower bound from a minimum on an actual nonempty compact sublevel. `:26` uses only finitely many windows meeting `[L,max L c]` to enclose each new sublevel in one old compact sublevel. Closedness then gives compactness. | PASS; properness is separately proved, not substituted for compact sublevels. |
| Exact survivors | `CancelOriginalAmbient.lean:101` rules out all closed-window critical points, treats endpoints by actual old/new regularity, and obtains neighborhood equality elsewhere. `:140` preserves the native index by germ congruence. Nondegeneracy and compact-set finite criticality follow for the same assembly. | PASS; the locus is exactly old native critical points outside the old open windows. |
| Core versus Final | `CancelOriginalMorseFinal.lean:20` really imports `NativeOpenEndPair.nativeOpenEndPairTarget_holds`; `:25` supplies it to the conditional Core. `CancelOriginalMorseConsumer.lean:25` passes the constructed record to the actual countable-Morse-input producer, retaining its explicit H/J/K controls. | PASS; no temporary open-end proposition remains in Final. |
| Negative dual | `native_negative_dual/source/NativeNegativeDualCharts.lean:69`, `NativeNegativeDualStrip.lean:73` and `NativeNegativeDualFlow.lean:51` construct the reversed chart, negative field and literal `F.flow(-t)`. `native_high_pair_cancel/source/NativeHighPairCancel.lean:65` cancels there and returns `h=-k` in the original window. | PASS; original W, radii and physical ends remain fixed. |
| Old-g compact sublevels | `native_high_pair_cancel/source/NativeHighPairPreservation.lean:71` proves `{h≤c}⊆{g≤max(c,b)}` and `:125` maps the same h to the old Morse record. | PASS; no compact sublevels of `-g` are assumed or inferred. |
| Unchanged restriction | `native_pair_restriction/source/NativePairRestrictionCore.lean:59` retains V, full charts/rm, support and rate. Other-center clearance supplies the missing unit/negative laws. `:95` copies all ten fields of F for all points and all times. `:157` proves basin/good equivalence by `rfl`. | PASS; this is a restriction of existing data, not existence of a chosen pair or cutoff flow. |
| Original end regularity | `cancelled_native_slab_product/source/CancelledEndRegularity.lean:63` and `:96` project actual old F curves to the respective physical ends. Original D's unit rate gives derivative -1, contradicting a critical end-function derivative. | PASS; regularity is derived, not a hidden boundary input. |
| Prescribed field and product | `prescribed_end_slab_product/source/PrescribedEndNeighborhood.lean:98` constructs the open old-unit region. `PrescribedFieldPatch.lean:90` patches normalized oldDV with an actual regular-band field using a compact smooth cutoff. It proves smoothness, compact support, tangency, global rate bounds and native completeness. | PASS; no desired field/completeness certificate is a Final premise. |
| Exact oldF, one H | `PrescribedSlabFlow.lean:51` confines the actual realization flow to the closed new band, applies prescribed field equality on ends, then native uniqueness on the open interval anchored at its midpoint and continuity at both endpoints. `:89` retains old F in the same product witness. | PASS; this proves old F on the required segments, without assuming globally linear old height outside the band. |
| Literal old carriers | `PrescribedSlabFinal.lean:30` uses exact ModifiedWithin singleton/Icc preimage equalities and identity maps of W points. `:78` internally constructs the cancelled height/field and product. | PASS; new height h is not confused with the old g coordinate in the interior. |

Paths abbreviated in this table are under the explicitly named author scopes in the task. Full absolute paths, final source SHA256 values and exact successful receipts are in `evidence/source-receipt-bindings.json`. The direct native uniqueness/slab-rate/completeness/product APIs were read only where needed for boundary and confinement questions; no dependency-library census or rebuild was performed.

## Receipt evidence and the one diagnostic

The read-only evidence check matched **61 selected current source files** to their successful actual compiler receipts, source snapshots, logs, saved environments and scoped objects. `evidence/import-resolution.json` records **117** selected import/audit-module resolutions against those saved environments, including compilation-before-gate ordering. These counts are evidence inventory, not a measure of theorem completion.

| Selected packet | Exact existing successful gate | Owned count |
|---|---|---:|
| Open ends and required four suppliers | `codex-desk/native_cancel_end_neighborhood/build/AuditNativeCancelEndNeighborhood-001.json` | 59 cumulative |
| Original Morse preservation | `codex-4/cancel_original_morse_data/build/AuditCancelOriginalMorse-001.json` | 57 |
| High pair | `codex/native_high_pair_cancel/build/AuditHighPair-001.json` | 56 |
| Actual negative-dual supplier | `codex/native_negative_dual/build/AuditNegativeDual-001.json` | 146 |
| Restriction | `codex/native_pair_restriction/build/AuditPairRestriction-001.json` | 61 |
| Cancelled old-carrier slab | `codex-2/cancelled_native_slab_product/build/AuditCancelledNativeSlab-001.json` | 37 |
| Prescribed-end slab | `codex-2/prescribed_end_slab_product/build/AuditPrescribedEndSlab-001.json` | 67 |

The gates enumerate declarations by actual module provenance, include private/generated declarations, collect transitive axioms and reject owned axioms, unsafe, partial and implementedBy declarations. Allowed axioms are only `propext`, `Classical.choice`, `Quot.sound`. The actual gate source and corresponding successful log were checked. No old gate was rerun.

The supplied packets retain **33 failed compiler attempts**. Seven of those logs print `sorryAx` after an unsuccessful elaboration. Every such receipt has nonzero exit, is recorded as **FAILED / not accepted**, and has a retained attempted source and log. Every selected current source has a later successful matching receipt and a successful std3/safety gate. In particular the actual negative-dual Final is **Final002**, not failed Final001. AvoidingTransit's Target002 only renames unused binders relative to Target001; it does not change its proposition. All foreign drafts and logs were left untouched.

One concrete assembly uncertainty justified a tiny owned consumer: the product Final returns h without explicitly returning OriginalMorseData. `source/SameHeightDiagnostic.lean:21`, theorem `Poincare4D.NativeCancelMilestoneReview.same_height_original_data_and_prescribed_product`, preserves that literal record for **the product Final's h**, using the existing window/germ helpers. It keeps the same prescribed product witness and adds no raw hypothesis.

Only this consumer and its own gate were compiled:

* `build/SameHeightDiagnostic-001.json`: exit 0, zero warnings;
* `build/AuditSameHeightDiagnostic-001.json`: exit 0, all one owned mathematical declaration, std3/safety PASS.

Both use `environment/build.py`, official **Lean 4.35.0 Release**, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, with a 240-second / 5 GiB RSS watchdog and finite heartbeats. Both preserve source, environment, command, log and object bindings; no timeout or local failed build occurred. This reviewer-added theorem does not upgrade the scope to normalization or a global product.

The authors disclose older inherited API receipt limits: the legacy RelativeGradientFlow object has no matching current-source build receipt in its old bank; the older static-field receipt lacks a historical object digest. Their inherited API/provenance evidence and the new consumers' actual kernel use are retained. This review does not invent missing historic bindings or claim a clean-source rebuild of those libraries. It reads their actual relevant source APIs and reuses the current selected consumers/gates.

## Residual and handoff

No repair request is needed for the frozen targets reviewed here. **OPEN**: producing arbitrary low/high selected pairs and compatible chart clearance; same-index avoidance and all-pair scheduling; full index normalization and a geometric 2/3 presentation; immersed/framed/embedded Whitney disks, Whitney moves, DET and required Casson realization; marked handle/trace comparison and protected gluing; proper infinite assembly and the final global same-W product. The already passed original bottom/top/modification producers are not reopened.

This review supplies no theorem about arbitrary original input satisfying the remaining raw geometry. It certifies the local selected-pair result and the stated conditional preservation interfaces. Human semantic confirmation remains NOT_REVIEWED.

Formal machine handoff: `REVIEW.json`; exact reused source/receipt evidence: `evidence/source-receipt-bindings.json` and `evidence/import-resolution.json`; actual new diagnostic receipts: the two `build/*-001.json` paths above; review plan: `PLAN.md`. All writes are in this new exclusive scope. No Git, models, push, foreign-source edits or coordination edits were used. The coordinator commits the packet.
