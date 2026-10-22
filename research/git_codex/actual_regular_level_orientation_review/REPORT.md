# Actual regular-level orientation — scoped independent review

**Verdict: PASS for the frozen O-W/O-X targets and their actual-original consumer.** No concrete mathematical defect found.

Immutable author snapshot: `af8b35bac60771a1757f88f164fe63ef8692a54e`, scope `codex/research/git_codex/actual_regular_level_orientation`.
Reviewer did not author these proof modules or the referenced orientation infrastructure. The review read the frozen targets, all six mathematical modules, audit source, directly relevant native-level/field/realization suppliers and orientation definitions. No new Lean invocation or dependency-bank rebuild was made.

## Mathematical interfaces

Names in this table belong to `Poincare4D.ActualRegularLevelOrientation`.

| Interface | Verdict | What the existing proof actually establishes |
| --- | --- | --- |
| `actualCappedOrientationTarget_holds : actualCappedOrientationTarget` | PASS | Starting from explicit original `oP`, derives the interval orientation through the actual derivative of its inclusion in ℝ, forms the genuine product orientation, then restricts to literal `CappedBoundary.cappedOpen U` with its native atlas. |
| `exists_actual_level_normal` | PASS | Uses the original proper-slab field at **a=b=c**, not a new regular interval. Produces a genuine tangent-bundle continuous family `ν(w)(a)=(-a) • V(w.val)` with canonical real `dg(νa)=a`. |
| `actualRegularLevelOrientationTarget_holds : actualRegularLevelOrientationTarget` | PASS | Uses exactly `actualFullLevelSmoothChartedSpace` and its existing manifold instance. Actual inclusion derivative kills `dg` and is injective; applying `dg` recovers the normal coefficient, and dimension `1+4=5` proves the actual split map bijective. Existing general-boundary-model orientation transport gives the required level orientation. |
| `expanded_raw_orientation_consumer` | PASS | Keeps original `g`, compact-sublevel assumption and all three native/end regularity conditions, without assuming a normal, level orientation, boundaryless W or a cylinder product. |
| `original_morse_orientation_consumer` | PASS | Uses `OriginalMorseData.smooth/sublevels` and literal bottom/top baselines; the regularity conditions are transported from the actual `RegularAt` triple. |
| `actual_original_orientation_from_realization` | PASS | Constructs `P ≃ₕ W` from the original bottom retraction/deformation and transfers **known simple connectivity of target W to source P**. This supplies `oP`; the same realization/function/level then enters the orientation theorem. |

### Native structure and normal-field checks

The capped cylinder remains the actual open subtype of `P × unitInterval`. O-X installs the already proved `actualFullLevel_isManifold` for its existing atlas; this is an internally supplied instance, not a new mathematical premise or replacement atlas.

`exists_actual_native_regular_slab_field` has no `a<b` premise. For the singleton slab, `g x ∈ Icc c c` means `g x=c`. Actual end regularity implies the ambient derivative is nonzero there, including physical boundary points. The produced smooth bundle field has `dg(V)=-1`; real linearity and the canonical `NormedSpace.fromTangentSpace` identification give `dg((-a)•V)=a`. Bundle continuity is derived from smooth scalar multiplication of the actual section, not pointwise choice.

The orientation supplier definitions express locally constant chart readings of actual tangent-space orientations. `ambientSplitSmoothOrientation` transports these through the actual complementary frame and derivative; it is not a predicate declaring a desired orientation successful.

### Correct original homotopy direction and honest inputs

`originalBottomHomotopyEquiv` has source **P** and target **W**. Its inverse is `R.bottom_retraction`; `R.bottom_retracts` supplies one inverse law and the reversed actual bottom deformation supplies the other up to homotopy. Thus known `[SimplyConnectedSpace W]` legitimately yields `[SimplyConnectedSpace P]`. No assertion that the original compact four-manifold M is contractible appears, and no simple-connectivity assumption on the four-dimensional level is introduced.

The strongest endpoint still explicitly consumes an existing `OriginalRealization U` and a genuine original `RegularAt` value. This review does not newly certify the entire prior smoothing/Morse-realization producer. The output is **existence of an orientation**, not agreement with an independently prescribed orientation/sign convention in a separate consumer.

## Accepted compiler and provenance evidence

- Official **Lean 4.35.0** accepted receipts; all **7 owned source/snapshot/log/object bindings** match the immutable author snapshot/current files.
- Gate scans with exporting disabled: **32 owned declarations**, including **15 internal/generated**, **0 private**. This count includes the safe audit module's one descriptive string declaration; it is not a claim of 32 mathematical lemmas.
- **210 declarations** from **15 unchanged locally compiled reference modules** are separately included in the same safety gate. All 15 source snapshots and objects match their successful receipts.
- Exact transitive axiom union: `propext`, `Classical.choice`, `Quot.sound`. New axioms, unsafe, partial and `implementedBy` declarations are rejected.
- Frozen O-W/O-X types precede proof builds and are unchanged. The two `...Target_holds` declarations have those types explicitly; the audit asserts the exact named consumers exist. It does not separately run a `Meta.isDefEq` check against the expanded consumer, whose literal binders and proof application were checked here.
- **3 genuine accepted owned warning headers**, **0 accepted reference warnings**, **0 accepted errors**. The warnings are one unused raw-target binder and two unused included section-variable warnings.
- All **27 compiler attempts**, including **4 failures**, remain source/log-bound. The failed first consumer attempt emitted a `sorry` warning during exit-1 elaboration recovery; final accepted objects have no `sorryAx` dependency.
- **24 named first-resolution suppliers** and **17 task source pins** checked. The `CappedBoundary` first-resolved object is an explicit one-import reexport; its canonical defining source has the same non-import body as the task-pinned legacy source. Different object hashes are not falsely equated. The selected original-realization source matches the named peer source.
- The author's manifest contains 133 regular files; 112 source/receipt/metadata files are committed and ignored objects remain local. The host's full-manifest validation is reused; this review checks selected accepted bindings rather than repeating a full manifest/dependency-bank audit.

Historical supplier receipts sometimes omit compiled-object hashes. Current first-resolved objects are pinned and source-matching successful receipts are retained; no stronger historical-object identity is fabricated. The task launch typo `8368bad` is explicitly corrected to `fa7d8c5f63c1bcf59383d0b8b5cd540409d689a8` in the task/provenance records.

The 240-second subprocess watchdog is real. The largest recorded RSS is 4,368,760,832 bytes, checked **after exit** against 6 GiB; there is no claimed enforced live RSS cap. Three failed administrative provenance checks are also preserved before the successful alias check.

## Scope limits

No gap remains in the exact frozen O-W/O-X contract reviewed here. Generic **hsub-free** orientability, same-G sign integration, signed standard finite-pair/outer-boundary matching, prescribed Whitney framing zero, DET, geometric cancellation, proper product recognition and the complete four-dimensional topological Poincare theorem are **not proved by this packet or this PASS**.

`REVIEW.json` binds the source/receipt/object evidence, actual warning counts and explicit limitations.
