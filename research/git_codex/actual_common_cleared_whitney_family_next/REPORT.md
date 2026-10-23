# Common cleared Whitney family: exact next interface

Status: **AUTHOR VERIFIED — COMMON NATIVE WORK-REGION / EXACT RAW / ALL-OWNED STD3 AND SAFETY PASS**.
Original finite-family geometry and the original weak-move family assembly remain unproved.
This began as a bounded source-level consumer/producer lookup. Root then explicitly
assigned its nearest finite native work-region proof to this author. It is not
an independent audit of the whole supply chain. Earlier single-disk transports
and boundary APIs include this author's work. No supplier was rebuilt.
`AUTHOR_ASSIGNMENT.md` records the author transition and `SPEC_CORRECTION.md`
records a corrected Lean precedence error in the initial statement.

## Actual finite consumers

`Poincare4D.CoreReembedding.FiniteWhitneyCancellation.exists_finite_moves`
(`research/core_reembedding/FiniteWhitneyCancellation.lean:44`) takes ONE set
`S`, ONE moving map `f`, `d : ι → BoundaryData S f`, and pairwise disjoint
**source** ranges `range (d i).patch`. Its endpoint formula is exactly

```lean
G (1,x) ∈ S ↔ (∀ i, x ∉ range (d i).patch) ∧ f x ∈ S
```

Auxiliary disk images need not be pairwise disjoint. Calling the current
original single-disk theorem separately for each i chooses `cleared_i`; these
cannot supply `d : ι → BoundaryData (range commonCleared) moving`.

`exists_single_intersection` at line 117 additionally requires

```lean
hlast : ∀ x, ((∀ i, x ∉ range (d i).patch) ∧ moving x ∈ S) ↔ x = p
hprotected : ∀ x ∈ A, ∀ i, x ∉ range (d i).patch
```

Those premises are not consequences of `exists_finite_moves`. Neither theorem
asserts the endpoint moving map is immersed, embedded, or an ambient isotopy.
They therefore do not close embedded Whitney disks, DET or handle cancellation.

## Already proved reusable common producers

1. `Poincare4D.ManifoldArcRealization.Noncompact.FiniteFamilyDiskClearing.exists_finite_family_regular_clearing`
   (`research/manifold_arc_realization/NoncompactFiniteRegularClearing.lean:28`)
   outputs ONE g, every disk's open-image disjointness, every disk's Position,
   a relative homotopy, pointwise protection, complete family BoundaryAgreement,
   and ONE `RegularStep P f g`. It does not assume ambient compactness. Its
   genuine working model must be boundaryless; native `JFour` is not declared
   boundaryless. It requires a metric on that work region.
2. Its engine `NoncompactFiniteFamilyDiskClearing.exists_family_step` (:26)
   and `exists_finite_family_clearing` (:167) decrease the total finite hit set.
   The move is constructed in `(otherDisks δ i)ᶜ`; the induction preserves all
   other disks and the whole family boundary, rather than merely composing
   unprotected singleton clearing. Reuse this engine.
3. `ActualInteriorClearingPushforward.original_clearing_pushforward`
   (`actual_interior_clearing_pushforward/source/ClearingPushforwardMain.lean:35`)
   is ALREADY arbitrary finite ι. It returns that same g to the original X,
   with all-family clear/fiber/germ/regular-homotopy statements.
4. `ActualClearedBoundaryImageGerm.boundaryAgreement_ambient_germ`
   (`actual_cleared_boundary_image_germ/source/BoundaryImageGermCore.lean:61`)
   is ALREADY arbitrary ι. Complete family BoundaryAgreement gives a single
   open neighborhood of all boundary values with full source-fiber equality.
5. `NativeInteriorWorkingRegion.nativeFiniteWorkingRegionTarget_holds` is
   already proved. The existing single-disk use is
   `NativeCompactDiskWorkingCore.lean:39`. Its actual compact set is
   `range δK ∪ range fI`. Replacing that by a finite union is the nearest
   missing common native work-region producer, not a new metric theory.
6. `ActualInteriorPositionTransport.injectivePositionTransportTarget_holds`
   constructs the lifted Position, retaining actual start/exit source charts.
   It can be used for every i once the same V/fV is supplied.
7. `ActualClearingNormalDataPushforward.normalData_openEmbedding`
   (`NormalDataPushforwardCore.lean:83`) retains actual double-point charts and
   complete fibers on return to X. It does not assume successful normal data
   on the returned g.
8. `ActualNativeBoundarySourceControl.nativeBoundarySourceControlTarget_holds`
   (`actual_native_boundary_source_control/source/NativeBoundarySourceControlCore.lean:14`)
   ALREADY builds a native patch in any prescribed open source neighborhood
   containing the whole arc, retaining its exact pointwise representative.
   Its existing author verification says AUTHOR_VERIFIED. No rebuild here.

The existing legacy Euclidean endpoint-to-boundary adapters
`WhitneyBoundaryConsumer.exists_boundaryData_and_move_of_family_clearing`
(`research/whitney_boundary_consumer/ClearedBoundaryTransfer.lean:65`)
and its parameterized variant are specifically FourSpace maps and have
explicit global coordinate/clean-column hypotheses. They illustrate the
correct common-g quantifier order but do not replace the new native original-X
assembly.

## Exact missing family geometry

The actual shared definition is
`ManifoldArcRealization.FiniteFamilyDiskClearing.FamilyPosition`
(`ManifoldFiniteFamilyDiskClearing.lean:75`). Beyond each individual Position,
it requires

```lean
∀ i p, p ∈ interiorHits f (δ i) → δ i p ∉ otherDisks δ i
```

The finite clearing also explicitly consumes

```lean
hcross : ∀ i j, i ≠ j →
  {z : ℂ | ‖z‖ < 1 ∧ δ i z ∈ δ j '' closedBall 0 1}.Finite
hqother : ∀ i, δ i (q i) ∉ otherDisks δ i
```

All refer to the SAME selected disks. `originalRelativeMixedPositionTarget_holds`
(`actual_original_mixed_position_assembly/source/OriginalMixedPositionMain.lean:10`)
is genuinely proved with no extra original assumptions, but it prepares ONE
beta relative to ONE fixed sphere. Its `originalInteriorSheetPosition`
(`OriginalMixedPositionTarget.lean:29`) gives finite transverse sphere/disk
hits and unique disk preimages there. Its mixed-triple producer excludes two
parameters of that SAME beta meeting the fixed sphere. It does not quantify
distinct disk labels i and j. “Finite mixed preparation” here means finite
coincidence/perturbation data, not a proved simultaneous multi-disk producer.

No consumed theorem in the checked native preparation/finite-clearing paths
supplies the cross-disk conditions from the original multiple protected
collars. A family preparation must retain EACH same collar's open frontier germ
(shrinking the retained collar neighborhoods where necessary) while producing
inter-disk finite crossings and exclusion of one fixed-sheet
point lying on two different disks. Pairwise disjoint disk interiors are not
required and must not be silently assumed.

`hqother` need not be a separate hard geometric construction: if (a) the
above family no_triples holds, (b) the complete disk boundaries are pairwise
disjoint, and (c) each δ_i(q_i) is in range f, then a preimage in another closed
disk is either interior (contradicts no_triples for that other disk) or on its
boundary (contradicts boundary disjointness). This is a proof plan, not a newly
proved theorem. The original signed finite arc/filling construction already
produces pairwise disjoint complete Circle boundaries:
`SignedWhitneyFillings.signedWhitneyFillingsFinalTarget_holds`,
`codex-3/research/git_codex/signed_whitney_fillings/source/SimultaneousSignedWhitneyFillings.lean:19`.
Its matching to the later selected ProtectedGenericDisk/roundDiskMap family
must retain those same boundary traces; fresh independent choices are invalid.

## Same-witness per-disk adaptation still needed

`originalCleanColumnsPackage` (`OriginalCleanColumnsPackage.lean:139–143`)
currently calls `originalClearedBoundaryChartTarget_holds`, which selects Bnew,
alpha and cleared. `OriginalNativeBoundaryDataCore.lean:38–46` calls that
package. Repeating this full theorem for each i is the precise wrong step.

After the common clearing, specialize its family BoundaryAgreement to each
single original δ_i and reuse actual arbitrary-cleared downstream suppliers:
`originalNativeCleanColumnsTarget_holds` is already called with explicit Bnew,
alpha, cleared and agreement (`OriginalCleanColumnsPackage.lean:144–147`);
`halfDiskClearingTransportTarget_holds` and the existing full-boundary chart
constructions then feed the native bands. Preserve the SAME per-i Bnew/alpha
and common cleared throughout. The post-clearing assembly has to be exposed
without rerunning the original clearing choice. Its clearing premise is valid
ONLY when supplied by the common producer, not appended to the final original
theorem as a new successful input.

Source separation is a distinct, mostly topological glue obligation. The
existing simultaneous original-sheet arcs are pairwise disjoint; their compact
source traces admit separated open neighborhoods in the source sphere. Feed
those into the proved source-control API. Merely knowing each patch lies in
its own cM.source does not prove the different patch ranges disjoint.

## Additional actual single-intersection obstruction

Current finite regular clearing preserves disk boundary fibers/germs, NOT all
fibers over the entire moving sphere. Thus it does not by itself transport the
old algebraic-pairing intersection ledger to `range commonCleared`.
New intersections of commonCleared with the moving sphere away from selected
patches have not been ruled out by the checked theorem. This prevents deriving
`hlast` solely from the original matching.

The real lower-level reusable input exists:
`ManifoldArcRealization.Noncompact.exists_manifold_protected_unit_disk_clearing`
(`NoncompactProtectedUnitDiskClearing.lean:30`) accepts an arbitrary closed Q,
finite open-disk hits with Q, and start/exit outside Q. It constructs the whole
moving trace in Qᶜ. A strengthened family induction using
`Q = otherDisks δ i ∪ range moving` is a possible next implementation, provided
actual original geometry supplies the two finite-hit and endpoint/no-triple
conditions. Current family induction hardcodes only `otherDisks δ i`; its
existing proof must not be credited with the stronger obstacle conclusion.
This report neither proves that strengthened theorem nor assumes its success.

## Minimum executable next contract

`source/CommonNativeFamilyWorkingTarget.lean` freezes
`Poincare4D.ActualCommonClearedWhitneyFamilyNext.commonNativeFamilyWorkingTarget`.
It is the finite-family extension of the already proved single-disk native work
region, on original X and compact source N, retaining every closed disk and its
germs. Output includes cross-disk whole closed-source equality iff. It adds no
metric, countability, work-region, successful lift, common cleared map or
BoundaryData premise. It covers an empty finite index type too.

The initial statement-only Target001 had an implication/iff precedence error
in its last clause. Target002 adds explicit parentheses, was compiled and
frozen before the successful proof; Core001 is retained as failed evidence.
Current receipts Target002, Core002 and Raw001 are actual exit 0 with zero
warnings on official Lean 4.35.0 and standard three axioms. The exact current
proof is `commonNativeFamilyWorkingTarget_holds`; its expanded original
consumer is `actual_common_native_family_working_region`. The owned gate is
running; final status is recorded in VERIFICATION.json when it passes.

Construction implemented by the author after root assignment:
1. Use one compact union `range fI ∪ ⋃ i, range δKi` and the existing
   `nativeFiniteWorkingRegionTarget_holds` once.
2. For each i use the existing open target radius and source-saturation
   producer, preserving the whole closed unit disk and its neighborhood germs.
3. Lift every δ_i into that same V; lift f only once. Reuse the existing rank
   transport proof and derive cross-disk equality using the common injective
   inclusion.
4. The still-unproved following common native clearing assembly consumes this
   producer plus the existing finite regular clearing and pushforward. Its
   geometric hcross/no_triples/q-other premises must remain explicit pending
   a real original finite-family preparation proof.

This closes a real native-space interface. It does not close original family
preparation, moving-sphere protection, finite weak cancellation, embedded
Whitney disks, DET, arbitrary Casson standardness or the full theorem.
