# Same original finite disk family: full closed-lens coincidence pairs become finite

The actual result is `Poincare4D.ActualOriginalFamilyCrossPreparation.originalFamilyCrossPreparationTarget_holds`, imported from `OriginalFamilyCrossCore`. It constructs a final family of protected generic disks of the SAME dependent types `ProtectedGenericDisk (C i) (F i) (N i)`. For every distinct pair of indices, the set of ALL parameter pairs in the two original complex closed lenses having the same image is finite. It also proves the directional source-hit finiteness, whole-disk avoidance of every other fixed original boundary, whole-disk avoidance of every other final frontier, and every frontier point avoiding every other whole final disk.

The original TubeArcData, C, F, N, ambient X, normal products, and arc clocks remain fixed. Each final beta agrees with its original beta on an open neighborhood of the whole original frontier and is a RelativeReplacement in the complement of the closure of that neighborhood inside the original open lens. The neighborhood lies inside both original and final protected K interiors. Each final object retains all fields of ProtectedGenericDisk by its actual dependent type.

## Exact frozen inputs and producer consumption

The full target is frozen in `source/OriginalFamilyCrossTarget.lean`, SHA256 `ae1e5ee3dd2b7bc923c71444d4929def35fe020c940f1354fdcce70084e7149d`. Its Target001 official compilation preceded proof development. Inputs are the original finite protected-disk family on the SAME original normal products and the pairwise disjoint original circle images. No cross-finiteness, replacement, successful compact residual, C-subset-U, or mixed no-triples conclusion is assumed.

The pairwise original circle separation is the exact input already supplied by the original signed boundary producer when its selected arcs are used. Packet 7217b3c6 includes the direct raw signed consumer with that SAME-arc compatibility explicit; this packet does not reselect arcs or claim compatibility with arbitrary unrelated TubeArcData. Its proof actually calls 7217's original family boundary-avoidance theorem to initialize the induction with full closed-lens images avoiding all other fixed original circles.

## Exact sphere parameter and the overshoot issue

A general compact-plane sphere cover from 60e00ac7 supplies containment of K in its range. Such containment alone cannot justify old-intersection movability at every sphere parameter: the covering map can hit points outside K. We do not replace containment with equality or use that old larger cover as an exact cover.

The new concrete `lensSphereParameter` has the actual range equality

`range lensSphereParameter = planeCoordinates ⁻¹' lens`.

It uses two coordinates of the canonical `CellBoundary 3`, applies the existing globally smooth transition into [0,1], and then the existing square-to-lens polynomial `(u, v * u * (1-u))`. Smoothness follows from the canonical sphere inclusion and these smooth maps. The reverse range inclusion uses the existing surjectivity of squareLens, the intermediate value theorem for smoothTransition, and an explicit point of the unit sphere whose first two coordinates lie in [-1/4,1/4]. This is a cover of the entire SAME original closed lens, including its frontier, with no additional target parameters. It is a source parameter cover; no new geometric sphere in X is invented. ExactLensSphereParameter002 proves both smoothness and the range equality.

## Actual one-disk step

For the current family B and chosen index k, `prepare_one_original_family_disk` uses 48a4's original compact-obstacle residual theorem against every other current WHOLE closed lens. Existing full-disk/other-original-boundary avoidance gives the frontier-avoidance input in the correct reversed direction. The resulting residual data supplies actual old-hit movability into the permitted open lens minus the protected neighborhood closure. The whole compact lens is not assumed to lie inside this move set.

The finite family of fixed smooth sphere maps consists of each other actual disk composed with the exact lens cover and both original smooth target boundary branches composed with the exact [0,1] sphere parameter. The exact range equalities ensure every relevant sphere value lies in the existing legitimate original disk or boundary image. Hence the original residual theorem genuinely proves movability for every old coincidence.

The 1f926 movable finite-sheet producer then constructs one actual replacement beta, retaining its original generic-disk properties and making it natively transverse to all these fixed maps. `protected_disk_of_actual_replacement` packages this beta into the SAME original C/F/N type with the required open frontier germ. The rank-exclusion result 8f8139b4 for actual target curves recovers avoidance of both other boundary branches. The existing native mixed-coincidence finiteness theorem and exact lens coverage prove finiteness of the whole original parameter-pair set. Coordinate swap and projection give the reversed pair and directional hit conclusions.

## Finite recursion and preserved conditions

The induction over a finite set t stores a complete current family, the original-to-current open-frontier agreement and RelativeReplacement for every index, full-current-disk avoidance of every other fixed original boundary, and pair finiteness for every two processed indices in t.

Inserting k changes only the dependent family entry k. All previous processed-pair maps remain literally unchanged; the new one-disk step provides pairs involving k in either order. The new protected neighborhood at k is the intersection of the old and new neighborhoods. The relative replacements compose, and monotonicity puts their union of permitted supports inside the open lens minus the closure of the intersection. At the finite universal set this gives every distinct pair. The exact frontier image identity from 7217 turns fixed-circle avoidance into actual final-frontier avoidance and the all-frontier-point other-disk exclusion.

## Downstream boundary

This supplies the cross-finite and boundary-separation components on the WHOLE original lens, stronger than just finiteness of image intersection points. It does not by itself supply all hypotheses of a5afa4b9 `NativeProtectedFamilyTarget`. That consumer uses literal original round-disk source maps and requires their complete Position/exceptional-fiber data, surface/two-disk mixed no-triples, and protected Q geometry. The lens-to-round source transport must retain the literal chosen maps when assembled; it is not silently replaced by a smaller disk. Mixed no-triples remains an independent next obligation. No all-family clearing, pairwise disjoint whole disks, embedded Whitney theorem, DET, or original Poincare completion is asserted.

The exact sphere parameter is an explicit nonempty construction, and the one-disk and finite-induction proofs have genuine geometric producer calls. The family theorem is conditional on the displayed original protected family and original circle separation; this packet does not claim a new independent resident realizing every upstream original family field. No new independent semantic acceptance is claimed: the present checks are the author's mechanical gates.

## Actual evidence

The seven final modules are Target001, ExactLensSphereParameter002, Algebra001, Step002, Core002, Raw001, and Audit001. All exited 0 with zero warnings under official Lean 4.35 and the inherited 240-second / 5-GiB watchdog. Both full frozen proposition bodies are copied literally in Raw. The audit proves kernel Target/implementation/Raw type equality and checks ALL17 owned declarations, private0/generated3, for only propext/Classical.choice/Quot.sound and no owned axiom/unsafe/partial/implementedBy declaration. The three failed development attempts (cover001, Step001, Core001) and their unchanged logs/snapshots remain in build history. They were elaboration/API issues and are not counted as successes.

The existing supplier objects and bounded wrapper were reused. No supplier source, supplier object, or foreign scope was modified or rebuilt. SOURCE_PINS.json records the principal real source commits and resolved objects. VALIDATION.json binds final sources, logs, objects, environment, exact raw equality, and audit counts. The frozen target is unchanged.
