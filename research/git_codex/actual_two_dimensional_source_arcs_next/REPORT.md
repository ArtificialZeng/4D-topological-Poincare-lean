# Two-dimensional source arcs and protected restricted normal disk

The approved producer is now implemented and author-compiled. `TwoDimensionalSourceArcsCore-002` proves the exact frozen `twoDimensionalSourceArcsTarget`; the complete literal Raw and the nonempty actual-sphere resident also compile. All nine final modules passed official435 with zero warnings. The all-owned gate is ALL18 / private0 / generated3, with exact Target/Main/Raw type equality, standard-three transitive axioms and safety PASS. This updates the bounded investigation below; the original larger fixed disk is not asserted to be protected.

## Compiled API and actual consumer

Import `TwoDimensionalSourceArcsMain`, namespace `Poincare4D.ActualTwoDimensionalSourceArcs`, theorem `twoDimensionalSourceArcsTarget_holds`. Its target was frozen before Core with source SHA256 `09bacf9d4685aff6d6883406eb5849a1f7ffbc92d72590c748871572418e2da8` and official `Target-002` compilation.

- `ProtectedSphereNetwork.sphere_network_avoiding_point` actually calls the existing sphere network on `Option ι`, using one fresh dummy pair with endpoint p, and discards it. Smoothness, all-real derivative injectivity, all-real injectivity, exact original endpoints, full-range pairwise disjointness and avoidance of p are retained.
- `RestrictedNormalSourceDisk.restrict_normal_disk_avoiding` uses continuity of the SAME σ at the SAME center. It chooses `a' = min a (ε/2)`, constructs the inclusion of physical closed disks and composes the SAME σ with it. The SAME c and dual satisfy the original literal formula at every point of the smaller disk. Its WHOLE image lies in the compact-arc complement.
- The target's final clause identifies every actual chart `sourceArc b_i` with the exact affine-clock image `γ_i '' Icc 0 1`; it exports the pairwise separation and whole protected image avoidance required by a355.
- Import `TwoDimensionalSourceArcsConsumer` for `protected_source_neighborhoods_of_same_clock`. It transports those source sets through any FIXED source homeomorphism (in particular the original `cellBoundary3Sphere.symm`), preserves the whole protected set, and actually constructs the pairwise disjoint open P_i using the existing finite compact neighborhood producer. These P_i are precisely admissible source controls for B's fixed-cleared producer; no additional normality or 4D source hypothesis is added.
- `TwoDimensionalSourceArcsResident` constructs nonempty Unit endpoint data on the actual sphere, a genuine radius-one normal disk, and an actual product/stereographic ambient partial chart, then applies the producer. This checks satisfiable original geometric inputs; it is not evidence that the remaining original finite-family geometry has been assembled.


The required unprotected two-dimensional smooth disjoint network already exists. No new four-dimensional arc theorem is needed. The new producer constructs arcs avoiding the retained point and explicitly restricts the original normal disk to a smaller positive radius whose whole image avoids the compact arcs. This is suitable for an upstream existential assembly; it does not prove avoidance of an arbitrary fixed unchanged normal disk.

## Existing producers and fields

- `codex-4/research/git_codex/smooth_disjoint_sphere_arcs/source/SmoothSphereNetwork.lean:13`, `Poincare4D.SmoothDisjointSphereArcs.smooth_sphere_network`, takes only finite `Idx`, an endpoint map `e : Idx ⊕ Idx → SphereTwo`, and `Injective e`. It returns smooth `γ : Idx → ℝ → SphereTwo`, injective manifold derivatives at every real parameter, global injectivity, exact endpoints at 0 and 1, and pairwise disjoint entire real-line ranges. This is the actual unit sphere in Euclidean three-space, hence a TWO-dimensional source manifold. Source commit `bc2efac516665fcafdade8b31a98cf18fc8fecfc`; existing official435 receipt `SmoothSphereNetwork-002.json`, source digest `7343f2148f612370e83c95e45edcf5e2c357f6a4e81a0531af526b43ab34c67e`. Existing author ALL98 is evidence of the supplier, not a new independent review here.
- `SmoothOriginalSheetPairs.lean:17`, `smooth_sheets_of_endpoint_enumeration`, transports two such networks through the SAME original smooth injective regular maps `f,g`. Its input endpoint enumeration covers the entire intersection. It returns `SmoothCleanArcPair`s with `SphereSheetArcConclusion` AND `Pairwise Disjoint (boundaryTrace ...)`.
- `SmoothMatchedSheets.lean:17`, `smoothOriginalSheetsTarget_holds`, applies `finite_matching_representatives` to a fixed-point-free involution on the ENTIRE finite `range f ∩ range g`, and preserves that disjoint-boundary conclusion. It pairs every intersection; it cannot directly model an odd intersection set with one retained point. A separate enumeration of the cancelled endpoints plus retained point is needed in that application.
- `codex-3/research/git_codex/clean_sphere_arcs/source/CleanSphereArcsTarget.lean:36`, `SphereSheetArcConclusion`, stores only one pair's endpoints, sheet membership, and interior avoidance of the full intersection. It contains no cross-pair disjointness.
- `codex-3/research/git_codex/whole_whitney_collar/source/WholeCollarTarget.lean:40`, `TubeArcData`, likewise stores a SINGLE pair, original endpoint source points, transversality and same-sheet formulas. It has no finite-family disjointness field and no protected-source-disk field.
- The current `actual_original_native_boundary_data/source/OriginalNativeBoundaryDataTarget.lean:40` takes this single-pair data. Its fixed source chart clock is `cM.symm (t:ℂ) = gammaR ((t+1)/2)` for the full closed axis. Its reflection fixes every real number. Consequently the source arc of the reflected chart is precisely `gammaR '' Icc 0 1`. A finite adapter retaining the original `boundaryTrace` disjointness can prove source-arc disjointness by this formula and the original right-sheet equality; it should not call a new arc-existence theorem after fixing the original arcs/charts.

## Whole protected normal disk and selection order

`research/core_complement_meridians/WeakWhitneyComplement.lean:21–61` quantifies an already fixed ambient chart `c`, `a : NormalCrossingMeridians.Radius r`, and `σ : C(GeometricDualMeridian.Disk a.val, Sphere)` before accepting a BoundaryData family. Its `hprotected` quantifies EVERY `w` in that disk. The proof passes `range σ` to `exists_single_intersection` and uses agreement on that whole set to preserve the literal formula `dual (σ w) = c (0,w)`.

`NormalCrossingMeridians.lean:23` defines `Radius r := Ioo 0 r`; `GeometricDualMeridian.lean:56` defines `Disk a := closedBall (0:ℂ) a`. `NormalImmersionComplement.lean:168` accepts the same arbitrary positive radius and literal disk formula. Thus there is no downstream requirement to keep a maximal or initially chosen radius. An upstream existence theorem may select a SMALLER radius `a' ≤ a` after choosing arcs and then apply this consumer. For an already fixed consumer instance, changing `a,σ` must be explicit and does not prove its unchanged `hprotected`.

A restriction requires no coordinate rescaling: define `j : Disk a' → Disk a` by `j w = ⟨w.val, closedBall_mono hle w.property⟩`, and `σ' = σ ∘ j`. The ambient chart `c` and moving map `dual` remain literally the same, and `dual (σ' w) = c (0,w)` follows from the old formula. The center is unchanged, injectivity is inherited, and compactness of the restricted disk gives a closed protected source set. If a future contract uses a unit-disk normalization instead, its rescaling must be stated explicitly; that is not the present physical-radius definition.

## Approved and implemented contract (recorded from the investigation)

Input:

1. `[Finite ι]`, the SAME actual source `SphereTwo`, `e : ι ⊕ ι → SphereTwo` with `Injective e`, and a retained point `p ∉ range e`.
2. Original `r`, `a : Radius r`, `σ : C(Disk a.val, SphereTwo)` with injectivity and `σ (diskCenter a.property.1) = p`.
3. SAME `dual : C(SphereTwo,X)` and SAME `c : OpenPartialHomeomorph (ℂ × ℂ) X`, with the original literal normal-disk equality `∀ w, dual (σ w) = c (0,w)`.

Output:

- Smooth regular injective `γ_i : ℝ → SphereTwo` with the original endpoints `e(inl i),e(inr i)`, pairwise disjoint full ranges, and `p` outside every range.
- A positive `a' : Radius r`, a proof `a'.val ≤ a.val`, and `σ' : C(Disk a'.val,SphereTwo)` whose pointwise equality with the literal restriction `σ ∘ j` is retained; its center, injectivity, SAME chart and SAME dual normal formula are retained.
- `∀ i, Disjoint (γ_i '' Icc 0 1) (range σ')`, and actual compactness of each source arc and of `range σ'`. The latter supplies the whole protected closed set to `finiteProtectedSourceTarget_holds` after the original charts are built with these arcs.
- Useful optional consumer projection: if the original finite intersection is enumerated by `dual ⁻¹' S = insert p (range e)`, then the open interiors of the constructed arcs avoid `S`. This enumeration is raw finite geometry; it must remain an explicit unsupplied original field until produced.

Proof plan, reusing existing producers: select one fresh sphere point q outside the finite endpoint set and p, add a dummy index with endpoints p,q to e, call `smooth_sphere_network` once, then discard that index. Its pairwise disjointness gives avoidance of p. The finite union of closed-interval images is compact, so its complement is an open neighborhood of p. Continuity of the original σ at its center supplies a sufficiently small positive closed subdisk whose WHOLE image lies in that complement. This constructs the protected disk rather than assuming a successful disjoint family or successful homeomorphism.

## Boundary and remaining original inputs

No complete fixed-disk-avoidance producer was found in the minimal inspected chain. `SmoothFiniteObstaclePush.lean:12` already proves `smooth_point_push_in_open` for any connected open planar U, fixed on U's complement; this is a possible ingredient for a genuinely fixed-disk contract. `SmoothFiniteTransitivity` currently specializes its induction to finite obstacles, so it does not itself provide simultaneous whole-disk avoidance. Proving connectedness of the complement of a fixed embedded disk and localizing finite configuration transport would be an additional geometric obligation, not supplied by center avoidance.

The proposed shrinking contract does not replace already fixed `TubeArcData`, `gammaR`, or `cM`. It must be used before choosing those objects, with the finite disjoint fields retained throughout. It also does not produce signed pairing data, common clearing, disk FamilyPosition, boundary agreement, all remaining intersections, or the final protected `hlast` condition. The dimension-four producer in `actual_original_disjoint_end_arcs` is inapplicable to this two-dimensional source-arc existence problem. The normal-source protection is the whole restricted disk image, never just its center.

The coordinator explicitly approved this shrinking upstream contract after the investigation. The frozen target, proof, full raw, actual-sphere resident, and source-chart consumer now implement it. Independent semantic acceptance and the full original finite-family assembly remain separate.
