# Chain to the frozen improvement 3 geometry

The target is `Poincare4D.H1.Handle.i3GeometryW R` from `H1HandleTargetR2`. Run 1 checked `H1I2.improveTargets_of_geometry`. The canonical I4 revision uses `I4C.improveTargets_of_geometry_R22` with the same I3 premise. The height margin, positivity and parity index of the tail, one final open band, and the universal quantifier over every actual result are retained. `handleNeatTargetR2_holds .attach` supplies non-vacuity, and the existing complement argument supplies subtraction. This lane freezes leaf statements as definitions of propositions.

## Missing links and consumers

Size classes are small for a local interface proof, medium for a multi-module library bridge, and large for a geometric or finiteness construction. The exact signatures follow the table. Definitions used in those signatures are in [I3CStatements.lean](source/I3CStatements.lean).

| Statement | Size | Fields and clauses fed |
|---|---|---|
| `FinitePresentationLeaf R` | Large | Finite marked paths spanning the relative path groupoid, separately for bottom and top. Supplies the finite test for both `Inv3` clauses. `InvUpTo 2` supplies the existing noncompactness and endpoint component hypotheses. |
| `MarkedStripLeaf U` | Large | One-sided flow/read after the exact ambient extension. Supplies `MarkedStripGerm` smoothness, rank on the closed source, local injectivity, interior image, and the inward jet on the marked physical side. Feeds `MarkedAnnulusLeaf` by compact thinning and the existing annulus theorem. |
| `MarkedAnnulusLeaf U` | Small reduction | Supplies exact collar read to continuity gluing and relative perturbation. The exact boundary and cap contact remain available. |
| `MarkedSurfaceLeaf U` | Medium reduction | Takes the actual marked annulus with `AdmittedCollar` and the original homotopy/whiskers and gives the embedded rank-two disk transverse to the neat frontier. It supplies cut candidates and exact boundary paths for terminal relations. |
| `MarkedRelativeGeneralPosition U` | Large | Given the continuous disk with admitted shell already glued in, produces full rank, injectivity and frontier regularity relative to a thinner exact shell. These control `injOn`, `immersion`, `transverse` after cutting. An admissible shell also has nonzero derivative of the literal boundary defining-function read at each crossing. |
| `InteriorSiteLeaf U` | Medium reduction | Packages a cut disk as a frozen interior index-two site with the prescribed collar. It fills `k`, `one_le`, `le_two`, `placement`, `core`, `smooth`, `injOn`, `immersion`, `in_stratum`, `attaching`, `side`, `transverse` and the interior `face_transverse` branch. |
| `InteriorDiskGeneralPosition U` | Large | Supplies the globally smooth embedding of an admitted interior cut disk, fixed on an open neighborhood of the attaching sphere, with compact inner-disk range controlled in the open support, physical interior and correct side. The attaching circle and its signed derivative are inherited. |
| `ExchangeRoutingLeaf R` | Large | The remaining assembly takes the original disk family and the annulus, surface, and site suppliers. It must regularize the boundary before freezing the admitted collar, arrange simultaneous avoidance where required, cut along actual frontier preimages, choose admissible parametrizations/signed derivatives, and schedule the back-and-forth batches with disjoint cores and a uniform support band. It must realize every boundary-touching event using valid sites, preserve or recover `InvUpTo 2` before the final batch, and certify the finite `MarkedRelations` in the literal `coreUnion` of its final sites. The output is at exactly one step before the target test. |
| `InteriorTwoBatchEffectLeaf U` | Medium | Transfers `Inv1` and both `Inv2` clauses to every terminal result and gives `BatchPathLift` for both sides. This lift plus the finite relation test implies both `Inv3` clauses. |

## Actual inputs and geometric obstruction

`finite_original_side_homotopies_in_band` and `finite_original_side_disks_in_band` provide the same original deformation and the literal boundary values in a common band. The continuous disk alone can have self-intersections or repeated boundary points. The marked preparation uses the existing strict lower representative, signed tip pair, embedded lower and upper courses, and their relative path homotopies. The marked normal field on `diskBoundaryRead E K` is proved. The predecessor WIP contains source-bound builds of `original_marked_ambient_extension` and `original_marked_product_extension`. The ported extension and product flow now give that strip by `markedStripLeaf_holds`, and `markedAnnulusLeaf_holds` gives its annulus. The consumer `OriginalMarkedAnnulus.fill_original_marked_disk` already glues an admitted annulus to the continuous original disk.

The frozen mixed placement has an exact incompatibility. At a face point, `HandleSiteR2.in_stratum` puts `S.core` in a physical boundary. `HandleSiteR2.smooth` has full Euclidean source. The physical height composed with the core takes its global minimum 0 there or its global maximum 1 there, so its differential is zero. The chain rule and `ha_bottom_range`/`ha_top_range` put every core derivative in the tangent image of the physical side. The flat face contains 0, so `face_transverse` requires a vector outside that image at 0. A one-sided `mfderivWithin` on a half-disk has different behavior and is appropriate for the marked surface. The frozen site is unchanged. Under the lead decision, routing handles side crossings through allowed interior and half moves. This incompatibility by itself establishes no refutation of `i3GeometryW`.

## π₁ effect of the terminal batch

An attached interior 2-disk adds the attaching-circle normal relation to the ambient fundamental group of its component. The inclusion should be surjective on each old based group and its kernel the normal closure of based attaching-circle classes, allowing their whiskers. The library supplies the open-cover `DifferentialGeometry.Topology.VanKampen.fundamentalGroup_isPushout` and the algebraic `pushout_surjective_left` / `pushout_left_kernel`. The B7 `B7PrincipalOpenUnion.lean` proof already combines these for two open sets with path-connected overlap and surjective right-hand map. Its result applies to an appropriate collar cover, after building the cover and transporting the actual based maps. The high-index cell bijectivity theorem requires a simply connected intersection and cannot give the two-cell quotient with circle overlap. The reference source also has `DifferentialGeometry.Topology.ker_fundamentalGroup_attachedCellOuterToUnion_eq_normalClosure` and `surjective_fundamentalGroup_attachedCellOuterToUnion` in `Topology/PiecewiseLinear/LoopTheorem/CellAttachmentKernel.lean`. They give the single-2-cell normal-closure and surjectivity results for a path-connected base, at an overlap basepoint on the punctured outer region. That module has no object in the supplied environment. The literal finite actual `HandleResultR2` batch now has a direct endpoint-relative adapter. `ClosedTwoCell.old_path_surjective` uses the complement of the finite set of disk centers and the disjoint open disk interiors as an open cover of the actual core union. Its overlap is a punctured open disk. After lifting a path to the outer open set, radial expansion pushes it into the old tail relative to its old endpoints. `interiorTwoCore_piOne_surjective` gives the corresponding based-group surjectivity, and `interiorTwoBatchEffectLeaf_holds` transports paths through every actual closed trace with its strata-preserving core retraction. The frozen effect leaf uses this endpoint-relative surjectivity and the proved preservation of the preceding invariants. Each marked relation is witnessed in the literal core union, which the result contains by `nested` and `core_done`. A separate kernel equality is unnecessary in this reduction.

For a subtraction of a 2-core the complement is viewed as an attachment. A proof on the tail side needs to use the actual cocore/trace comparison and certify path transport and side behavior of the next stage. Such moves are scoped to the prefix within `ExchangeRoutingLeaf`. The terminal attachment effect alone provides no assertion about them.

## Exact-shell correction and successor

The first `InteriorSiteLeaf U` asks for agreement on **all** `Q.r < ‖x‖`. Its input only guarantees smoothness on that open set. An exact counterexample at the inner wall takes the base to be ℝ⁴, the cap open set to be the whole base, the shell radius to be 1/2, and the core height to be 1/2. The old tail is the half-space with first base coordinate at least zero and that coordinate as defining function. For a parameter z in ℝ², take the base coordinates
```text
(‖z‖² - 1, Rot(sqrt(max(0, ‖z‖ - r))) z, 0)
```
The first coordinate gives the correct attaching locus and positive radial derivative at the unit circle for attachment. Rotation preserves radius and is a smooth diffeomorphism on the prescribed open shell, so the collar is both embedded and rank two. Along the first parameter axis the third base coordinate is `t sin(sqrt(t - r))` for `t > r`, and continuity gives zero at `r`. The right difference quotient there is unbounded. Thus a globally smooth core agreeing on the whole prescribed shell would have a nonsmooth smooth-coordinate read. This refutes the unrestricted first supplier; `InteriorDiskGeneralPosition U` there has the same obstruction.

The compiled successor `AdmittedInteriorSiteLeaf U` in [I3CAdmitted.lean](source/I3CAdmitted.lean) chooses a radius `r'` strictly between `r` and 1. It preserves an open neighborhood of the entire unit circle, the literal boundary and the signed derivative there. It preserves the frozen R2 target, which has no prescribed inner collar wall. The reduction `admittedInteriorSite_of_generalPosition` has the smaller premise `AdmittedInteriorGeneralPosition U`. `i3GeometryW_of_admitted_leaves` and `i3GeometryW_of_remaining_leaves` use this version. Both first frozen statements remain recorded below.

## Exact Lean statements

The snippets below retain the source's section variables and opened namespaces.

### `FinitePresentationLeaf`

```lean
def FinitePresentationLeaf (R : OriginalRealization U) : Prop :=
  ∃ d : ℕ, 1 ≤ d ∧ ∀ m n : ℕ, 0 < n → ∀ (X : Set (W U)) (_ : NeatFrontier U X),
    IsClosed X → InvUpTo 2 n X → X ⊆ {x | R.inputs.level (m + d) < R.function x} →
    ∀ h : ℕ, {x | R.inputs.level h ≤ R.function x} ⊆ X → Nonempty (Presentation X)
```

### `MarkedStripLeaf`

```lean
def MarkedStripLeaf : Prop :=
  ∀ {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)} {N : NeatFrontier U X}
    {s : Side} {p q : W U} {L A : Path p q} {T : PreparedTipPair R m b N s L A}
    {D : EmbeddedLowerMiddle T} (E : FullLowerEmbedding D) (K : FullUpperEmbedding T),
    Nonempty (MarkedStripGerm E K)
```

### `MarkedAnnulusLeaf`

```lean
def MarkedAnnulusLeaf : Prop :=
  ∀ {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)} {N : NeatFrontier U X}
    {s : Side} {p q : W U} {L A : Path p q} {T : PreparedTipPair R m b N s L A}
    {D : EmbeddedLowerMiddle T} (E : FullLowerEmbedding D) (K : FullUpperEmbedding T),
    Nonempty (OriginalMarkedAnnulus E K)
```

### `MarkedSurfaceLeaf`

```lean
def MarkedSurfaceLeaf : Prop :=
  ∀ {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)} {N : NeatFrontier U X}
    {s : Side} {p q : W U} {L A : Path p q} {T : PreparedTipPair R m b N s L A}
    {D : EmbeddedLowerMiddle T} {E : FullLowerEmbedding D} {K : FullUpperEmbedding T}
    {p₀ q₀ : W U} {γ δ : Path p₀ q₀} (Δ : γ.Homotopy δ)
    (left : Path p p₀) (right : Path q₀ q)
    (η : ((left.trans γ).trans right).Homotopy L),
    A = (left.trans δ).trans right →
    (∀ z, η z ∈ X ∩ H1.band R m b) →
    (∀ t, left t ∈ (X ∩ sideSet U s) ∩ H1.band R m b) →
    (∀ t, right t ∈ (X ∩ sideSet U s) ∩ H1.band R m b) →
    (∀ z, Δ z ∈ H1.band R m b) →
    ∀ M : OriginalMarkedAnnulus E K, AdmittedCollar M →
      ∃ (v : ℝ) (hv : M.r < v), v < 1 ∧ Nonempty (MarkedSurface M v hv.le)
```

### `MarkedRelativeGeneralPosition`

```lean
def MarkedRelativeGeneralPosition : Prop :=
  ∀ {R : OriginalRealization U} {m b : ℕ} {X : Set (W U)} {N : NeatFrontier U X}
    {s : Side} {p q : W U} {L A : Path p q} {T : PreparedTipPair R m b N s L A}
    {D : EmbeddedLowerMiddle T} {E : FullLowerEmbedding D} {K : FullUpperEmbedding T}
    (M : OriginalMarkedAnnulus E K), AdmittedCollar M →
    ∀ (v : ℝ) (hv : M.r < v), v < 1 → ∀ F : C(ClosedDisk, W U),
      (∀ z, F z ∈ H1.band R m b) →
      (∀ z (hz : v ≤ diskRadius z), F z = M.collar (diskInAnnulus z (hv.le.trans hz))) →
      ∃ (w : ℝ) (hw : M.r < w), v < w ∧ w < 1 ∧ Nonempty (MarkedSurface M w hw.le)
```

### `InteriorSiteLeaf`

```lean
def InteriorSiteLeaf : Prop :=
  ∀ {O X : Set (W U)} {N : NeatFrontier U X} {mode : Mode}
    (Q : InteriorDiskRequest O X N mode),
    ∃ S : HandleSiteR2 X N mode, ∃ hk : S.k = 2,
      S.placement = .interior ∧ S.disk ⊆ O ∧
      ∀ x : Disk 2, Q.r < ‖x‖ → S.core (cast (congrArg Disk hk.symm) x) = Q.seed x
```

### `InteriorDiskGeneralPosition`

```lean
def InteriorDiskGeneralPosition : Prop :=
  ∀ {O X : Set (W U)} {N : NeatFrontier U X} {mode : Mode}
    (Q : InteriorDiskRequest O X N mode),
    ∃ f : Disk 2 → W U,
      ContMDiff 𝓘(ℝ, Disk 2) nativeModel ∞ f ∧ InjOn f (closedBall 0 1) ∧
      (∀ x ∈ closedBall 0 1, Injective (mfderiv 𝓘(ℝ, Disk 2) nativeModel f x)) ∧
      MapsTo f (closedBall 0 Q.r) (O ∩ interiorStratum U ∩ coreSide X mode) ∧
      ∀ x, Q.r < ‖x‖ → f x = Q.seed x
```

### `ExchangeRoutingLeaf`

```lean
def ExchangeRoutingLeaf (R : OriginalRealization U) : Prop :=
  MarkedAnnulusLeaf U → MarkedSurfaceLeaf U → InteriorSiteLeaf U →
  ∀ (m n h b₀ : ℕ) (_ : 0 < n) (_ : h ≤ b₀)
    (X : Set (W U)) (N : NeatFrontier U X), IsClosed X → InvUpTo 2 n X →
    X ⊆ {x | R.inputs.level (m + 1) < R.function x} →
    {x | R.inputs.level h ≤ R.function x} ⊆ X →
    ∀ A : Presentation X, OriginalDisks R m b₀ A →
      ∃ b, b₀ ≤ b ∧ seqProg (stepW i3Allowed) (H1.band R m b) X N
        (fun Y NY => InvUpTo 2 n Y ∧ TerminalSites (H1.band R m b) Y NY)
```

### `InteriorTwoBatchEffectLeaf`

```lean
def InteriorTwoBatchEffectLeaf : Prop :=
  ∀ n (X : Set (W U)) (N : NeatFrontier U X) {j : ℕ}
    (S : Fin j → HandleSiteR2 X N .attach) (O : Set (W U)),
    Pairwise (fun i i' => Disjoint (S i).disk (S i').disk) →
    (∀ i, (S i).k = 2 ∧ (S i).placement = .interior) →
    ∀ Res : HandleResultR2 X N .attach S O, InvUpTo 2 n X →
      InvUpTo 2 n Res.tail ∧ BatchPathLift (show X ⊆ Res.tail from Res.nested)
```

## Final residual chain

The unconditional suppliers are `markedAnnulusLeaf_holds` and `interiorTwoBatchEffectLeaf_holds`. The terminal sites and their relations still come from `AdmittedExchangeRoutingLeaf R`. The final reduction is `i3GeometryW_of_loop_and_geometry_leaves`, with these exact open inputs:

| Open input | Size | Contribution |
|---|---|---|
| `FiniteLoopPresentationLeaf R` | Large | Finite marked paths spanning based loops on each old side. `finitePresentation_of_loopPresentation` uses the old `Inv2` to recover all endpoint pairs. The expected next step is finite generation on a compact neat cut with the high original side deformation controlling exterior loops. |
| `MarkedRelativeGeneralPosition U` | Large | Transverse embedded filling of the already collared original continuous disk. |
| `AdmittedInteriorGeneralPosition U` | Large | Relative embedding of each cut interior disk as an admissible R2 core, retaining an open neighborhood of its exact attaching circle. |
| `AdmittedExchangeRoutingLeaf R` | Large | Boundary regularization and avoidance, cut and reparametrization, bounded finite scheduling, and exact finite terminal relations. This leaf must account for every boundary-touching event using a permissible site. |

The cut obligation uses both regularity in the disk and regularity of the physical boundary trace at crossings. A nonzero derivative of the literal boundary read at a crossing can be used to shrink the shell by compactness before applying a relative perturbation theorem. The first marked boundary and its whisker homotopies must be chosen so that the fixed locations allow this crossing condition. A planar cut by itself still needs parametrizations, mutually disjoint supports for any one batch, and a continuation proof for arbitrary `HandleResultR2` values after each move.

## Successor statements after the collar check

### `AdmittedInteriorSiteLeaf`

```lean
def AdmittedInteriorSiteLeaf : Prop :=
  ∀ {O X : Set (W U)} {N : NeatFrontier U X} {mode : Mode}
    (Q : InteriorDiskRequest O X N mode),
    ∃ S : HandleSiteR2 X N mode, ∃ hk : S.k = 2,
      S.placement = .interior ∧ S.disk ⊆ O ∧
      ∃ r', Q.r < r' ∧ r' < 1 ∧
        ∀ x : Disk 2, r' < ‖x‖ → S.core (cast (congrArg Disk hk.symm) x) = Q.seed x
```

### `AdmittedInteriorGeneralPosition`

```lean
def AdmittedInteriorGeneralPosition : Prop :=
  ∀ {O X : Set (W U)} {N : NeatFrontier U X} {mode : Mode}
    (Q : InteriorDiskRequest O X N mode),
    ∃ (r' : ℝ) (f : Disk 2 → W U), Q.r < r' ∧ r' < 1 ∧
      ContMDiff 𝓘(ℝ, Disk 2) nativeModel ∞ f ∧ InjOn f (closedBall 0 1) ∧
      (∀ x ∈ closedBall 0 1, Injective (mfderiv 𝓘(ℝ, Disk 2) nativeModel f x)) ∧
      MapsTo f (closedBall 0 r') (O ∩ interiorStratum U ∩ coreSide X mode) ∧
      ∀ x, r' < ‖x‖ → f x = Q.seed x
```

### `AdmittedExchangeRoutingLeaf`

```lean
def AdmittedExchangeRoutingLeaf (R : OriginalRealization U) : Prop :=
  MarkedAnnulusLeaf U → MarkedSurfaceLeaf U → AdmittedInteriorSiteLeaf U → TerminalRouting R
```

### `FiniteLoopPresentationLeaf`

```lean
def FiniteLoopPresentationLeaf (R : OriginalRealization U) : Prop :=
  ∃ d : ℕ, 1 ≤ d ∧ ∀ m n : ℕ, 0 < n → ∀ (X : Set (W U)) (_ : NeatFrontier U X),
    IsClosed X → InvUpTo 2 n X → X ⊆ {x | R.inputs.level (m + d) < R.function x} →
    ∀ h : ℕ, {x | R.inputs.level h ≤ R.function x} ⊆ X → Nonempty (LoopPresentation X)
```

### `TerminalRouting`

```lean
def TerminalRouting (R : OriginalRealization U) : Prop :=
  ∀ (m n h b₀ : ℕ) (_ : 0 < n) (_ : h ≤ b₀)
    (X : Set (W U)) (N : NeatFrontier U X), IsClosed X → InvUpTo 2 n X →
    X ⊆ {x | R.inputs.level (m + 1) < R.function x} →
    {x | R.inputs.level h ≤ R.function x} ⊆ X →
    ∀ A : Presentation X, OriginalDisks R m b₀ A →
      ∃ b, b₀ ≤ b ∧ seqProg (stepW i3Allowed) (H1.band R m b) X N
        (fun Y NY => InvUpTo 2 n Y ∧ TerminalSites (H1.band R m b) Y NY)
```

### `InteriorCorePathLiftLeaf`

```lean
def InteriorCorePathLiftLeaf : Prop :=
  ∀ (X : Set (W U)) (N : NeatFrontier U X) {j : ℕ}
    (S : Fin j → HandleSiteR2 X N .attach),
    Pairwise (fun i i' => Disjoint (S i).disk (S i').disk) →
    (∀ i, (S i).k = 2 ∧ (S i).placement = .interior) →
    ∀ (p q : X) (γ : Path (inc X (coreUnion S) subset_union_left p)
      (inc X (coreUnion S) subset_union_left q)),
      ∃ δ : Path p q, γ.Homotopic (δ.map (inc X (coreUnion S) subset_union_left).continuous)
```


## Canonical continuation

| Remaining statement | Compiled inputs and reductions | Still needed |
|---|---|---|
| `MarkedRelativeGeneralPosition U` | Actual one-sided marked collar, `actual_collaredDisk_interior_read`, local dimension-drop embedding, `finite_native_disk_charts`, and `frontier_regular_read_of_regular_shell` | Multi-chart relative smooth embedding with exact shell and an actual admitted crossing collar, plus rank and injectivity stability under the frontier-regular update |
| `AdmittedInteriorGeneralPosition U` | `relative_disk_of_partialDiffeomorph` and the exact one-chart site constructor `admitted_interiorSite_of_native_chart` | Extend relative smoothing and double-point and rank avoidance across the supplied finite native atlas, with the safe open side constraint |
| `AdmittedExchangeRoutingLeaf R` | `actual_collaredDiskFamily`, index-two in-band subtraction, half-site component comparisons, `markedRelations_of_retained_originalDisks` | Construct the interior and half sites from the frontier cuts and prove finite progression, final component constraints, and terminal relations for every result |

`FiniteLoopPresentationLeaf R` is discharged by `finiteLoopPresentationLeaf_holds`. The π₁ argument continues to use the earlier verified terminal attachment path surjectivity. The current top reduction is `i3GeometryW_of_remaining_three_leaves` with exactly the three statements in this table.

## Continuation 3 closure

`DGP.diskGeneralPosition_holds` supplies exact embedded and frontier-regular disks, with compactly supported changes rel the thin shell, in the native five-dimensional carrier. `I3C.markedRelativeGeneralPosition_holds` and `I3C.admittedInteriorGeneralPosition_holds` discharge the two frozen general-position propositions. The exact canonical reduction is now

```lean
theorem i3GeometryW_of_exchangeRouting (R : OriginalRealization U)
    (hRoute : AdmittedExchangeRoutingLeaf R) : i3GeometryW R
```

The remaining route supplies actual admitted crossing collars and signed interior requests at the required cuts. It still needs valid half sites for boundary events and the terminal marked relations and uniform band. Its type is unchanged in `I3CAdmitted`. The 4D coordinate-disk obstruction in [DGP_PLAN.md](DGP_PLAN.md) concerns arbitrary face-contained disks and does not change the frozen half-handle route.
