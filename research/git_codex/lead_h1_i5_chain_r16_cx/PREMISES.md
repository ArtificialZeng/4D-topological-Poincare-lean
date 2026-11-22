# LEAD-R16-CX-H1-I5 continuation 2

The canonical assembly is `Poincare4D.H1.Handle.I5X.i5GeometryW_of_disk_trade_leaves`
in `source/I5XAssembly.lean`, accepted by `AcceptH1I5ChainCx`. The paired paths
below are relative to `codex-desk/research/git_codex/lead_h1_i5_chain_r16`
(`AcceptH1I5ChainAgy`). This table records the seven literal premises of the
accepted theorem. A paired reduction still leaves its inputs open.

| Canonical premise | Closest paired theorem and exact limit | Shared work |
| --- | --- | --- |
| `rankedTradeCostAtLeastTwoTarget U` | `interiorMeetComps_finite` and `innermostDiskPeelingLeaf_of_subdisk` in `source/I5CPeelFinite.lean` supply contour finiteness and isolate `InnermostSubdiskLeaf U`. `outerSite_of_empty_interiorMeet` in `source/I5COuterSite.lean` handles a disk without contours. `TransverseInteriorDisk.transferOffClosure` in `source/I5CNeatTransverse.lean` gives the paired persistence lemma. The canonical all-results rank update and smooth innermost disk selection still need assembly. | Controlled support and persistence also occur in I3. The planar contour selector is specific to this I5 route. |
| `twoDiskAdjunctionTarget` | `DiskAttachment.pi1_surjective` in `source/I5CPi1DiskSubdiv.lean` proves the actual inclusion surjective at every basepoint when the boundary sphere is path connected. `DiskAttachment.puncturedRetract` in `source/I5CPi1Disk.lean` supplies the retract needed for the normal-closure kernel. `coreDiskAttachment` in `dev/wip/I5CPi1Transfer.lean` is a draft adapter. The paired transfer draft omits an exact normal-closure kernel for general based attaching loops. | The two-handle inclusion and quotient are shared with I3. The dual three-cell comparison is relevant to preservation during I4 subtraction. |
| `threeDiskAdjunctionTarget` | `simplyConnectedSpace_cd2Sphere` and `vanKampen_left_injective` in `source/I5CPi1Sphere.lean` are accepted. `DiskAttachment.pi1_bijective` in `dev/wip/I5CPi1Cocore.lean` is the near-complete based proof, with the path-component clauses to derive from the same punctured retraction and path-pushing lemma. | Shared with I3/index-two exchanges and I4 dual comparisons. |
| `interiorInitialDiskFamilyTarget U` | `finiteFrontierNullHomotopyLeaf_holds` in `source/I5CNullHomotopy.lean` supplies finite band contractions. `transverseDiskApproximationLeaf_of_subleaves` in `source/I5CDiskApproxReduce.lean` is conditional on embedded generators, smooth embedded fillings, and disjoint interior transversality. The canonical premise also requires retention of each transported generator class. | I3 shares finite loop/path data, smooth embedded 2-disks, transversality, and control of the marked boundary. I5 already has finite frontier π₁ generation from `compactFrontierFGTarget_holds` and interior collection from `interiorLoopFamilyTarget_holds`. I4 uses related embedded disk and relative boundary technology on a different input. |
| `relativeTripleVanishingTarget` | NONE. The paired `InteriorTwoHandleInv4Leaf U` remains open and names the relative triple as an input. | Shared with I4's relative homology argument. |
| `tradeExcisionTarget U` | NONE. The paired `InteriorTwoHandleInv4Leaf U` remains open and cites the library's excision tools. The canonical statement requires the actual parity section and the literal trace pair. | Shared with I4's excision across the actual trace. |
| `tradeTraceLowHomologyTarget U` | NONE. The paired route identifies `SphereHomologyVanishing` and `ConnectedZeroHomology` as library ingredients. The paired work has no theorem comparing the actual trace plus parity side with the needed low-degree disk pairs. | Shared with I4 relative low-degree preservation. |

## Non-vacuity checks and producers

- Actual rank packets start with `compactFrontierFGTarget_holds`,
  `interiorLoopFamilyTarget_holds`, and `ambientContractionsTarget_holds`.
  The remaining canonical initial-disk premise is the explicit producer for
  `DiskFamily` on the actual frontier. This producer remains open. Rank reductions
  on `DiskFamily` are not an unconditional geometry theorem.
- `handleNeatTargetR2_holds` produces the actual `TradeMove.Result` for each
  admissible singleton and open support. The build will check the application
  at those exact indices.
- The paired `DiskAttachment` input must be constructed from the actual
  embedded closed-ball union. A π₁ theorem merely quantified over that structure
  will only be counted after its actual adapter is checked.
- The rank continuation will try to consume the existing paired
  `InnermostSubdiskLeaf U` through an actual indexed disk conversion, without
  promoting the trial `IsolatedContour` hypothesis to a new frozen input.

## Continuation results

| Canonical premise | Official result |
| --- | --- |
| `interiorInitialDiskFamilyTarget U` | Open. [I5XMarkedDisks](source/I5XMarkedDisks.lean) proves the exact boundary-class transfer. [I5XSeparateDisks](source/I5XSeparateDisks.lean) reduces disjoint transversality to `I5C.InteriorTransversalityLeaf U` using disjoint open neighborhoods of the actual compact disks. The paired `SmoothEmbeddedDisksLeaf U` has the boundary regularity obstruction below. |
| `rankedTradeCostAtLeastTwoTarget U` | [I5XPairedContour](source/I5XPairedContour.lean) lowers the rank for every result given the paired `I5C.InnermostSubdiskLeaf U`. [I5XPlanarSmoothing](source/I5XPlanarSmoothing.lean) discharges that geometric selector conditional only on `smoothPlaneSchoenfliesLeaf`. |
| `twoDiskAdjunctionTarget` | [I5XTwoDiskAdjunction](source/I5XTwoDiskAdjunction.lean) proves it. The paired surjectivity and retraction are applied to the actual closed-ball union. Van Kampen determines the full kernel at all basepoints. |
| `threeDiskAdjunctionTarget` | [I5XThreeDiskAdjunction](source/I5XThreeDiskAdjunction.lean) proves it. [I5XPairedCocore](source/I5XPairedCocore.lean) is the completed port of the paired draft. |
| `relativeTripleVanishingTarget` | [I5XRelativeTriple](source/I5XRelativeTriple.lean) proves it, using `I4C.integralTripleShortComplex_shortExact` and `I4C.integralTriple_subsingleton_of_zero_and_subsingleton` from the accepted I4 scope's `I4CTriple.lean`. |
| `tradeExcisionTarget U` | [I5XCompactExcision](source/I5XCompactExcision.lean) proves both modes under frontier compactness using `I4C.i4SubtractionExcision_holds` from `I4CSubExcision.lean`. It also proves the compactness induction for the actual program. The frozen universal statement without compactness remains open. |
| `tradeTraceLowHomologyTarget U` | [I5XTraceLowHomology](source/I5XTraceLowHomology.lean) proves it. The base is the literal parity section plus the relevant frontier. The attach calculation uses the cocore 3-ball and the subtract calculation uses the core 2-ball. |

`I5XPlanarComponents` uses the compiled `PlanarJordan.exists_circle_embedding_of_isCompact_isConnected_regular_level`. `I5XInnermostTopology` uses the compiled `PlanarJordan.exists_innermost_circle_disk` and produces the actual contour, its smooth circle parametrization, the topological disk, and its clean open neighborhood. `I5XRadialSigns` and `I5XPlanarSmoothing` prove the two radial signs and the signed collar once the boundary is matched by a smooth planar diffeomorphism. The exact library source theorem `PlanarJordan.smooth_schoenflies` is in `DifferentialGeometry/Topology/PlanarJordan/SmoothSchoenflies.lean`. The prescribed environment lacks the corresponding object and the `Topology/Planar` rounding dependencies. The source dependency walk identified 71 missing modules for `InnermostSmoothDisk`, including several modules longer than the dispatch limit.

### Paired pointwise filling obstruction

The paired `EmbeddedFrontierCircle` only requires `InjOn map (sphere 0 1)`. Its `SmoothEmbeddedDisksLeaf` also requires the filling to agree pointwise on the sphere and to have injective manifold derivative along the closed disk. [I5XBoundaryFillObstruction](source/I5XBoundaryFillObstruction.lean) proves that these output clauses force every regular boundary arc to have nonzero image derivative. It constructs a single-disk refutation from a null-homotopic circle with a stalled tangent.

For the standard capped cylinder over `ℝ⁴` with cap `U = ⊤`, take the neat tail `p₀ ≥ 0` and `B = univ`. The map `(x,y) ↦ ((0,x³,y,0), 1/2)` is globally smooth, injective on the unit circle, and lies in the interior frontier. Its boundary loop contracts by affine interpolation at height `1/2`. Along `t ↦ (sin t, cos t)` the image derivative at zero is zero while the source tangent is nonzero. Lean checks this actual counterexample in `not_smoothEmbeddedDisksLeaf_on_standard_cylinder`. [I5XBoundaryWitness-001](build/I5XBoundaryWitness-001.json). The whole-program theorem uses the paired global disk-approximation premise directly, so it does not need this pointwise filling statement.

### Embedded-disk seam after boundary preparation

[I5XRelativeScalarSard](source/I5XRelativeScalarSard.lean) proves `boundary_disk_scalar_regularization` for the actual paired boundary-transverse disk. It chooses a cutoff whose value and first derivative are zero on the unit circle. The scalar function is regular on its zero level throughout the closed disk after an arbitrarily small shift against that cutoff. The lift to an embedded smooth map inside the band is still open. In the single-disk transversality proof this lift must preserve the boundary map, injectivity on the closed disk, and the interior stratum. The disjoint-family reduction in `I5XSeparateDisks` then applies.

### Shared lane interfaces

I3's `finiteLoopPresentationLeaf_holds` in `lead_h1_i3_chain_r16/source/I3CFiniteLoopAssembly.lean` produces finite relative tail loop data from compact covers. I5's `compactFrontierFGTarget_holds` and `interiorLoopFamilyTarget_holds` supply the corresponding absolute frontier data. The I3 `MarkedRelativeGeneralPosition` input in `I3CStatements.lean` has a protected attaching annulus and asks for the embedded marked surface in the same band. I5 needs a family of full bounded disks meeting the entire neat frontier transversely. `H1I3UpperSideApproximation.upperCurve_embedded_approx` supplies an existing embedded curve approximation on an actual side and is relevant to the circle-preparation step.

I4's accepted `I4CTriple.lean`, `I4CBridge.lean`, and `I4CSubExcision.lean` are in `codex-4/research/git_codex/lead_h1_i4_chain_r16/source`. I5 imports the exact chain-level triple and the two-mode specialization of the I4 collar excision. `I4XLocalCoreHomology.relativeH1_of_contractible_connected_base` in the companion I4 scope supplies the subtract-side low-degree homology calculation.
