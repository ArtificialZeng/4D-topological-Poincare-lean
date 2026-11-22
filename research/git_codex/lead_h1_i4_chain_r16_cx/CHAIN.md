# I4 chain for the actual neat tail

The frozen endpoint in `H1HandleTargetR21.lean` is
```lean
i4GeometryWR21 (R : OriginalRealization U) =
  improvementGeometryIf R 3 (fun n X => ComponentsMeetFrontier U (minusSide n) X)
    (seqProg (stepW i4Allowed))
```
Here `i4Allowed mode p k` is `mode = .subtract ∧ k = 2`. The local goal demands one depth `d`, quantifies over `m n X N h`, and asks for `b ≥ h` and a bounded program whose continuation is `InvUpTo 4 n`. `TailInput R d m n h X` spells out exactly these input hypotheses. `minusBoundary n X` is the actual subset of `X` used in `Inv4`.

## Exact declarations and delivery

The right-hand sides in [I4XStatements.lean](source/I4XStatements.lean) are the precise Lean statements for the named leaves below, including all arguments, actual inclusion maps and target modules. S is a short interface/algebra proof, M a bounded formal argument, L several geometric or comparison lemmas, and XL a substantial missing geometric or theory development.

| Exact declaration | Target clause fed | Size |
|---|---|---|
| `CollarExcisionLeaf R` | Inv4 input group compares by literal inclusion to `H₂(W,V₋ ∪ (W \\ interior X))` | L |
| `CompactSideExcisionLeaf R` | Inv4 finite generation via `H₁(K,K∩V₋) → H₁(V₋∪K,V₋)`, where `K = W \\ interior X` | L |
| `CompactPairFiniteLeaf R` | Inv4 finite generation of `H₁(K,K∩V₋)`; neat compact geometry needed | L |
| `FiniteGenerationLeaf R` | Inv4 finite list of homology classes. Derived from the three preceding leaves using the ambient and side contractions | M |
| `DiskGenerationLeaf R` | Inv4 generation by images of actual continuous disk-pair maps. Combined with finite generation it gives `FiniteDiskSpan n X` | XL |
| `BatchRealizationLeaf R` | Outputs uniform depth `d`, upper bound `b`, support in `band R m b`, pairwise disjoint subtractive sites with `k=2`, and core-class span. Interior and mixed minus placements suffice for the chosen route if realization is proved | XL |
| `CorePairH1Leaf R` | Inv4 vanishing of `H₁(coreBase B, minusBoundary n X)`; gives surjectivity of the identity-induced degree-two quotient | L |
| `TracePushLeaf R` | Inv4 natural comparison `H₂(X,coreBase B) → H₂(X,traceBase res)` for every result | L |
| `SurgeryExcisionLeaf R` | Inv4 natural comparison `H₂(res.tail,∂⁻ res.tail) → H₂(X,traceBase res)` across the new frontier | L |
| `PreserveLeaf R` | Inv1, Inv2, Inv3 in the same every-result continuation. Inv1 needs noncompact components, Inv2 both side component maps, Inv3 both relative-endpoint path-cycle deformations | XL |
| `i4GeometryWR21_of_leaves` | One allowed step followed by its continuation, with `b ≥ h`; known assembler handles parity and stages | S |

The proposed first split uses a compact subset `D ⊆ X` and the following exact geometry for the ambient pair. Write `K := compactSide X`, `V := sideSet U (minusSide n)`, `F := frontier X`, `A := F ∪ (X ∩ V)`, and `B := V ∪ (K ∪ D)`. The witness must satisfy
```lean
∃ D : Set (W U), IsCompact D ∧ D ⊆ X ∧
  F ⊆ interior (K ∪ D) ∧
  isHomotopyEquivInclusion A (X ∩ B) ∧
  isHomotopyEquivInclusion (ambientBase n X) B
```
The source reduction compares `(X,A)` with `(X,X∩B)` and the ambient reduction compares `(W,V∪K)` with `(W,B)` by inclusions. Excision between the middle two terms has actual cover `interior X ∪ interior B = univ`. The positive-width buffer supplies an open neighborhood of all of `F`. The deformation keeps both strata and both thin bases invariant. It may move points along the selected side within each thin base, which suffices to make its inclusion a homotopy equivalence.

For the compact-side comparison, the actual cover is in the subtype `V∪K`. It needs a side buffer enlarged from the actual copy of `V`, retaining the intersection of the actual side with `K`. A compact tail complement or a closed set union alone supplies neither that collar nor the excision hypothesis.

For the post-surgery comparison, `traceBase res = ∂⁻X ∪ (X \\ interior res.tail)` as subsets of `X`. The chosen quotient is induced by the identity of `X` after adding the embedded cores to `∂⁻X`. The embedded disks must contribute zero after base enlargement, and the quotient must be onto. The final comparison needs a collar of the new frontier, compatible with the old side. For trace deformation, extending by the identity across an overlap requires agreement there or a collar extension. `res.retract_core` alone asserts a retraction on the trace.

## Library and source audit

Paths starting with `DG/` below are under the pinned `stable435/differential-geometry/DifferentialGeometry/` checkout. Paths starting with `Mathlib/` refer to the pinned package checkout.

| Required fact | Supplier for the indicated part |
|---|---|
| Open cover excision on verbatim `integralRelativeHomology` | `DG/External/CanonicalTopology/Topology/Homology/OpenExcision.lean`, `DifferentialGeometry.Topology.integralRelativeOpenExcisionIso` and `integralRelativeOpenExcisionIso_hom`. Excision needs both pieces open and their union the ambient space. |
| Overlapping-interior excision for closed buffered sets | `DG/Topology/Homology/Relative/SingularExcision.lean`, `DifferentialGeometry.Topology.SingularPair.excision` and `excisionIso_hom`. It uses the simplicial pair interface. A same-map bridge to the exact canonical type is required. Search path is `SingularSubcomplex.lean` comparison and the quotient definition in `DG/Topology/Homology/Relative.lean`. |
| Homotopy equivalence of relative bases gives comparison | `DG/Topology/Homology/Relative/HomotopyInvariance.lean`, `DifferentialGeometry.Homology.isIso_relativeHomologyMap_of_isIso_singularHomologyMap` and `relativeHomologyIsoOfHomotopyEquivInclusion`. Same-map transport to the canonical integral map must be checked. |
| Pair long exact sequence on actual modules | `DG/External/CanonicalTopology/Topology/Homology/Relative.lean`, `integralRelative_exact_absolute`, `integralRelative_exact_relative`, `integralRelative_exact_subspace`, and `integralRelativeConnectingEquivOfContractible`. `RelativeMaps.lean` supplies `integralRelativeConnecting_natural`, `integralAbsoluteToRelative_natural`. |
| Triple LES on literal pairs | NONE found as a topological triple API. The relevant degree-one/degree-two surjectivity can be derived from the pair LES and naturality, using a two-stage lift of the boundary. Abstract chain-complex LES is `Mathlib/Algebra/Homology/HomologySequence.lean`. |
| Absolute positive-degree vanishing for a contractible space | `DG/External/CanonicalTopology/Topology/Homology/Homotopy.lean`, `integralSingularHomology_subsingleton_of_contractible`. `OriginalCountableMorseDecomposition.lean` supplies `R.contractible`, `R.bottom_deformation`, `R.top_deformation`, and the actual retraction identities. |
| Relative Hurewicz for `(X,∂⁻X)` and disk generators | NONE found. `DG/Topology/Homology/HurewiczTwo.lean`, `bijective_sphereHurewicz_triangleSphereFundamentalClass` and `bijective_sphereHurewicz_two` are absolute versions. `Inv3` controls paths with endpoints in `X∩V₋`. Q4 says each component of `X∩V₋` meets the frontier. Neither clause directly provides a path in the full minus boundary from an arbitrary frontier component to that side. An annulus with its two boundary circles illustrates the general-pair obstruction to disk generation. It does not realize the frozen input. |
| Finite generation from compact neat pair | NONE found for this compact manifold-with-corners pair, or a finite CW model of it with the actual side intersection. Compactness alone does not give the homological conclusion. `DG/Topology/Homology/Algebra/FiniteType.lean` has finite-type exactness for vector spaces. |
| Algebra of finite generation over integers | `Mathlib/RingTheory/Noetherian/Basic.lean`, `Module.Finite.of_injective`; `Mathlib/RingTheory/Finiteness/Basic.lean`, `Module.Finite.of_surjective`; `Mathlib/LinearAlgebra/Span/Defs.lean`, `Submodule.subset_span_finite_of_subset_span`. |
| Additivity and comparison for finite disjoint cells | Integration `actual_colevel_cell_pair_excision/source/ColevelFiniteDisjointExcision.lean`, `finiteDisjointPairEquiv`, for an actual disjoint open cover plus open relative side. Relative disk cell groups still need that geometry for `CorePairH1Leaf`. |
| Compact frontier and neat level | Integration `lead_h1_i2_geometry/source/H1I2CompactFrontier.lean`, `frontier_compact_of_upper_tail`; `lead_h1_neat_level/source/H1NeatLevel.lean`, `neatLevelTarget_holds`. The same original exhaustion bounds `compactSide X`. |
| Compatible collar germs and result defining function | Integration `lead_h1_level_field/source/HLFMain.lean`, `hcCompactLevelCollarsTarget_holds`; `lead_h1_hnf_coordinates/source/HNFCFinal.lean`, `handleNeatTargetR2_holds`. Germ-to-buffer compatibility is still a separate proof. |
| Embedded representatives and prior-invariant preservation | NONE found for the I4 placement and all-results quantifier. I2 `H1I2Transfer.lean` transfers the attaching result. I3 strict-lower and native periodic packets concern their actual path/disk sites and control windows. They supply patterns for collars and avoiding cores, without supplying the required I4 comparison. |

## Existing consumers

`H1HandleReduceR21.lean` reduces the geometry with Q4 to a stage improvement via `improveTarget_of_geometryIf`. Its selection is `n ↦ n + 2*d` and it proves parity there. `H1Thinning.lean` provides `InvUpTo.congr_parity`. The H1 consumer in `H1I2Status.lean` additionally needs I2, I3, I5, and `stagesMeetFrontier R`.

A universal result argument needs to work with exactly the provided `HandleResultR2` fields. The defining function is supplied by `res.neat`, and the deformations are supplied on the trace. No pairwise-disjointness field for the resulting cocores occurs in that structure. A preservation proof that needs disjoint cocores must derive their required effect from the given fields or use a different argument. The three individual preservation obligations are `Inv1 res.tail`, `Inv2 res.tail`, and `Inv3 res.tail`, with `res`, `IsClosed X`, and `InvUpTo 3 n X` as in `PreserveLeaf`.

## Compiled closure and smaller statements

The following suppliers use the unchanged definitions from [I4XStatements.lean](source/I4XStatements.lean). The supplied statement of each smaller leaf is the right-hand side of the cited Lean declaration.

| Further declaration | Feeds | Size and state |
|---|---|---|
| [I4XRelativeCompare.lean](source/I4XRelativeCompare.lean), `canonicalRelative_bijective_of_singularPair`, `canonical_excision` | I4a and I4c. Both pair chain objects are cokernels of the same inclusion, and the comparison commutes with that induced map. | M, compiled |
| [I4XCollar.lean](source/I4XCollar.lean), `collarExcisionLeaf_holds` | I4a. Constructs the buffer and proves the literal inclusion comparison. | L, closed |
| [I4XSurgeryExcision.lean](source/I4XSurgeryExcision.lean), `controlledSurgeryExcisionLeaf_holds` | I4c. With the original program's `h ≤ b` and `originalTail R h ⊆ X`, the output retains `originalTail R b`. Compare the old and new tails to the same buffered ambient pair. | L, closed in the exact scope used by the program |
| [I4XTracePush.lean](source/I4XTracePush.lean), `controlledTracePushLeaf_holds` | I4c. The degree-two map across the enlarged trace is bijective under those same two program inputs. | L, closed in the exact scope used by the program |
| [I4XCompactSide.lean](source/I4XCompactSide.lean), `CompactSideBufferLeaf R` | I4a. Produce a closed buffer in the literal compact side of `ambientBase n X`. Its deformation fixes the selected side and collapses the buffer into the actual intersection. Supply interior room for the cover used by excision. | L, open. `compactSideExcisionLeaf_of_buffer` compiled |
| [I4XCompactFinite.lean](source/I4XCompactFinite.lean), `CompactSideAbsoluteFiniteLeaf R` | I4a. Finite generation of `H₁(compactSide X; ℤ)`. The compact side has the negative defining function of the same neat tail. Its intersection with the selected side has finite `H₀`. | L, open. `compactPairFinite_of_absolute` compiled |
| [I4XDiskGeneration.lean](source/I4XDiskGeneration.lean), `AbsoluteDiskImageLeaf R` | I4b. Absolute degree-two cycles land in the relative disk span. | XL, open |
| [I4XDiskGeneration.lean](source/I4XDiskGeneration.lean), `ConnectingDiskImageLeaf R` | I4b. The kernel of the actual full minus-boundary inclusion on `H₁` is covered by connecting images of the relative disk span. | XL, open |
| [I4XCoreBoundary.lean](source/I4XCoreBoundary.lean), `subtractCoreMap_preimage_minusBoundary`, `subtractCoreMap_isClosedEmbedding` | I4b–c. Realizes the actual core as a closed embedding and computes the preimage of the actual minus boundary. The finite union comparison `CorePairH1Leaf R` remains open. | M, compiled |
| [I4XPreservation.lean](source/I4XPreservation.lean), `CocoreRemovalPreserveLeaf R` | I4d. Preserve Inv1–3 from the actual cocore skeleton to the new tail, for every allowed result. The preceding transfer from the old tail is proved. | XL, open. `preserveLeaf_of_cocore_removal` compiled |

The frontier flow is defined on a relatively compact neighborhood of the full neat level. The proof bounds the level away from the critical threshold on the boundary of that neighborhood. It uses this gap to paste by the identity and show that the inward buffer stays in the chosen neighborhood during the deformation. The seam in the trace-to-core comparison is handled with a cutoff on the new frontier buffer, via `Mathlib/Topology/UrysohnsLemma.lean`, `exists_continuous_zero_one_of_isCompact'`. The first homotopy moves the side buffer into the trace. The second reparametrizes the actual `res.retract_core` by that cutoff.

For compact-side finite generation, `Mathlib/Topology/Compactness/Compact.lean` supplies `IsCompact.elim_finite_subcover` on the open components. `DG/External/CanonicalTopology/Topology/Homology/ZeroHomologyMaps.lean` supplies `integralZeroVertexClass_eq_of_joined`. `ZeroChainClasses.lean` supplies `integralZeroChainClass_surjective`. The proof uses the original singular zero-chain basis and the actual bottom and top retractions. `Mathlib/RingTheory/Finiteness/Finsupp.lean` supplies `Module.Finite.of_exact`, applied to the range of the original connecting homomorphism.

The strongest compiled endpoint is `Poincare4D.H1.Handle.I4X.i4GeometryWR21_of_remaining_leaves` in `I4XFinal`. It retains the seven inputs named in [LANE_STATUS.md](LANE_STATUS.md).

`I4XLocalCoreHomology.lean` proves that each actual allowed model core pair has zero relative `H₁`. The curved part of a mixed core boundary is path connected via normalized line segments, and it meets the flat diameter. The closed model domain is convex. `DG/External/CanonicalTopology/Topology/Homology/ConnectedZeroHomology.lean` supplies `integralSingularHomologyZeroMapEquiv`. The pair long exact sequence then gives the vanishing. The remaining finite-union step is excision across the attachment seams.

[I4XCorePair.lean](source/I4XCorePair.lean) gives the exact finite-attachment comparison `CorePairAttachmentExcisionLeaf R`, which asks for surjectivity of the sum of the actual relative degree-one core inclusions into `(coreBase B, minusBoundary n X)`. The degree-one domain is a product of the computed zero groups. `corePairH1Leaf_of_attachment_excision` compiles the deduction of `CorePairH1Leaf R`. The required open cover must keep the core boundaries and the original relative base paired through the actual attaching seams.
