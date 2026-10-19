# Actual finite end-pair homeomorphism preserves both original ends

Author: Codex subagent `/root/progress_deepseek` (not external DeepSeek).

The new consumer proves that root's SAME `endRegionPair A i` and `endCellPastingHomeomorph A` preserve membership in each original bottom/top end in both directions. It does not reconstruct the finite gluing, original pair maps, native physical charts, frontiers, or flow.

## Proved actual interfaces

Namespace `Poincare4D.NativeEndPairBoundaryPreservation`, import `NativeEndBoundaryPreservation`:

- `endRegionPair_ends_iff A i x`: the actual local pair maps x into the original bottom iff x was in the bottom, and into the original top iff x was in the top.
- `endRegionPair_symm_ends_iff A i y`: both corresponding iff statements for the true inverse local homeomorphism.
- `endCellPastingHomeomorph_ends_iff A x`: both original-end membership iff statements for the actual simultaneous finite end-cell attachment homeomorphism.
- `endCellPastingHomeomorph_symm_ends_iff A y`: both original-end iff statements for its true inverse.

Each statement refers directly to `Set.range (ProperCobordism.bottom (U : Set P))` and `Set.range (ProperCobordism.top (U : Set P))` in the SAME actual W. These are setwise end-preservation statements, not claims that each endpoint is fixed pointwise.

The original source is `{x | interiorBaseline A x ≤ c-A.b/4} ∪ ⋃ i, endCell A i`, retaining every original interior correction. The original target is `{x | normalizedFamily A (x,0) ≤ 0}`. Neither set nor any original cell is altered.

## Proof and reuse

The range-versus-physical-height facts already exist as `NativeSuspensionFlow.product_bottom_iff_height` and `product_top_iff_height` in historical `ProductBoundaryInvariance.lean`. They omit all manifold/ChartedSpace assumptions. The two private local readings instantiate the unused product parameter at zero; the actual equivalences are consumed rather than assumed or reproved.

For each bottom physical region, `bottomRegion_bounds` and the original `e≤1` prove actual height <1/2. Every point of that original region is therefore outside the original top. For each top physical region, the original inward-height estimate proves physical height >1/2, excluding the original bottom. These strict bounds, exported as `bottom_region_height_lt_half` and `top_region_height_gt_half`, are outputs of original A/F geometry; no new separation premise is added.

The own-end iff for each local region pair is exactly `ActualNativeJointEndPair.nativeBottomGlobalPair_end_iff` or `nativeTopGlobalPair_end_iff`. The original setCongr/transports defining `endRegionPair` retain point values, so those proved original face equalities apply directly. Both source and target of the local pair lie in its same original region; the opposite-end exclusions therefore establish both iff statements.

Globally, if x lies in any original region, root's actual `endCellPastingHomeomorph_on_region` identifies its point value with the corresponding original local pair. If x lies in none, x lies outside all original region interiors and root's actual `endCellPastingHomeomorph_outside_interiors` gives literal identity. This proves both global iff statements without assuming end preservation of the finite glue. The inverse versions follow from the actual homeomorphism inverse law and the forward iff, not from an independently postulated inverse map.

## Assumptions and limits

Inputs are exactly original F/A with the existing topology, Euclidean4 charted-space and T2 hypotheses used by root's finite-pasting homeomorphism. There is no extra smoothness, physical-height iff, region containment, end-preservation, flow, or intended product hypothesis. Root's three mathematical source files were read and imported, never edited. Frozen root proof/source provenance is recorded in dependency-sources.json.

This closes end-membership preservation of the actual finite simultaneous **end-cell** attachment. It does not by itself assemble interior handles with the end-cell attachment, produce complete global handle calculus, cancel 2/3 handles, prove the proper h-cobordism product, construct Whitney disks, prove DET or smoothing, or complete the original topological Poincaré theorem.

## Verification

Official Lean 4.35.0 compiles the actual saved final mathematical source and Audit with exit 0 and zero warnings. Audit includes all owned declarations including private/generated items, rejects owned axioms/unsafe/partial/implementedBy, and permits only propext/Classical.choice/Quot.sound transitively. It prints the exact local/global forward/inverse types and principal #print axioms reports. Final source hashes, exact receipts and owned count are in verification.json; compiler logs are retained under build/.
