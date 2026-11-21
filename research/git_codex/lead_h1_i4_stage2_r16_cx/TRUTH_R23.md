# R23 Stage 2 truth check

The frozen R23 modules are dependencies. No proposition in those modules was changed.

| Input under test | Result |
| --- | --- |
| Rank bound zero | `I4S.h2GenBound_zero_iff` and `I4S.stage2_zero_rank` are compiled. The homology group is already subsingleton. Any requested fixed length can be padded by empty steps. |
| Equal upper indices | When `m < b₁ = b₂`, the source and target band are the same nonempty-eligible open strip. `BandRelPi1From` still requires relative path straightening in that strip. Equality does not imply an empty strip. If `b₁ ≤ m`, `I4S.band_eq_empty_of_upper_le` gives the empty strip. Its relative path test has no inputs. Stage 2 then requires an empty frontier. |
| Disconnected arch-free frontier | `I4ArchFree` is injectivity of the corner-to-frontier component map. `FrontierComponentsMeetSide` supplies surjectivity. Together they match components and impose no connectedness. The existing Hurewicz loop theorem has an explicit connected-frontier premise. The compiled `I4S.split_cyclic_requires_mixed_generator` shows why an arbitrary rank bound cannot silently be reinterpreted as a bound on the number of generators supported in individual summands. |
| Constant interior loop | `I4S.anchored_constant_disk_collar_input` supplies an actual constant disk in the first positive anchored tail and a band neighborhood within the physical interior. The I5 germ theorem supplies embedded circles homotopic to this constant boundary. |
| Loop on a physical side | `I4S.no_physical_side_point_in_collar_open` excludes this disk input because the whole disk lies in an open subset of the physical interior. This degenerate case has no input to the frozen collar. |
| Relative path straightening versus absolute nullity | The compiled `I4S.circle_cylinder_relative_pi1_and_nonnullloop` has relative path straightening and an absolute non-null loop. `I4S.model_relative_class_not_represented_from_frontier` gives a nonzero relative H₂ class in a cylinder model with one corner and no frontier-only relative disk representative. This model tests the inference outside the `OriginalRealization` signature. |

## Actual producer chain

`I4C.exists_anchored_r23_realization` supplies the ambient anchored realization and `stagesMeetFrontier`.
`improveTarget_two_of_W`, fed by `i3GeometryW`, is the producer of the preceding stage carrying `InvUpTo 3`.
The assembled preceding stage still depends on the remaining I3 leaves. The Stage 2 tail and its rank bound are supplied by `I4Stage1ArchFree` and the band test is transferred by its final conjunct.
An anchored R by itself supplies neither the positive-rank Stage 2 tail nor its band test.

## Verdict on the frozen statements

The input cases above do not refute any of the three frozen statements. They expose two invalid shortcuts in the proposed Stage 2 proof: representing an arbitrary generator by a single loop on a disconnected frontier, and treating its relative straightening as an absolute disk. A test of either shortcut is evidence about that inference alone. No compiled counter-instance to the full Stage 2 contract or justified one-line change to the frozen assembly was established in this truth check.

The fixed-band iteration has a further obligation. A handle supported in `band R m b₂` may change the frontier outside `band R m b₁`. The given relative path straightening only starts in the smaller band, so the new frontier and next generator cannot be fed to it by reusing the original hypotheses.

The current conditional assembly can be applied to a proof of the source-band residue by passing `controlled_generator_step_of_source_band_disk R hDisk` as its generator-step argument. This is a checked reduction and leaves the disk clause open. Neither counterexample justifies changing the frozen assembly.
