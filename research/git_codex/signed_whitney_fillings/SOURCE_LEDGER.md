# Exact source and supplier ledger

Only the needed actual APIs/supplier receipts were read. No predecessor proof was rebuilt or re-audited and no broad source census was performed. `DEPENDENCIES.json` records selected source/object hashes; `CLI4_SUPPLIER.json` records the actual arriving supplier.

| Read-only source | Exact API consumed |
| --- | --- |
| `../whiskered_whitney_nullhomotopy/source/WhiskeredLabelTarget.lean` | `SheetWhiskers`, `whiskeredIntersectionLabel`: actual original paths and labels in the full based fundamental group. No label is defined as the desired Whitney-loop class. |
| `../whiskered_whitney_nullhomotopy/source/SimplyConnectedSourceComparison.lean` | `whiskered_label_source_choice`: the existing genuine source-path choice theorem, not re-proved here. |
| `../whiskered_whitney_nullhomotopy/source/SphereArcLift.lean` | `sphereTwo_source_simplyConnected`: existing proved simple connectivity of the same genuine metric unit S². `PathConnectedSpace.somePath` supplies the internally chosen actual source paths. |
| `../whiskered_whitney_nullhomotopy/source/WhiskeredWhitneyConsumer.lean` | `sphereWhiskeredWhitneyTarget_holds`: actual same-label clean-circle nullhomotopy and exact continuous closed-disk filling, without ambient SC. |
| `../clean_sphere_arcs/source/CleanSphereArcsTarget.lean` | The original `SphereTwo`, literal `SphereSheetArcConclusion`, and entire original common-image ranges. |
| `../clean_sphere_arcs/source/CleanSphereSheetArcs.lean` | `cleanSphereSheetArcsTarget_holds`, reused in the individual-pair Core. No finite-avoidance construction is duplicated. |
| `../actual_whitney_circle_filling/source/WhitneyCircleGeometry.lean` | Original `circleMap`, `circleMap_range` and its closed-embedding result. The Final uses the exact range identity on CLI4's same original arcs. |
| `../actual_det_level_component/source/ActualDETComponentTarget.lean` | Original `LevelComponent U g c v₀`, the literal inherited-topology component used by the native Final. |

DS204 source:

`/Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/DS-204-group-ring-sign-pairing/GroupRingSignPairing.lean`

The exact producer is `Poincare4D.GroupRingSignPairing.exists_label_preserving_opposite_pairing`, author receipt `build/GroupRingSignPairing-002.json`. It takes a Fintype index set, arbitrary group G, all signs ±1 and the **true Finsupp signed sum zero**, then produces a label-preserving, sign-reversing, fixed-point-free involutive equivalence. We instantiate its index with the entire actual intersection and G with its actual based fundamental group. Its DS097 pairing proof is not duplicated. Source/object identity is checked against that existing receipt, not re-proved.

CLI4 source:

`/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/simultaneous_sphere_arcs/source/SimultaneousOriginalSheets.lean`

The exact arriving producer is `Poincare4D.SimultaneousSphereArcs.original_sheets_of_endpoint_enumeration`, author receipt `build/SimultaneousOriginalSheets-002.json`. It takes original injective sphere maps, an actual finite injective endpoint enumeration whose **entire range equals the actual sheet intersection**, and produces original clean arc pairs with pairwise disjoint whole boundary unions. The current source/object identities match that receipt. Its hard finite point-movement and sphere-network proof is CLI4's, consumed read-only.

Our new `positiveEndpoints_bijective` supplies the interface enumeration by orienting DS204's produced pairs toward their positive representatives. It only proves endpoint bijectivity from the already produced sign-reversing involution; it proves no planar/spherical disjoint-network theorem and no group-ring pairing theorem.

Mathlib APIs are the actual installed version at `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/formal/.lake/packages/mathlib/Mathlib`. The inherited pin is `56a005855ea17e0b0958f73ec801ae140b0a1679` (not rechecked with Git):

- `FundamentalGroup`, `FundamentalGroup.fromPath` and `mul_def` from `AlgebraicTopology/FundamentalGroupoid/FundamentalGroup.lean` preserve the actual nonabelian label group and warn about chronological composition convention.
- `Finsupp.single` and finite sum notation are used in the exact same signed-zero statement as DS204, without replacing it by total integer-sum zero.
- `Set.Finite.fintype` supplies the complete finite actual-intersection enumeration. Positive subtype finiteness does not require inhabitance.

No actual geometric sign comparison, group-ring vanishing, ambient simple connectivity, normal framing, immersion, embedded-disk or handle-cancellation theorem is assumed as a hidden supplier.
