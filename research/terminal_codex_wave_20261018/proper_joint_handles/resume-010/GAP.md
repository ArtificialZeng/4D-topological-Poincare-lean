# Exact remaining finite handle crossing

The finite aggregate modification and its comparison to the ENTIRE original upper sublevel are now constructed, including arbitrary multiplicity at one original critical value. The finite handle crossing itself is NOT complete.

## Immediate missing map

Fix the actual `F : JointFamily U g f0 f1 u v N`, a value `c` in `(u,v)`, an actual point `p : LevelCluster U g u v c`, and original end regularity at c. `exists_actual_cluster_scales` produces `T : ClusterScales U F c`. Let

* `I := LevelCluster U g u v c` (all actual points at c, with its proved finite instance),
* `epsilon := T.b/4`, `k_i := F.interior.k i.val`,
* `D_i := roundingChart (clusterChart U F c i)`, `q_i := T.q i`,
* `L := SublevelSpace g (c-epsilon)`,
* `A := Sigma (fun i:I => Handle.AttachingRegion k_i (5-k_i))`,
* `B := Sigma (fun i:I => Handle.StandardHandle k_i (5-k_i))`.

The actual attaching inclusion sends `(i,a)` to `(i,Handle.attachingInclusion _ _ a)`. The actual attaching map `phi : A -> L` has point value

    (roundingAttaching D_i q_i a).val
      = D_i.chi (modelHandleMap _ q_i.epsilon q_i.r
          (Handle.attachingInclusion _ _ a)).

Its lower membership follows from `roundingAttaching_height` and `(T.scales i).1`; its complete lower face follows from `roundingHandle_full_lower_preimage`. These are accepted proved references with these actual numerical q_i. The definitions of this sigma adjunction have not yet been added to Lean in resume010.

The missing theorem must CONSTRUCT

    DifferentialGeometry.Topology.AdjunctionSpace inclusion phi
      ≃ₜ SublevelSpace T.rounded c

with its actual lower and cell formulas, inverse/bijectivity, continuity, and protected-set preimage equations. This is not an input to any proved theorem here, and is not replaced by a homeomorphism to a lower-sublevel-plus-one-handle union.

The cell-i formula should be the existing `handleRoundEmbedding` for D_i,q_i. The lower formula must combine the existing `morseCapRoundedLowerRound` maps on their disjoint actual original handle neighborhoods and be identity outside them. One cannot simply insert each old one-handle lower map independently: its target is an individual rounded sublevel. The simultaneous lower map, continuity at support boundaries, disjoint image/injectivity, and coverage of the aggregate rounded sublevel still need a finite gluing proof. Reference `Topology/Attachment/Union.lean` and `Handle/Attachment/Basic.lean` provide genuine general adjunction realization machinery; they do not themselves supply this simultaneous rounded realization.

Once that missing map A is constructed, the final original-upper map is literally

    A.trans G.roundedToOriginalUpper

where `G` is already constructed in `ActualNativeClusterComparisons`. `G.roundedToOriginalUpper` and its inverse are jointly continuous, map the entire aggregate rounded sublevel onto the entire original upper `g <= c+epsilon`, preserve separate bottom/top membership, and fix the original Deep sublevel in both directions. No further local ODE, native-boundary extension, completeness, or aggregate comparison-field premise is missing for this composition.

## Other outstanding scope

1. Several distinct critical values in a larger original band require ordering the finite values, constructing the successive common-value finite attachments, and composing with the accepted006 original regular-slab products. No global distinct-critical-values condition was imposed; this composition remains unproved.
2. Original end-critical values are explicitly excluded by the retained end-regularity-at-c condition. Half-handle crossings at the two ends remain open.
3. The new flow protects the deep sublevel and preserves both complete ends. Prescribed overlap equality with an independently chosen accepted006 regular flow is not proved. The compact rounding modifications avoid the old end boxes; this does not assert that the endpoint flow fixes every old end box pointwise.
4. Full handle calculus, DET, S2, and the original topological four-dimensional Poincare theorem remain incomplete. The genuine original compatible smoothing c/hc remains explicit and unchanged.
