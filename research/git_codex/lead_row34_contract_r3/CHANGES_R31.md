# Rows 3–4 contract R3.1

The R3 freeze remains the record of the original contract. R3.1 changes the B7 assumptions consumed by Theorems 4.2 and 4.4. B8 uses the existing `CleanAnnulus` and `CleanCollar` read. The A9 geometry and the clauses depending on it are assigned to R3.2.

| R3 declaration | R3.1 declaration and reason |
|---|---|
| `SubTower`, `subTowerTarget` | `Row34R31.SubTower` adds smoothness and derivative injectivity at native open block-interior points. This excludes the reviewer's non-smooth interior reparametrization where the crease is introduced. It adds no smoothness at seams or the physical rim. `Row34R31.actualSubTower` uses the canonical branch and its proved derivatives, and `unarySubTower` instantiates the revised target on the unary pinned host. |
| `Graft`, `graftTarget` at height three | `Row34R31.Graft h41 G pin` is exactly `B7Theorem42Actual.Placement` for the certified half-compression collars. The selected sub-towers, children and root map are all fixed before taking the derivative read `graftTarget h41`. `actualGraft` produces the whole topological placement from the named `theorem41Strong` input. The smooth placement remains open. This avoids quantifying over unrelated choices of a thinned root or allowing child reparametrizations of the canonical maps. |
| `graftPi1Target` | `Row34R31.graftPi1Target h41` reads the exterior and based upper inclusion of that same actual placement. B7c uses specialization to the actual paste, whose exact root map and incoming mark are supplied by `B7Theorem42Actual.thinnedRoot`. No independent universal root-thinning compatibility axiom is needed. |
| `graftTarget`, `addendumSevenTarget` at height five | `graftSevenTarget` and `addendumSevenTarget` fix the canonical branches via `sevenBranches`, take the child reembeddings produced by Theorem 4.3, and require agreement through depth three in the intermediate graft. The exact compressed upper image in the R3 result is retained. The high graft and addendum remain open. Its checked choices are the canonical branches and the protected spines. The height-five whole-paste producer and its root read are still needed. |
| `theorem42Strong_of`, `theorem44Strong_of` | The R3.1 proofs consume those specialized leaves and have the original conclusions. `row4_of_strong_inputs` returns the six original conclusions with Theorem 4.1 as upstream input while R3.2 is developed. |

## Reviewer probe and witnesses

`R3CB7ReviewProbe` reproduces the topological precomposition kernel and the V-crease obstruction to a C¹ half-space description. The analytic obstruction applies when the chart image really is that closed subgraph in a neighborhood. The reviewer did not compile a complete wild graft input with such a local chart in a specific tower, or a theorem of type `¬ Row34R3.graftTarget`. R3.1 uses the selected canonical branch independently of that remaining global realization.

The canonical block-interior branch and the actual marked thinned root are occupied on the pinned tower. The whole four-stage topological graft has the exact producer `actualGraft`, conditional on Theorem 4.1. Its child input, the smooth placement, and the higher whole graft remain upstream open. These conditional reductions do not supply closed actual occupants of those objects.

The statement digest is in `STATEMENT_FREEZE_R31.sha256`. Official build receipts are in `build/`.

## Theorem 4.3 dependencies

| Construction | Compiled read | Remaining exact type |
|---|---|---|
| Actual Theorem 4.2 exterior and upper fundamental groups | `graftPi1Target_of_actual` transfers the roof comparison through the literal retraction square and reads the matched upper components in one word system. | `actualRoofComparisonTarget h41 G pin` and `Nonempty (ActualRootWords h41 G pin)`, universally over pinned hosts. [R3CB7ActualPi1](r31_support/source/R3CB7ActualPi1.lean) |
| Embedded shadow on the actual graft | `actualShadowTopRead` computes the unique torus contact and excludes every other terminal torus. `actualShadowCutsTarget_of_rayAccess` uses compact last contact, its continuity criterion and the inner physical-boundary read. `embeddedShadowStrong_of_actual` uses the unchanged shadow records. | `actualShadowTarget h41` on the selected paste. For the literal last-block rays, it suffices to prove `actualShadowRayAccessTarget h41`. The latter asks each ray to enter the actual inner image at positive height and approach the final contact from inside along that ray. [R3CB8ShadowConsumer](source/R3CB8ShadowConsumer.lean) · [R3CB8ActualCut](source/R3CB8ActualCut.lean) |
| Corrected collar | `annulusExtension_eq` fixes the exact extension on the closed strip. `correctedCollarOfActualTori` uses `actualCollarTorusPush` at every port and keeps the same shadows. The signed right-face calculation gives actual-stage incidence for the literal radial push and complementary native jets. The full annulus must retain that incidence on its open strip. | `actualSelectedCollarTarget h41` for the selected chain. The sufficient universal type is `actualTorusCorrectionTarget`. Both choose a `CorrectedAnnulusFamily` together with `Nonempty (CorrectedCollarGeometry F)` in its atlas. [R3CB8CorrectionReduction](source/R3CB8CorrectionReduction.lean) |
| Matched successors and iteration | `lastBottom` is the unique continuous lift into the boundary of the actual last entry. `MatchedSuccessor.append` composes the next embedding and retains the preceding entries and their equations. `theorem43Strong_of_actual` uses the exact old conclusion. | `actualMatchedPortTarget h41 hs` selects the persistent port injection and constructs its corrected `PortCollar` with top equal to `lastBottom`. [R3CB8ActualSuccessor](source/R3CB8ActualSuccessor.lean) |
| Triangular stage | `chain_stage_agrees` and `chain_embedded_spine` derive the three protected spine reads for the actual last entry. | `triangularNeighbourhoodTarget` supplies the compact smooth carrier of that entry and its overall nullity, exterior π₁ and upper nullity reads. [R3CB9LastTower](source/R3CB9LastTower.lean) |

The shadow, corrected annulus, geometric dual spheres and matched corrected successor still lack closed actual inhabitants. The local coordinate and carrier calculations use the actual positive-port construction. The reductions that take completed collars are VACUOUS PENDING ACTUAL INPUT.

Row 10 consumes the thirteen-layer family with three protected spines. The higher graft requires agreement through depth three before the addendum returns agreement through depth two. The remaining producers of Theorem 4.3 and the higher graft and addendum still stand between this packet and `PlacementFamilyLeaf`.

### Actual-input checks

| Proofs | Actual-input status |
|---|---|
| `subTowerTarget_holds`, `actual_thinnedRoot_has_mark` | NON-VACUOUS on `unaryHost`. The root mark is occupied before the child reembeddings are chosen. |
| `vCrease_not_C1_halfSpace`, `creaseShear_read` | NON-VACUOUS in the explicit four-dimensional local model. The reparametrization and off-strip identities are kernels for the review probe. |
| `center_torus_hit_iff`, `actualShadowTopRead`, the ray height and separation reads | NON-VACUOUS for the actual terminal generator. `unary_terminal_top_contact` and the audit exercise the marked radius and height. |
| `annulusExtension_eq`, `rightArmFlow`, `radial_angular_independent` | NON-VACUOUS for the actual terminal ray and the signed local coordinates. |
| `actual_graft_from_41`, B7c roof and word transport, `theorem42Strong_of`, `theorem44Strong_of` | VACUOUS PENDING ACTUAL THEOREM 4.1 AND REEMBEDDING INPUTS. The selected whole topological placement has its compiled producer once the chosen Theorem 4.1 family is supplied. |
| Inner frontier, compact last contact, cut assembly and full embedded-shadow reduction | The topological and analytic kernels compile. The supplier application is VACUOUS PENDING ACTUAL INNER-BOUNDARY ACCESS. |
| Corrected annulus and immersed collar assemblers, boundary lift, chain append and triangular-stage reductions | VACUOUS PENDING ACTUAL SHADOWS, CORRECTIONS AND MATCHED PORTS. |

`annulusUnion_negligible_of_ordered_steps` composes the individual deletion maps at every basepoint of the final complement. Its exact remaining inputs are final path connectedness and the inclusion-induced π₁ bijection for each individual deletion. Its use on the actual corrected family is VACUOUS PENDING THE ANNULI AND DUAL SPHERES. The separate throwing axiom check and official receipt are in [R3CB8AnnulusPi1](r31_support/source/R3CB8AnnulusPi1.lean).
