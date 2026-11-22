# Row 4 leaves after D1/D2

Names resolve in `Poincare4D.Row4Revision2`. Unaffected leaves resolve to their original `Row4Design` declarations.

| Leaf | Status |
|---|---|
| A9 `a9Target` | Open |
| B4a `lemma31MovesTarget` | Open |
| B4b `geometricDualNegligibleTarget` | Open |
| B5 `towerNeighbourhoodTarget` | Open |
| B7a `subTowerTarget` | Proved by `subTowerTarget_holds` in `R4XInhabit.lean` |
| B7b `graftTarget` | Open. `actualUpper` and `actualUpper_image` in `R4XInhabit.lean` prove the revised upper clause for the actual 4.2 paste. |
| B7c `graftPi1Target` | Open |
| B8a `restrictTowerTarget` | Open |
| B8s `embeddedShadowStrong` | Open |
| B8c `collarCorrectionTarget` | Open |
| B8 step `collarChainStepTarget` | Open |
| B9 `triangularStageTarget` | Open |
| B10 `addendumFiveTarget` | Open |
| B10′ `addendumSevenTarget` | Open |

The actual 4.2 placement takes `h41 : theorem41Strong`, `G : GeometricTower Q 3` and `pin : BlockPin G`. The chart family is `certifiedCollars Q`. On those inputs `actualGraft` and `actualGraft_agrees` require the additional open hypothesis `actualPlacementSmooth h41 G pin`.
