# Actual open neighborhoods and joint parameter smoothness

This second increment adds two new mathematical modules without changing or recompiling the frozen first four.

`NativeJointEndFamilies` proves joint smoothness on the original W times the real comparison parameter, using the existing joint end profile. `NativeEndNeighborhoods` constructs one explicit actual open neighborhood containing the entire original bottom/top half-box. It is the inverse image of the open smooth Morse-chart core; the top uses the original inclusion U -> P. Both actual families are jointly smooth on the whole neighborhood times R and natively noncritical there for all s in [0,1] under the existing delta bound. No IsManifold assumption or new atlas is introduced.

Successful official 4.35 receipts and sixteen all-own standard-three-axiom queries are recorded separately in neighborhood-verification.json. This is author verification, not milestone semantic acceptance.

## Exact remaining source boundary for finite patching

The original BottomFamily.value and TopFamily.value certify the formula for g **on the closed half-box only**. They do not imply that formula on the larger open neighborhoods just constructed. In `exists_joint_family`, construction first has boxes inside NB intersect N or NT intersect N, then stores only containment in N. Hence the original NB/NT product-region containment is discarded by that record projection.

For a finite perturbation agreeing with g on a surrounding open seam, retain the original hBform/hTform and full box containment in their original NB/NT (or prove a producer returning them from the same original Morse data). The existing box-value equation alone cannot be promoted to open-neighborhood equality. This increment makes no such promotion and supplies no global patch or whole-old-lower pointwise-fixing claim.
