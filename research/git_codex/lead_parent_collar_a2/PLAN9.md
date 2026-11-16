# Continuation 8: fundamental injectivity only

2026-11-16. Claude leads. No embedding work this run. New modules only, <=300 lines, probe then official build. K=closed core; F=left cone (j=false); L=local middle; T=right cone (j=true); O=outside. Off core, the phase classifier is F:[0,eta), L:[eta,1/2-eta], T:(1/2-eta,1/2], O:(1/2,1). The pinned O formula also holds at 1/2 and 1; endpoints agree with their other formulas.

| ordered source/target | K | F | L | T | O |
|---|---|---|---|---|---|
| K | core_inj | boundary excludes negative depth; zero annulus open | same | same | same |
| F | symmetric K/F | same_cone_inj | positive zero-weight exclusion; other regimes open | different_cones_ne | common-box certificate route planned; far open |
| L | symmetric K/L | symmetric F/L | actual_local_inj | positive zero-weight exclusion; other regimes open | pieceMap_local_ne_outside |
| T | symmetric K/T | different_cones_ne reversed | symmetric L/T | same_cone_inj | common-box certificate route planned; far open |
| O | symmetric K/O | symmetric F/O | pieceMap_local_ne_outside reversed | symmetric T/O | same_outside_inverse_domain_inj on one inverse domain; global open |

Every symmetric case follows by reversing equality. Core/negative-depth exclusion will be packaged using the accepted boundary field and trace; zero-depth annular exclusion is not supplied by boundary alone.

Probe all six cited facts. The frozen raw piece table and pinned formulas are already accepted; give typed consumers. Outside inclusion injectivity recovers equal Outside coordinates. outsidePolarReadout_left then gives equal outsideF values (true depth, gamma base and normal angle); it does not itself return q. Check the remaining planar injectivity requirement explicitly. The older parentCoord_injOn domain has disk radius delta, not delta+epsilon.

For a common junction box, use the exact jDisk_jOut identity and the shifted outside phase q+jLift j. Build port membership and angular windows on the outside half of the actual box, then cdisk/jDisk injection and the junction certificate identify the two source points. Prove this without choosing a global pieceMap preimage.

The proposed depth replacement must be checked against collarRadius1/2, which contain sqrt(sigma^2+D^2); jLocalR2 leaves the normal row unchanged. Prove a finite nonaffinity witness if the affine shortcut is invalid, then retain monotone/image tests as the remaining route. A failed shortcut is not a counterexample to the target or to a case family.

For far pairs use the quotient representative equation and the accepted strict local/outside exclusion. No full-chart disjointness assumption is used. Any actual collision must be reported with both points; no numerical diagnostic is treated as such a collision. Finish with case table status, Audit9, REPORT and HANDOFF; never claim the final producer unless every case closes.

## Final case-table update (2026-11-16)

D=proved (reverse ordered pair by symmetry); Z=negative depth excluded, zero-depth annulus still open; M=positive zero-weight regime proved, negative/active regimes open; B=common box proved, far case open; G=global outside diagonal open (coordinate recovery and common inverse-domain case proved).

| source/target | K | F | L | T | O |
|---|---|---|---|---|---|
| K | D core_inj | Z | D core_ne_local | Z | Z |
| F | Z | D same_cone_inj | M | D different_cones_ne | B |
| L | D core_ne_local | M | D actual_local_inj | M | D pieceMap_local_ne_outside |
| T | Z | D different_cones_ne | M | D same_cone_inj | B |
| O | Z | B | D pieceMap_local_ne_outside | B | G |

New B supplier: cone_outside_near_ne in PCA2NearOutside9, with exact left-port jLift. New K/L supplier: core_ne_local in PCA2CoreCase9, with exact core local and outside trace formulas. RemainingInjectionCases has exactly four fields on chosenTube outputs: core_other, cone_local (only M's unproved regimes), cone_far (only B's far part), outside (G). PCA2InjFinal assembles the full 25-case table under those explicit fields. No unconditional fundamentalInjectivityProduced_holds proof is asserted.
