# CLR final proof plan — cone versus local (2026-11-16)

Requested theorem: Poincare4D.ParentCollarLead.coneLocalRemainingCase_holds (hJ : junctionSmallTarget) {n} sign k N epsilon0 hepsilon0 : PCA2.ConeLocalRemainingCase (PCA2.chosenTube hJ sign k epsilon0 hepsilon0) N. In fact CLR.remaining_case_prepared proves the case for EVERY PreparedTube, with no additional preparation hypothesis. Both signs and all weights are covered.

## Definition and certificate check

Cone coordinate X=jSide j*(Re x-jTau j) is in [0,eta); the local parameter is in [eta,1/2-eta]. Both points are parent-side noncore. PreparedTube retains eta<=1/128, epsilon<=eta/16, an IsProfile with L=1/4, and transverse norm<delta+epsilon<=1/16. The arbitrary hJ witness does not expose the coercivity packet's p,c,r; using a different packet existential would not certify that particular chosenTube. The final proof instead uses explicit separation estimates and the actual local inverse. The proposed single-map premise IS proved: throughout the adjacent local interval, including both endpoints, weight=0 and jPolarR2=jLocalR.

## Actual proof chain

1. CLRGeometry: W=regDepth <5epsilon/4. Nonzero weight forces 2X<W, hence X<5eta/128. Entire adjacent local interval has zero weight and zero lowering cutoff.
2. CLRRadius: at t in [-1/64,0] and |Re zeta|<=1/16, outwardCoefficient<=2. Projection gives portRadius+2t<=norm(gamma(t,u)-1). Reflection covers the other port, yielding the exact outside base radius bound portRadius-4X. No float certificate is used in Lean.
3. CLRPositiveOrder / CLRPositiveCase: positive signed phase of the local polar row is X+2*cutGap<eta, since cutGap<=(eta-X)/16. The outside signed phase is <=8X<5eta/16 in active weight. Convex blending gives phase<eta for all weights, contradicting the local interval phase. The inactive case agrees with the prior A2 proof.
4. CLRNegativeBase: for the WHOLE local interval, the signed base parameter obeys |sigma|<gap-eta. This uses the exact PL graph's three branches and graph regularization error, not an assumption that the entire local interval stays in a port chart.
5. CLRNegativeOrder / CLRActiveCase: negative active cone radial gap is >gap-eta/2. The zero-depth base identity follows from the already-pinned base_zero_phase; graph depth error is <=W/2, lowering <=eta/16 and 2*(rightParameter-leftParameter)<=9. The outside gap is >=gap-4X. Convexity and X<5eta/128 separate the cone from the global local interval's radial gap.
6. CLRPolarInverse: patchCoord of jDisk(jLocalR) is exactly collarRealR. A pi-centered disk inverse uses the full global negative local angle windows, and proves actual negative polar recovery from realization equality. No unproved branch or angle separation is assumed.
7. CLRInverseBounds / CLRLowering: for zero cone weight only the base radius is lowered by A=cutGap. Recovered true depth changes by <=4A/3 and sigma changes by <=A. Joint bounds are graph: |delta d|+3|delta t|; weight: 4|delta d|+8|delta sigma|; profile/depth: |delta D|+|delta Re zeta|/4. The unchanged imaginary zeta is recovered exactly. Writing B,S,Z,W for absolute beta,sigma,Re-zeta,width differences gives B<=S/2+W/4, Z<=4B+4S+W, W<=D+Z/4. The scalar budget proves longitudinal difference<=12A. Since 2*(rightParameter-leftParameter)>=4, phase difference<=3A<=3*(eta-X)/16<eta-X. Thus no local point can collide in the final negative zero-weight case.
8. CLRRemaining assembles all signs and weights, and specializes the stronger prepared-tube theorem to chosenTube hJ.

## Passing from formulas to actual points

Each exclusion uses pieceMap_cone_formula and pieceMap_local_formula. The cdisk_out branch is separated by local_point_ne_outside. The inner branch uses localInclusion injectivity and realization_symm, followed by the appropriate scalar readout or the checked polar inverse. Consequently the proof covers the entire local middle interval. No unresolved end-of-port corridor or far local phase is omitted.

Float evidence: dev/num/phase_scan.py and phase_scan.json contain 144000 samples over both signs, both ports, three scales and actual thin-profile bounds; no collision candidate was found. These scans guided the inverse estimate and are NOT Lean evidence.

Modules are <=300 lines, each probed to exit0 before its first official build. CLRAudit checks the exact full requested theorem type, the unchanged ConeLocalRemainingCase body, all owned declarations and complete constant closure, rejecting unknowns, unsafe/partial roots/closure, owned implementation overrides and axioms outside std3. INPUTS.sha256 binds proof/supplier source-object-receipt evidence; final EVIDENCE.json and DELIVERY.sha256 bind the audit receipt and final reports. All writes stay in this new CLR scope. The old junction and active A2 scopes remain read-only. Original full poincare_4d_topological remains INCOMPLETE.
