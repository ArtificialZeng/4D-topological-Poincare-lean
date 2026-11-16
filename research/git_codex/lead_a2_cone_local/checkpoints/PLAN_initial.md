# CLR plan — cone/local remaining case (2026-11-16)

Target is exactly PCA2.ConeLocalRemainingCase (chosenTube hJ sign k epsilon0 hepsilon0) N, with arbitrary junctionSmallTarget input. No old junction source or active A2 source may be changed.

Definition check: cone X=jSide*j(Re x-tau) lies in [0,eta); local phase lies in [eta,1/2-eta]. Both points are parent-side noncore. The remaining disjunction is negative sign OR nonzero cone weight. Formula identities are PCA2Separation.pieceMap_cone_formula and pieceMap_local_formula. The cdisk-out branch is already separated by local_point_ne_outside; in the inner branch localInclusion injectivity gives equality in the local realization.

ChosenTube uses Classical.choice of exists_prepared_tube. SmallPreparation retains eta<=1/128, epsilon<=eta/16, kappa/eta<1/16 and the frozen box certificate. It DOES NOT retain the p,c,epsilon,r of pcj_actual_uniform_packet4. Hence directly invoking the existential packet at its own eta does not certify the arbitrary chosenTube eta/profile. The frozen hJ supplies injectivity only inside its box. This is an interface limitation of the proposed proof route, not a counterexample.

Step 1 CLRGeometry (actual bounds, no added hypotheses): prove W<=5epsilon/4 on the parent strip, active weight implies X<W/2<5eta/128, and on the entire adjacent local interval the weight and lowering cutoff vanish, so jPolarR2=jLocalR. This verifies the single-formula premise, including the common face.

Step 2 attempt a quantitative separation/extension. The active cone is confined to a much thinner substrip than the box. The local chart may end at a corner; angular-window lemmas alone give valid argument representatives, not longitudinal separation. Explore the local inverse phase of the cone image numerically and prove appropriate estimates. On the positive sign a scalar phase readout is affine in the port polar radii; its zero-weight estimate already exists and can be extended if the outside radial row is controlled. On the negative sign regularized graph and angle inversion enter; no affine-depth shortcut is valid (PCA2RadialCase9).

Step 3 integrate a uniform actual derivative bound on a convex enlargement if such a bound can be proved for the actual chosen preparation; otherwise use a direct recovered-phase inequality across the face. Reuse pinned formulas and the same port representatives. Every unsuccessful construction/probe is preserved.

Probes must exit 0 before each official build; max300 lines/module and three official builds/module. CLRAudit will throw on unsafe/partial/unknown closure constants and any axioms beyond std3, and report honestly if the requested full target remains open. HANDOFF updated first and after every module. Original Poincare theorem remains INCOMPLETE.

## Negative inverse route being tried

Zero weight changes only the port base radius, by A=cutGap. If equality to a local polar point can be unwrapped, sigma changes by |A| and recovered true depth changes by at most 4|A|/3. Proposed inverse chain (all differences nonnegative): dBeta <= (dW+dSigma)/2; dZeta <= 2*dBeta+2*dSigma+dW; dW <= dDepth+dZeta/4; dLong <= dBeta+2*dSigma+dW/2. Thus dW<=25A/6 and dLong<=20A/3<7A. Since 2*jRL>=1/2, phase shift<=14A<=7/8*(eta-X)<eta-X. This would close negative zero weight. The intermediate functional inequalities and branch unwrapping must be proved, not assumed. Active weight also changes angle and normal rows and requires additional quantitative jump bounds; radial/angular windows alone do not give these.
