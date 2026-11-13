# Current result — uniform junction allocation complete

Exact junctionUniformTarget_holds and per-junction corollary officially compiled and audited in PCJJunctionUniform3 / PCJAudit3. Both j share eta,c chosen before profiles. Detailed fixed formulas and pre-code derivation are in TRANSFER3_CHAIN.md; receipts and hashes in EVIDENCE3.json. Original full Poincare theorem incomplete. Historical plans below are retained as history.

---

# LEAD-CX-PCOLL-JUNCTION — bounded execution plan

Authority: current LEADERSHIP.json, Claude lead, exact exclusive scope only. No network, agents, mutable Git, environment edits, or outside-scope writes. Original theorem remains INCOMPLETE.

## Constants and numerical prerequisite

Numerical candidate eta0 = 1/1024, c = 1/1024; scan kappa = c*eta0 = 1/1048576. Thus eta0 < 0.009 and kappa/eta0 <= 1/1024 < 1/8. These rational constraints will be proved; their quantitative sufficiency for the target is NOT inferred from floats. The final existential c may need to shrink after J2.

`dev/num/pcj_scan.py` loads the reviewer transcription read-only (runpy, no import cache). `dev/num/pcj_scan.json` records 1080 finite-difference determinants per sign/junction: positive sign [-2.000664,-0.248046], negative sign [-7.543094,-0.746381]. Sampled D/Dtilde spans [0,1], with three tube radii, core/annulus, cone and cutoff points. FLOAT evidence only: no uniform estimates, collision exclusion, or proof. Profile ramp width 4*kappa/c, chosen conservatively for the transition derivative. The scan is not a formal Lipschitz certificate.

## Exact desired interfaces (not claims of completion)

Write F = jPolarR2 negative j lam eta0, B = jBoxR2 j delta rho eta0, P = B intersect {q | q.1.im <= 0}, U = B intersect {q | q.1.im < 0}. Shared hypotheses exactly as in the frozen target: 0 < delta < rho < 1/16, IsProfile lam delta L kappa, L <= c, kappa <= c*eta0.

* J0: `ContDiffOn R infinity F B`. Sublemmas: positive regularized depth on B; smooth profile composed with norm even at zero (profile is identically zero near zero); smooth cutoff despite absolute value at X=0 (locally constant there); local-radius nonvanishing and outside argument chart conditions.
* J1: chain-rule decomposition `fderiv R F q = fderiv R local2 q + w(q) smul (fderiv R out q - fderiv R local2 q) + (fderiv R w q).smulRight (out(q)-local2(q))`. Model family uses y=2*s_j*X/W and t=D/W in [0,1], not just y. The radial derivative of lowering includes -dW+dD in the cutoff core, so the Im x coefficient must retain t. The decomposition alone is not a model error bound.
* J2: uniform derivative error bound tending to zero with eta0,L,kappa/eta0, relative to the TWO-parameter model. In particular `d(phi*(W-D)) = (W-D)*dphi + phi*(dW-dD)`, including zeta derivatives. Cutoff assumption explicitly `kappa <= c*eta0`. A scalar cutoff derivative bound is only a prerequisite, not J2.
* J3: with some p>0 and mu>0, `mu*nsq(q-r) <= jPair p j (F q-F r) (q-r)` for q,r in U, extended to P by shifting Im x down and continuity. This requires the revised model coercivity, not old JunctionBlend soft estimates.
* J4: `InjOn F P`, `(fderiv R F q).IsInvertible` for q in P, and `IsOpen (F '' U)`. Use J3 for injectivity, quantitative derivative coercivity for invertibility, and IFT for openness.
* Final exact proposition: `Poincare4D.ParentCollarLead.pcollA3JunctionTargetR2`, unchanged in frozen PCollStatementsR2; both Bool values, both junctions.

## Module and evidence policy

Modules start PCJ, <=400 lines. Start with PCJDomain, then PCJCutoff and smoothness/derivative/model modules as actual proofs permit. Each accepted module is probed first, officially built before the next, and recorded in REPORT.md and HANDOFF.md. At most three failed proof attempts per module; retain failed candidates and diagnostic logs. Continue independent prerequisites after a blocked node. No hypothesis-to-target wrapper counts as a proof of the target.

PCJAudit must check exact completed interfaces, every declaration from accepted owned modules, safety flags and transitive constant closure; unknown constants and any axiom outside propext/Classical.choice/Quot.sound throw. Audit states remaining gaps explicitly.

Scan implementation corrected before final evidence: W uses the full sampled norm hypot(zr,zi), matching the frozen formula exactly. Counts/signs unchanged; listed extrema are the corrected run.

## Terminal implementation status

The exact accepted interfaces are recorded in source/PCJExactTypes.lean (official exit 0); the twelve mathematical source files contain 46 theorems and seven definitions. J0 achieved. J1/J2 partial, J3/J4 conditional, original/frozen full targets unproved. PCJIntegration, PCJTransfer and PCJAudit stopped at three failed probes. Exact-type examples export no constants; the audit's attempt to collect that module as nonempty is the last blocked administrative gate. Full closure audit has not passed. See final REPORT.md and HANDOFF.md.

## Continuation numeric prerequisite (before PCJTransfer2)

`dev/num/pcj_strip2.py/json` samples the full normalized strip and densely samples the active overlap near |X|/eta=1/2, D/eta=1. Per sign and each ratio 1/1024,1/128,1/8: about 604,000 points, including 5,839–5,920 active overlap points. Stable log arithmetic is essential: max log10 mismatch at chosen 1/1024 is about -3,643,120 (positive) and -3,643,119.55 (negative). The direct double difference teff-t loses these values; its tiny nonzero values at 1/8 are cancellation noise, not reliable mismatch estimates. All sampled effective-coefficient*slope minus stable mismatch are nonnegative, and the model energy margin p*(1/4-E/2) remains positive. Floats only. No numerical need to shrink eta=1/1024 or kappa/eta<=1/1024; the proof will still shrink c depending on a finite transition-derivative bound, inside the frozen existential, to certify absorption.

Exact route: if stD(y)!=0 and phi!=1, then |X|>eta/2, y in [0,1], hence W>=eta. Since W-D<=kappa, 1-D/W<=(kappa/eta); thus |teff-t|<=(kappa/eta) and E<= (kappa/eta)*(A+2)*jB. This replaces any reliance on exponentially tiny floats.

## Final continuation checkpoint

Ten new mathematical modules are officially compiled and included in Audit2-002 (std3 closure PASS). The cutoff mismatch and new independent-depth local C1/Taylor producers, actual-local substitution and full weight derivative are proved. The full actual blend/coercivity assembly PCJTransfer2 is a 272-line unaccepted candidate, stopped after probes 058/059/060 exit 1. Its observed compiler obligations are in HANDOFF.md. No frozen-target inhabitant is supplied; both signs and original theorem remain unproved.
