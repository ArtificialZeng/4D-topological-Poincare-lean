# HANDOFF — LEAD-CX-PCOLL-A2 continuation 8

2026-11-16. PARTIAL; ready for lead takeover. The hJ-only fundamentalInjectivityProduced_holds theorem remains UNPROVED. This run worked ONLY on injectivity, not embedding. No genuine collision was found or certified. Original poincare_4d_topological is INCOMPLETE.

## Ordered case table

K=closed core, F=left cone, L=local middle, T=right cone, O=outside. D=proved. Z=negative depth excluded; zero-depth extended annulus remains. M=positive zero-weight regime proved; negative/active regime remains. B=common junction box proved; far case remains. G=outside coordinate recovery and same-inverse-domain injection proved; global outside diagonal remains. Every reversed ordered pair follows by symmetry.

| source/target | K | F | L | T | O |
|---|---|---|---|---|---|
| K | D | Z | D | Z | Z |
| F | Z | D | M | D | B |
| L | D | M | D | M | D |
| T | Z | D | M | D | B |
| O | Z | B | D | B | G |

Closed suppliers: core_inj, same_cone_inj, actual_local_inj, different_cones_ne, pieceMap_local_ne_outside, and new core_ne_local. Common-box cone/outside is now closed by new cone_outside_near_ne, using the correct jLift at the left port. Positive zero-weight cone/local uses the accepted positive_zero_weight_cone_ne_local. Boundary supplies every zero/negative-depth exclusion through zero_ne_negative.

## Official exits

All official 001 exits are 0, with exit-0 probes first:

PCA2OutsideCase9 (119), PCA2CoreCase9 (120), PCA2OutsideBox9 (121), PCA2RadialCase9 (123), PCA2NearOutside9 (124), PCA2CasesRemaining9 (125), PCA2InjFinal (127), PCA2Audit9 (128). All source hashes match receipts; no watchdog kills or new official failures; every new module <=300 lines. Accepted modules were not edited/rebuilt.

Audit9: 50 modules, 542 declarations, 386 theorem declarations, closure 43921; only propext/Quot.sound/Classical.choice. Unknown constants throw. The obsolete UniformAssemblyAvailable is rejected. Both frozen statements and all input manifests verify. PROVENANCE9.json and FROZEN_INPUTS9.sha256 pin the output.

## Exact compiled final theorem — CONDITIONAL

```lean
Poincare4D.ParentCollarLead.PCA2.fundamentalInjectivityProduced_of_remaining_cases
    (hJ : junctionSmallTarget)
    (hR : PCA2.RemainingInjectionCases hJ) : PCA2.FundamentalInjectivityProduced hJ
```

The requested hJ-only producer is not present. RemainingInjectionCases is an explicit Prop-valued input, not an axiom or an established producer. Its four fields are quantified only over chosenTube outputs:

1. core_other: core versus nonlocal noncore. coreOther_of_zero_annulus in PCA2InjFinal reduces it to the zero-depth extended annulus; negative depth is already supplied by boundary.
2. cone_local: only negative-sign or nonzero-weight regimes. Positive zero weight is supplied internally.
3. cone_far: only lifted outside points not in the common box. The common-box case is supplied internally.
4. outside: full outside diagonal on the extended disk. outsideDiagonal_of_gamma supplies it from the still-unproved sufficient planar strip condition OutsideGammaInjective.

All ordered and reversed phase cases are assembled in PCA2InjFinal. No hidden arbitrary-preparation assembly hypothesis is used. The four inputs are NOT proved jointly true here.

## Checks of the lead's six facts

Probe 115 exit 0 checks every cited formula/inclusion/representative lemma. FACT_CHECKS9.md gives exact consequences. Two distinctions remain essential:

- Outside inclusion injection recovers equal parentCoord; outsidePolarReadout_left recovers equal outsideF, NOT the original q. Time/Re-zeta recovery still requires planar gamma-strip injection. PCA2OutsideCase9 formalizes this exact reduction on the extended disk; a common local inverse domain is no longer the only recorded route.
- The radial row is not affine in true depth. PCA2RadialCase9 proves a general midpoint inequality, including sigma=1/8 and depths 0,1/4096,1/2048. This refutes the shortcut's affinity premise only; it is not an actual collision case.

The lead's common-box cone/outside argument is now implemented completely, including outside angular windows, port membership and block agreement. The far case is still open. The core/local case is now complete, including the zero-depth annulus. Core versus other nonlocal annular pieces is still open. The junction certificate excludes the closed core itself, through the box condition Im x<0 or delta<norm zeta.

REPORT.md details proof scope and remaining mathematics. PLAN9.md contains the full case table and its final update. All earlier reports/checkpoint updates, failed probes and WIP are preserved in continuation_history/ and dev/probe/. No network, agents, Git mutation, installs, environment changes or outside-scope writes occurred. Stop here with the four explicit proof gaps; do not report the requested hJ-only producer as proved.
