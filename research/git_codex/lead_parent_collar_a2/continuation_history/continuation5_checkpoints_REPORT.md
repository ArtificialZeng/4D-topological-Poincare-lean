# LEAD-CX-PCOLL-A2 continuation 4 report

2026-11-14. PARTIAL. Claude leads. Item 1 is complete with exactly its requested hypotheses. FundamentalInjectivityProduced and EmbProduced remain open. The requested PCA2MainS2 reduction to junctionSmallTarget plus only OffTubesAnnulusProduced and SmoothNegProduced is NOT proved. No counterexample to either target or either residual field was found. The original poincare_4d_topological remains INCOMPLETE.

## Official results

| New module | Probe exit-0 run | Official receipt | Exit | Lines | Proved scope |
|---|---:|---|---:|---:|---|
| PCA2Certified | 068 | build/PCA2Certified-001.json | 0 | 49 | Certified target with the same five hypotheses as MainS |
| PCA2AngleBounds | 072 | build/PCA2AngleBounds-001.json | 0 | 147 | Outside angular estimates and local phase perturbation estimates |
| PCA2InjAngles | 075 | build/PCA2InjAngles-001.json | 0 | 164 | Actual produced cone jPolarOK, including both strict angular windows |
| PCA2InjRegions | 076 | build/PCA2InjRegions-001.json | 0 | 80 | Opposite port regions are disjoint; whole-chart overlaps proved |
| PCA2InjMain | 078 | build/PCA2InjMain-001.json | 0 | 106 | Complete same-cone injection, opposite-cone exclusion, closed-core injection |
| PCA2EmbMain | 082 | build/PCA2EmbMain-001.json | 0 | 118 | Relative polar/block chart including closed normal face; phase-window injection reduction |
| PCA2Audit5 | 083 | build/PCA2Audit5-001.json | 0 | 117 | Cumulative throwing closure/hash audit and exact theorem consumers |

Each new module was probed successfully before its sole official build. There were no new official failed builds or watchdog kills. All seven current source hashes equal both hashes in their official receipts. Every source with an exit-0 receipt was left unchanged after its successful build. No accepted module was rebuilt. PROVENANCE5.json records receipt/source hashes and audit counts.

## Exact certified theorem: conditional

```lean
Poincare4D.ParentCollarLead.pcollA2CertifiedTargetR2_of_junctionSmall
    (hJ : junctionSmallTarget)
    (hT : PCA2.OffTubesAnnulusProduced hJ)
    (hI : PCA2.FundamentalInjectivityProduced hJ)
    (hE : PCA2.EmbProduced hJ)
    (hS : PCA2.SmoothNegProduced hJ) : pcollA2CertifiedTargetR2
```

This supplies exactly pcollA2CertifiedTargetR2 from the staged SBA5R4Certified object. producedCollar reuses collar_of_residual with accepted field suppliers. producedCollar_certified supplies chosenTube.rho, disk_lt, rho_lt and small.data.good. Thus the junction body is at the resulting collar's own eta/profile. It is not a certificate transported from another cutoff or from an unrelated collar. Staged certificate source and object hashes match imports/SBA5R4Certified/PROVENANCE.json.

The existing noncertified theorem remains:

```lean
pcollA2TargetR2_of_junctionSmall
    (hJ : junctionSmallTarget)
    (hT : PCA2.OffTubesAnnulusProduced hJ)
    (hI : PCA2.FundamentalInjectivityProduced hJ)
    (hE : PCA2.EmbProduced hJ)
    (hS : PCA2.SmoothNegProduced hJ) : pcollA2TargetR2
```

All four Produced predicates remain exactly the accepted definitions, quantified only over actual chosenTube outputs. No other worker's predicates were renamed, edited or attacked. Their joint satisfiability is not established here.

## Item 2: results and precise remaining injection work

The numerical check preceded the angular proof: 67584 samples at eta=1/128, both signs and junctions, kappa/eta up to 1/16, epsilon/eta up to 1/16. Max |alpha-pi/2|=.03120288367253643; max |theta-pi/2|=.06959021609316118; min normal radius=.12451171875. dev/num/check_angles5.py and its JSON/log reproduce the diagnostic. These numbers are not used as proof.

cone_angles_produced proves jPolarOK for every actual parent cone point. The proof uses the accepted compact radial threshold, forces the outer linear PL graph branches at zero depth, bounds the regularized phase change, proves the explicit outside gammaY positive, and uses the convex weight. No angular hypothesis remains in same_cone_inj. parent_cone_box and parent_noncore_depth discharge the other assumptions of the accepted cone_block_inj.

cdisk_left_ne_right proves disjointness of the two entire port-disk regions of one patch directly from their definitions and the quotient inclusions. different_cones_ne applies this to actual pieceMap values. core_inj uses the attaching-map closed embedding and the fundamental phase interval, including all zero-depth closed-disk points.

The broad local/outside chart ranges cannot serve as the other pairwise-disjoint regions. cReg_overlaps_local gives an exact polar witness with base radius 3/16 and normal radius 1/16; cReg_overlaps_outside uses base radius 3/8 and normal radius 1/16. Both use polar phase pair (0,0), any sign, either port. These witnesses refute coarse whole-chart disjointness, not actual piece-map injection. The actual phase-ordered local/cone/outside images have not been separated.

Remaining: local and outside injection after unwrapping angles on the extended transverse disk; adjacent cone/local and cone/outside ordered-image membership and separation; core versus noncore separation. The accepted integer-shift bookkeeping is ready once fundamental injection is supplied. FundamentalInjectivityProduced itself is not a theorem in this output.

## Item 3: results and precise remaining embedding work

isOpenEmbedding_cdisk proves the whole relative cReg chart is an open embedding into the actual block. isOpenEmbedding_polarDisk and isOpenEmbedding_polarBlock prove an open embedding from PolarHalf, defined by jPolarOK and normal row <= normalRadius. This includes the closed normal face. The proof uses the exact jDisk inverse, the relative topology, and isOpen_cdisk_image.

polarBlock_comp_iff reduces a parametrized block cone embedding exactly to its polar half-space parametrization. phase_window_injective removes all integer shifts on phase windows once fundamental injection is available. embProduced_of_continuous_open is an explicit reduction, not a producer: continuity and IsOpenMap of every actual phase-window restriction remain inputs.

Remaining: continuity of the actual piecewise map through the closed core and interfaces, and relative openness of its parametrization there. An ambient local inverse on a noncore analytic box alone does not prove the zero-depth closed-core obligation. EmbProduced itself is not proved.

## Item 4 and audit

No PCA2MainS2 module or theorem with only the two other worker predicates was produced. Removing hI or hE without their proofs would be unjustified. The exact certified and noncertified conditionals above are the final available target statements.

PCA2Audit5 official 001 exit 0: 29 owned modules, 366 declarations, 259 theorem declarations (including generated ones), constant closure 43634. It throws on unknown constants, unsafe/partial closure declarations, and every axiom outside propext, Quot.sound, Classical.choice. The closure does not use the superseded UniformAssemblyAvailable assumption. The source imports PCA2Main only through the existing constructor's safe dependencies; the obsolete assembly predicate is absent from the proof closure. Frozen input manifests and both statement freezes verify. FROZEN_INPUTS5.sha256 additionally pins all six new proof modules and the staged certificate object/provenance.

All writes stayed inside the allocated scope. No network, subagents, Git mutations, installs, environment/toolchain/configuration edits or dependency rebuilds were used. Failed probes and all WIP are preserved. HANDOFF.md records the mathematical block. Earlier continuation reports/checkpoint updates are preserved in continuation_history/.

Continuation 5 checkpoint: PCA2ReadoutDef probe 084 exit 0, official 001 exit 0. ReadoutLaw states exact phase-modulo-integers recovery, WindowReadoutContinuous states continuity of the SAME map on each phase-window image. readout_fundamental_inj proves the requested formal implication. No readout existence is asserted. A possible topological obstruction on the periodic core is being checked in new modules; no accepted source was edited or rebuilt.

Continuation 5 checkpoint: PCA2ReadoutAgree probe 087 exit 0; official 001 exit 0. The actual coreLoop is continuous and equals pieceMap(coreParam t); coreLoop 1 = coreLoop 0. The zero core point belongs to both window images centered at 0 and 1. Exact real local lifts returning these phases disagree by 1. This is the required periodic identification, not a forbidden collision. The full modulo-law continuity obstruction is being checked in PCA2ReadoutLeft.

Continuation 5 checkpoint: PCA2ReadoutLeft probe 089 exit 0, official 001 exit 0. no_single_window_continuous_readout proves that ReadoutLaw and WindowReadoutContinuous cannot hold for one R, already on the actual continuous closed core. no_produced_continuous_readout specializes to chosenTube. This is a proved obstruction to the specified intermediate construction, not an A2 counterexample. Stop the real-phase single-readout branch; audit and final handoff follow.
