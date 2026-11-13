# HANDOFF — LEAD-CX-PCOLL-A2 continuation 3

Updated 2026-11-14. **PARTIAL / four chosen-output predicates remain open.** Claude leads. Original `poincare_4d_topological` is INCOMPLETE. No questions pending.

## Items and official builds

| `PCA2JunctionSmall` | DONE: new frozen target; forgetting implication proved | 001: 0 | 24 |
| `PCA2SmallData` | DONE: cap and profile/width preparation | 001: 0 | 63 |
| `PCA2ConeControl` | DONE: profile-independent compact radial control | 001: 0 | 85 |
| `PCA2ConeMem` | DONE: all actual cone membership; normal boundary bounds | 001: 0, 002: 0 | 269 |
| `PCA2SmallChoice` | DONE: actual selected coordinates from the small hypothesis | 001: 0 | 51 |
| `PCA2Boundary` | DONE: complete boundary field | 001: 0 | 149 |
| `PCA2OffOuter` | DONE: complete off_outer field | 001: 0 | 81 |
| `PCA2OffTubes` | PARTIAL: closed-core labels; full field conditional on annular exclusion | 001: 0 | 51 |
| `PCA2Inj` | PARTIAL: same-cone injection with angular assumptions and integer bookkeeping; global injection open | 001: 0 | 90 |
| `PCA2Emb` | PARTIAL: actual polar embedding; relative block embedding open | 001: 0 | 27 |
| `PCA2SmoothNeg` | PARTIAL: actual local polar smoothness; canonical both-direction compatibility open | 001: 0 | 32 |
| `PCA2MainS` | CONDITIONAL on four actual-output predicates | 001: 0 | 51 |
| `PCA2Audit4` | PASS: conditional proof closure only | 001: 0 | 103 |

All official exits are 0. ConeMem has two identical-byte successful receipts because of a duplicate invocation; every other new module has one official build. All latest hashes match; no watchdog kills. Accepted/frozen older modules and excluded PCA2Candidate/PCA2Coords were not edited/rebuilt.

0. PLAN4 exists before new Lean; etaCap=1/128 passed 33792 scalar membership samples and 1200 cross-interface Newton starts (no sampled failure/collision). Numeric evidence only.
1. New PCA2JunctionSmall is frozen by STATEMENT_FREEZE_A2S.sha256; exact analytic body copied unchanged. Forgetting implication to uniform proved; small target itself is the upstream worker's hypothesis.
2. SmallData supplies eta<=1/128 AND any requested smaller positive cap, epsilon<=eta/16, kappa/eta<1/16 and one profile for both actual analytic certificates.
3. ConeControl/ConeMem prove actual membership of ALL parent cone points through compactness at the exact junction slices, before selecting eta. Request eta<=controlRadius/2. SmallChoice constructs accepted PieceParameters and the existing pieceMap with no coordinate assumptions. No restricted S map is necessary.
4. Boundary and off_outer fields are fully proved. Off_tubes, inj, emb and smooth_neg remain open in the precise forms below, with actual partial reductions/producers compiled.
5. MainS compiles the exact conditional below; the uniform/small-only theorem is not proved. Joint satisfiability of its extra fields is not certified.
6. Audit4 official 001 exit 0: 23 modules, 316 owned declarations, 215 theorem declarations including generated ones, closure 43419, only standard axioms. It rejects the superseded universal-preparation assembly assumption.

## Exact final theorem: CONDITIONAL

```lean
Poincare4D.ParentCollarLead.pcollA2TargetR2_of_junctionSmall
    (hJ : junctionSmallTarget)
    (hT : PCA2.OffTubesAnnulusProduced hJ)
    (hI : PCA2.FundamentalInjectivityProduced hJ)
    (hE : PCA2.EmbProduced hJ)
    (hS : PCA2.SmoothNegProduced hJ) : pcollA2TargetR2
```

All four predicates refer ONLY to chosenTube(hJ,sign,k,epsilon0,hpositive) outputs. They do not range over arbitrary preparations. They are definitions of unproved propositions, not new axioms. Cone membership, boundary and off_outer require no such input. Frozen ParentCollarR2/pcollA2TargetR2 were not changed.

## Remaining mathematics, in usable form

- OffTubesAnnulusProduced: zero-depth extended-annular points do not meet ANY attach map. The boundary field and core tube-label disjointness are already proved, so this alone supplies off_tubes. A route is to lift raw pieces into the own-label component of actualMap, then use the fixed core trace and injection. The actual component/annular proof remains open.
- FundamentalInjectivityProduced: the actual produced map is injective on [0,1) phases. Inj module already supplies same-cone quotient injection under angular-window bounds and all integer-shift bookkeeping. Missing: angular-window producer and cross-piece region ordering. Half-length phase windows do not by themselves give this global injection.
- EmbProduced: full relative open embedding into the block on all phase windows, including the closed core. Actual negative polar open embeddings exist, but passage to the block and the zero-depth closed core is unproved.
- SmoothNegProduced: both transitions with EACH canonical block chart. Actual local polar smoothness exists; inverse equality with the SAME canonical chart remains unproved.

No field was marked false; no explicit counterexample was found. Diagnostic 066-PCA2ResidualProbe4 exits 1 on precisely these four open propositions. Further probes are diagnostic, not evidence.

## Nonvacuity/satisfiability limitation

Actual coordinate data are formally inhabited under hJ and exclude the review's false eta=1/32 regime: eta<=1/128 and the positive compact geometric threshold, epsilon<=eta/16, kappa/eta<1/16. All cone points have proved membership. That repairs the previous bad-preparation issue.

The four additional geometric predicates have NOT been proved jointly satisfiable. Their mathematical route is described in PLAN4; numerical diagnostics do not certify it. Thus MainS must not be reported as a nonvacuous A2 resolution, and the requested satisfiability validation is still open. This is the stop condition for the run.

## Provenance and boundaries

REPORT.md has full theorem/status details. STATEMENT_FREEZE_A2.sha256 is unchanged; STATEMENT_FREEZE_A2S.sha256 verifies the new frozen statement. FROZEN_INPUTS4.sha256 and PROVENANCE4.json identify exact sources; DELIVERABLES4.sha256 covers final artifacts. Audit4 checks type/value constant closure and the forbidden old assembly assumption.

All work stayed inside scope; no network, agents, Git mutation, installs, environment/toolchain/configuration edits or dependency rebuilds. All new modules <=400 lines. Stop here with WIP and failed diagnostics preserved; no new task dispatch or priority change.

Continuation 4 item 1 DONE: PCA2Certified probe 068 exit 0; official 001 exit 0. The certificate uses producedCollar's exact eta/lam and chosenTube.rho/disk_lt/rho_lt/small.data.good. Hypotheses exactly match accepted MainS: hJ plus OffTubesAnnulusProduced, FundamentalInjectivityProduced, EmbProduced, SmoothNegProduced. Staged certificate source/object hashes verified against imports/SBA5R4Certified/PROVENANCE.json. Item 2 angular numeric check: 67584 samples passed both exact angular windows; max alpha deviation .031202884, theta .069590216, min normal .124511719. Not a proof.

Continuation 4 module checkpoint: PCA2AngleBounds probe 072 exit 0; official 001 exit 0. It proves the smooth-weight range, centered arg window, positive outside gammaY, normal-angle window, and generic phase perturbation bounds with existing dependencies only. The initially attempted Mathlib.Analysis.Real.Pi.Bounds import is unavailable on the staged path and was removed before official build; no environment or dependency rebuild was used. Actual InjAngles proof is in probe. Regions work keeps the exact distinction between whole chart ranges and the narrower phase-ordered images: full cReg overlaps both whole local/outside chart ranges, so coarse pairwise disjointness cannot be assumed.

Continuation 4 checkpoint: PCA2InjAngles probe 075 and official 001 both exit 0. Actual produced local/outside cone angles satisfy both strict centered windows; cone_angles_produced supplies jPolarOK with no angular hypothesis. Frozen after successful receipt. Cross-piece ordering and the relative block embedding remain open.

Continuation 4 checkpoint: PCA2InjRegions probe 076 and official 001 both exit 0. The two port cReg images of a patch are disjoint. Explicit exact witnesses prove each complete cReg overlaps the whole local and outside chart ranges; these are not counterexamples to actual piece-map injection. Adjacent-piece separation must use narrower phase-ordered images, still open. Frozen after receipt.

Continuation 4 checkpoint: PCA2InjMain probe 078 and official 001 exit 0. parent_cone_box and parent_noncore_depth discharge all used-cone side conditions; same_cone_inj has no angular/box/depth assumptions. different_cones_ne and complete fundamental closed-core core_inj are proved. FundamentalInjectivityProduced itself remains open (local/outside/adjacent actual images). No predicate was removed. Frozen after receipt.

Continuation 4 checkpoint: PCA2EmbMain probe 082 and official 001 exit 0. isOpenEmbedding_polarBlock is an actual relative block chart on PolarHalf, including normal_radius = normalRadius; polarBlock_comp_iff reduces a parametrized cone embedding exactly to the polar half-space map. Phase-window injection follows from FundamentalInjectivityProduced, and embProduced_of_continuous_open isolates continuity/openness of the actual map. EmbProduced is NOT proved: relative openness of the produced parametrization at its closed core and compatible piece pasting remain open. Frozen after receipt.
