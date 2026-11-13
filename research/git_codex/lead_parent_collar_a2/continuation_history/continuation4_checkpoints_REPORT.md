# LEAD-CX-PCOLL-A2 continuation 3 — small-scale construction and four open fields

Updated 2026-11-14; allocation dated 2026-11-13. Claude leads. **The implication from junctionSmallTarget alone remains UNPROVED.** Original `poincare_4d_topological` is INCOMPLETE.

## Item 0 — plan and numeric truth check

PLAN4.md was written before the first new Lean invocation, with seven arguments, constants, actual file:line suppliers, and named missing steps. It was subsequently updated with results/progress. The reviewer model definitions were copied into this scope as `dev/num/model4.py` without executing external files or editing them. `dev/num/check4.py` uses only the standard Python library.

The initial etaCap=1/128 passed; no lowering was needed. Twelve cases cover both signs, both junctions and kappa/eta =1/64,1/32,1/16. There were 33792 sampled used-cone points. Minimum strict base lower margin was 0.071520058..., minimum base upper margin 0.25, maximum normal excess 0. Maximum sampled radial slope across the interface was about -0.301241. All 1200 deterministic Newton starts converged, with zero accepted cross-interface collisions. Results are in `dev/num/check4_results.json` and `check4.log`.

These are finite floating diagnostics, not a proof of global injection or satisfiability of the remaining fields. The formal membership proof below uses compactness and exact identities, not the numerical results.

## Official module status and exit codes

Every new module was probed successfully before its official build. All latest receipt hashes match current exact source bytes; every attempt has identical before/after source hashes. No official attempt failed or was watchdog-killed. Modules are at most 269 lines (field cap 400).

| Module | Exact status | Attempt: official exit | Lines |
| --- | --- | --- | --- |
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

PCA2ConeMem was accidentally built officially twice on identical bytes. Both 001/002 exit 0 and match current source; this duplicate invocation is disclosed and preserved, rather than hidden/reset. Every other new module was officially built once. No accepted or excluded older Lean source was edited or rebuilt.

## Item 1 — exact statement freeze

`PCA2JunctionSmall.lean` defines the requested `junctionSmallTarget`. It universally accepts a positive requested eta1 before choosing eta0,c, with eta0<=eta1 and eta0<=1/32, and the exact old analytic body after `forall j`. A byte comparison of that body with frozen `PCA2JunctionUniform.lean` returned true.

`STATEMENT_FREEZE_A2S.sha256` records the exact new module. The old `STATEMENT_FREEZE_A2.sha256` is unchanged and still verifies. The only producer theorem in the new statement module is:

```lean
junctionUniformTarget_of_junctionSmall :
  junctionSmallTarget → junctionUniformTarget
```

No proof or axiom of junctionSmallTarget is supplied; it is the upstream analytic hypothesis.

## Items 2–3 — actual small preparation and cone membership proved

`PCA2SmallData.prepare_small` calls accepted `exists_small_data` at eta/2; it does not copy the accepted profile proof. It requests eta<=min(eta1,1/128), selects the profile afterwards, and supplies epsilon<=eta/16, kappa/eta<1/16, the original profile/width bounds, and both analytic certificates at the SAME eta. `prepare_small_tube` also leaves strict outside-strip room for the actual tube radius.

`PCA2ConeControl` proves a profile-independent uniform radial neighborhood of the exact junction slices. Its local radial model has independent true depth, profile value and longitudinal displacement parameters. At parameter zero the base row is exactly portRadius for every transverse point in the closed 1/16-disk. Global continuity of the local radial formula and the outside base norm, compactness of that disk, and the generalized tube lemma supply a positive threshold. Both signs and junctions are included.

`PCA2ConeMem.controlRadius` selects one such positive threshold per sign, common to both junctions. The preparation requests eta<=controlRadius/2 BEFORE choosing its analytic witnesses. The real parameter triple has norm<eta; consequently both original base rows stay within 1/32 of portRadius. The cutoff correction is between zero and kappa. Convex combination then proves exactly:

- `normalRadius < (jPolarR2 ...).1.re`;
- `(jPolarR2 ...).1.re < 1/2`;
- `|(jPolarR2 ...).1.im| <= normalRadius`.

The normal row also satisfies true-depth bounds between normalRadius-D and normalRadius-D/2, hence its boundary norm occurs exactly at D=0. These statements hold for **all** parent cone points at the selected scale, including zero-depth closed-core points. No restricted membership field, PieceParametersS or pieceMapS is needed.

`PCA2SmallChoice.chosenTube hJ sign k epsilon0 hpositive` is the fixed actual output of that preparation. Its `.coordinates` constructs every field of accepted PieceParameters, including cone membership via the new theorem. It has no unproved coordinate-membership input. The accepted pieceMap, periodicity, trace and all pinned formulas are reused by calling their lemmas.

Thus the negative-sign bad regime eta=1/32 is formally excluded: actual eta<=1/128<0.0092, in addition to the possibly much smaller compact radial threshold. No map-dependent scale is shrunk after invoking the analytic hypothesis. The old universal-preparation assembly proposition is not used.

## Item 4 — exact status of the six fields

**Boundary: proved.** PCA2Boundary establishes the complete boundary equivalence for the actual selected map. The core branch uses explicitAttachMap_mem_boundary. The local branch uses exact radial norms, the original local inclusion boundary law and true-depth radius bounds. The cone branch uses cdisk_interior_iff and the new true-depth normal boundary identity. The outside branch uses the actual outside chart law, strict base norm below outerRadius and the normal radius normalRadius+Im x. Phase reduction preserves Im x.

**Off outer: proved.** PCA2OffOuter even proves the field for every accepted PieceParameters map, not merely the selected one. Local points are disjoint from the corrected outer mark via the original quotient disjointness; outside points have strictly smaller base norm; cdisk reduces to these two cases; core points use the original explicitAttachMap_ne_correctedMark.

**Off tubes: open only on the annulus.** PCA2OffTubes proves closed-core collision labels k'=k for arbitrary source counts using original disjoint_tubes. The proved boundary law forces every attach-map collision to depth zero. The full field follows from the remaining `OffTubesAnnulusProduced hJ`: exclusion of collisions at Im x=0 and norm(zeta)>delta for the actual chosen outputs. That predicate is not proved.

**Injection: open globally.** PCA2Inj proves same-cone block injection from the uniform polar InjOn, cdisk injection and explicit angular-window hypotheses. It also proves all phase-reduction and integer-shift bookkeeping: `FundamentalInjectivityProduced hJ`, injection of the actual map on the normalized [0,1) fundamental domain, implies the full requested integer-shift field. The missing angular-window producer and cross-piece region-ordering proof are not assumed silently. Local phase windows have length 1/2, so their local injection cannot alone rule out global winding/multiple-sheet behavior.

**Embedding: open in the block.** PCA2Emb supplies the actual negative polar-box embedding through the accepted analytic inverse-function theorem. `EmbProduced hJ` is exactly the still-unproved open embedding into the block on every phase window, including the closed core, for the actual chosen outputs.

**Smooth negative compatibility: open canonically.** PCA2SmoothNeg supplies the actual chosen local polar smoothness through PCA2Smooth. `SmoothNegProduced hJ` is exactly both compatibility directions with every actual canonical block chart, for chosen outputs. A local smooth inverse of another polar chart is not substituted for the canonical inverse.

No field was disproved, and no explicit counterexample was found. Numerical passes do not establish their truth.

## Item 5 — exact conditional theorem and hypotheses

Compiled in PCA2MainS, and this is its FULL hypothesis list:

```lean
Poincare4D.ParentCollarLead.pcollA2TargetR2_of_junctionSmall
    (hJ : junctionSmallTarget)
    (hT : PCA2.OffTubesAnnulusProduced hJ)
    (hI : PCA2.FundamentalInjectivityProduced hJ)
    (hE : PCA2.EmbProduced hJ)
    (hS : PCA2.SmoothNegProduced hJ) : pcollA2TargetR2
```

The four named predicates quantify only over original task inputs n/sign/k/N/positive epsilon0, and the maps/widths produced by the SINGLE fixed `chosenTube hJ ...` function. There is no quantification over every preparation and no use of UniformAssemblyAvailable. Cone membership, boundary and off_outer have no extra assumptions. This direct ParentCollarR2 constructor uses the actual existing frozen structure; no field or target was weakened.

### Satisfiability and the unresolved requirement

The coordinate preparation is **proved inhabited under hJ**, including positive epsilon and all scalar, profile, radius and analytic constraints. The review's known false large-scale parameter regime is excluded. The remaining predicates are exactly geometric properties of that explicit valid map; they do not introduce unrelated data or inconsistent numerical bounds.

However, **joint satisfiability of those four geometric predicates is NOT established in this run**. The prospective argument and its genuine remaining gaps are in PLAN4.md: lift pieces to the own-label component of actualMap, use the fixed closed-core trace plus full injection to exclude own annular collisions, establish cross-piece phase ordering, prove relative openness at the closed core, and identify actual canonical inverse transitions. Those missing steps are precisely why the predicates remain open. Numeric checks and inhabited coordinate data do not prove this satisfiability claim.

Consequently the conditional theorem is a partial result, **not an audited nonvacuous resolution** of A2. The request to certify satisfiability of all additional fields is still unmet; no contrary claim is made. A diagnostic attempt at the one-hypothesis target in `dev/probe/runs/066-PCA2ResidualProbe4/log.txt` exits 1 with these four obligations open.

## Item 6 — cumulative throwing audit

PCA2Audit4 probe 065 exit 0; official `build/PCA2Audit4-001.json` exit 0. It enumerates all owned declarations in 23 mathematical modules, including generated/private declarations; rejects disallowed declaration mechanisms; traverses the full type/value/recursor/constructor constant closure; throws on unknown constants and nonstandard axioms; checks both statement freezes and exact source/numeric manifests. It additionally throws if the superseded UniformAssemblyAvailable occurs in the closure.

```
PCA2Audit4_CONDITIONAL_PASS modules=23 owned=316 theorems=215 closure=43419
axioms=[propext, Quot.sound, Classical.choice]
FOUR_CHOSEN_OUTPUT_GEOMETRIC_PREDICATES_REMAIN_UNPROVED
```

The theorem count includes generated theorems. This verifies the conditional proof, not truth of its open hypotheses. All final source bytes match official receipts. Accepted/frozen older modules and excluded Candidate/Coords remain unchanged.

## Scope and stop

All writes stayed in this scope. No agents, network, Git mutations, installs, toolchain/environment/configuration edits or dependency rebuilds occurred. Lean ran only through the authorized wrappers. The single duplicate official ConeMem invocation is disclosed above; no module exceeded its three-official-strike budget. All new modules are <=400 lines. No watchdog kills.

The run stops at the remaining mathematical field/satisfiability block, not a syntax error or fresh official-build limit. No questions are pending. HANDOFF.md lists the exact reusable results and open work. Original Poincare remains incomplete.

Continuation 4 item 1 DONE: PCA2Certified probe 068 exit 0; official 001 exit 0. The certificate uses producedCollar's exact eta/lam and chosenTube.rho/disk_lt/rho_lt/small.data.good. Hypotheses exactly match accepted MainS: hJ plus OffTubesAnnulusProduced, FundamentalInjectivityProduced, EmbProduced, SmoothNegProduced. Staged certificate source/object hashes verified against imports/SBA5R4Certified/PROVENANCE.json. Item 2 angular numeric check: 67584 samples passed both exact angular windows; max alpha deviation .031202884, theta .069590216, min normal .124511719. Not a proof.

Continuation 4 module checkpoint: PCA2AngleBounds probe 072 exit 0; official 001 exit 0. It proves the smooth-weight range, centered arg window, positive outside gammaY, normal-angle window, and generic phase perturbation bounds with existing dependencies only. The initially attempted Mathlib.Analysis.Real.Pi.Bounds import is unavailable on the staged path and was removed before official build; no environment or dependency rebuild was used. Actual InjAngles proof is in probe. Regions work keeps the exact distinction between whole chart ranges and the narrower phase-ordered images: full cReg overlaps both whole local/outside chart ranges, so coarse pairwise disjointness cannot be assumed.

Continuation 4 checkpoint: PCA2InjAngles probe 075 and official 001 both exit 0. Actual produced local/outside cone angles satisfy both strict centered windows; cone_angles_produced supplies jPolarOK with no angular hypothesis. Frozen after successful receipt. Cross-piece ordering and the relative block embedding remain open.

Continuation 4 checkpoint: PCA2InjRegions probe 076 and official 001 both exit 0. The two port cReg images of a patch are disjoint. Explicit exact witnesses prove each complete cReg overlaps the whole local and outside chart ranges; these are not counterexamples to actual piece-map injection. Adjacent-piece separation must use narrower phase-ordered images, still open. Frozen after receipt.

Continuation 4 checkpoint: PCA2InjMain probe 078 and official 001 exit 0. parent_cone_box and parent_noncore_depth discharge all used-cone side conditions; same_cone_inj has no angular/box/depth assumptions. different_cones_ne and complete fundamental closed-core core_inj are proved. FundamentalInjectivityProduced itself remains open (local/outside/adjacent actual images). No predicate was removed. Frozen after receipt.

Continuation 4 checkpoint: PCA2EmbMain probe 082 and official 001 exit 0. isOpenEmbedding_polarBlock is an actual relative block chart on PolarHalf, including normal_radius = normalRadius; polarBlock_comp_iff reduces a parametrized cone embedding exactly to the polar half-space map. Phase-window injection follows from FundamentalInjectivityProduced, and embProduced_of_continuous_open isolates continuity/openness of the actual map. EmbProduced is NOT proved: relative openness of the produced parametrization at its closed core and compatible piece pasting remain open. Frozen after receipt.
