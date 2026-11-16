# CURRENT — continuation 5 COMPLETE: A2 from injectivity alone (2026-11-16)

Claude leads. `PCTSFinal` and `PCTSAudit5` both passed a matching probe before their unique official build 001, exit 0; no official failures or watchdog kills. This continuation consists only of compositions of accepted theorems and construction of the accepted remaining-case record. No new geometric case, injectivity producer or original Poincare theorem is claimed. Independent new semantic review / lead acceptance of this continuation is pending. All prior source, objects, receipts, logs, snapshots and checkpoints are preserved.

## Exact exported types

Import `PCTSFinal`; namespace `Poincare4D.ParentCollarLead`.

```lean
pcollA2CertifiedTargetR2_of_injectivity :
  PCA2.FundamentalInjectivityProduced junctionSmallTarget_holds → pcollA2CertifiedTargetR2
pcollA2TargetR2_of_injectivity :
  PCA2.FundamentalInjectivityProduced junctionSmallTarget_holds → pcollA2TargetR2
fundamentalInjectivityProduced_of_remaining :
  PCA2.RemainingInjectionCases junctionSmallTarget_holds →
    PCA2.FundamentalInjectivityProduced junctionSmallTarget_holds
pcollA2CertifiedTargetR2_of_remaining :
  PCA2.RemainingInjectionCases junctionSmallTarget_holds → pcollA2CertifiedTargetR2
pcollA2TargetR2_of_remaining :
  PCA2.RemainingInjectionCases junctionSmallTarget_holds → pcollA2TargetR2
```

The following notation is only documentation shorthand, not new Lean definitions. Write `J` for `junctionSmallTarget_holds`. Define the three displayed hypothesis types by the common quantifier

```lean
∀ (n : ℕ) (sign : Fin n → Bool) (k : Fin n) (N : ℕ)
  (ε₀ : ℝ) (hε₀ : 0 < ε₀), ...
```

where the body is respectively:

- C: `PCA2.CoreOtherCase (PCA2.chosenTube J sign k ε₀ hε₀) N`;
- L: `PCA2.ConeLocalRemainingCase (PCA2.chosenTube J sign k ε₀ hε₀) N`;
- F: `PCA2.ConeFarOutsideCase (PCA2.chosenTube J sign k ε₀ hε₀) N`.

Exactly these three hypotheses, in this order, occur in each type:

```text
remainingInjectionCases_of_three : C → L → F → PCA2.RemainingInjectionCases J
fundamentalInjectivityProduced_of_three_cases : C → L → F → PCA2.FundamentalInjectivityProduced J
pcollA2CertifiedTargetR2_of_three_cases : C → L → F → pcollA2CertifiedTargetR2
pcollA2TargetR2_of_three_cases : C → L → F → pcollA2TargetR2
```

`FINAL_TYPES5.txt` contains the compiler-printed FULL types of all nine theorems, without these shorthands. `PCTSAudit5` throws if any theorem has an unexpected number of outer hypotheses (one or three), prints its actual type, and checks the transitive proof closure. There is no hJ, hE, hS, annular exclusion, gamma or outside-diagonal hypothesis left in the three-case variant. The three case families themselves remain explicit and UNPROVED here.

## Accepted compositions used

`junctionSmallTarget_holds` fixes J. `pcollA2CertifiedTargetR2_of_junctionSmall` receives `offTubesAnnulusProduced_of_inj J hI`, hI, `PCE.embProduced_of_inj J hI`, and `smoothNegProduced_of_inj J hI`. The ordinary target uses accepted PCTSMain4 with the same embedding producer. `PCA2.fundamentalInjectivityProduced_of_remaining_cases` supplies the finite case assembly. The `outside` field is constructed as `outsideDiagonal_of_gamma PCA2.outsideGammaInjective_holds` on each actual chosen tube, so only core_other / cone_local / cone_far remain. No other author's proof scope was edited or duplicated.

## Evidence and environment transition

- PCTSFinal: probe 080 exit 0; official `build/PCTSFinal-001.json`, exit 0.
- PCTSAudit5: probe 081 exit 0; official `build/PCTSAudit5-001.json`, exit 0.
- Cumulative audit: 31 proof modules, 205 owned declarations, 163 theorems, closure 61979; exactly `propext`, `Quot.sound`, `Classical.choice`. The superseded universal-assembly premise is absent.
- `INPUT_BINDINGS5.json`: 478 bound files, 118 matched import-graph modules; all 35 pre-audit local modules have unchanged source/object/snapshot/log/receipt evidence. `VERIFICATION5.json` verifies both new official receipts, hashes, resource caps, successful matching pre-build probes and the full nine-type log. Run `python3 dev/verify5.py` for revalidation without launching Lean.

The user/lead explicitly added accepted object directories to LEAN_PATH before this continuation; supplied import probe 077 passed. The ONLY changed INPUT_BINDINGS4 entry is environment/environment.json: old SHA256 `02ea95faa89741ff505081e816afb6c4b72180dd234f5270c790e5db5b41b65f`, new `0aef0a2b95d87c7519433a9de9b8c99258c1cb20763c9c3f701cfac7c6ce1418`. Old scripts and receipts are immutable historical evidence; their old environment-hash assertion is intentionally not represented as passing against the new environment. The continuation-5 checker explicitly records this authorized transition, checks every old nonenvironment binding, and checks the new receipts against the current environment. This worker performed no environment edit.

Next action is lead review/import of PCTSFinal, gate with PCTSAudit5, and upstream proof of the three remaining case families. No new task is automatically started. Original `poincare_4d_topological` remains INCOMPLETE. No network, sub-agents, installations, Git state changes or writes outside this scope were used. Prior status text below is preserved historical context.

## Preserved continuation-4 and earlier handoff

# CURRENT — continuation 4 COMPLETE conditionally (2026-11-16)

Claude leads. The authorized hI-conditional SmoothNegProduced goal is PROVED, including both interface edges, the junction slices, arbitrary integer phases and every full negative window. All 15 new mathematical modules and PCTSAudit4 passed their matching probes BEFORE their unique official attempt 001; all official exit codes are 0, with no watchdog kills or official failures. Prior accepted inputs remain byte-unchanged. No pending proof step remains within this conditional scope. Independent new semantic review / dependency rebuild is not claimed. Original `poincare_4d_topological` remains INCOMPLETE.

## Exact exported results

Import `PCTSSmoothAll` for the smoothness producer, or `PCTSMain4` for the reduced A2 assembly. Namespace `Poincare4D.ParentCollarLead`:

```lean
theorem smoothNegProduced_of_inj
    (hJ : junctionSmallTarget)
    (hI : PCA2.FundamentalInjectivityProduced hJ) :
    PCA2.SmoothNegProduced hJ

theorem pcollA2TargetR2_of_junctionSmall_inj_emb
    (hJ : junctionSmallTarget)
    (hI : PCA2.FundamentalInjectivityProduced hJ)
    (hE : PCA2.EmbProduced hJ) : pcollA2TargetR2
```

These are the exact geometric hypothesis lists. No independent smoothness, annular, endpoint, angular or periodicity premise remains. The earlier `offTubesAnnulusProduced_of_inj` is unchanged and supplies the annular input for the same chosen map. An hJ-only smoothness producer, hJ itself, fundamental injectivity and embedding are NOT produced here. The upstream injectivity/embedding worker's scope remains read-only and was not duplicated.

## Correct interface and full-window proof

- `PCTSEdgePreflight`: A/B polar identities and the actual stronger smallness epsilon+kappa<eta/8. `dev/num/check4.py` was run before this proof route; its sampling is diagnostic only.
- `PCTSEdgeFormula.outside_edge_formula`: on signed X in (-5eta/4,-3eta/4), the actual piece map uses the outside formula on both sides of the negative box edge (left port translated by +1, right directly).
- `PCTSEdgeFormula.local_edge_formula`: on signed X in (3eta/4,5eta/4), the actual map equals the ONE formula diskChart(jDisk(jLocalR2)), including X=eta. Inside the positive edge jWeightR=0; outside it jLocalR2_far identifies jLocalR2 with jLocalR. This preserves the accepted refutation of plain-local coincidence inside the shell.
- `PCTSEdgeSmooth` proves direct smoothness beyond the certificate box. `PCTSEdgeDeriv.edge_cutoff_hasFDeriv_zero` proves the cutoff's zero differential at the edge by its local minimum; `edge_jLocalR2_fderiv_eq` gives the flat jet. `PCTSEdgeInvertible` combines the inside certificate, the boundary jet and the outside local derivative. `PCTSPortInverse` supplies the genuine positive-radii port inverse without a global angular assumption.
- `PCTSEdgeCompat.local_edge_chart` and `PCTSOutsideEdge.outside_edge_canonical_compat` give BOTH canonical compatOn directions on the two entire edge intervals. `PCTSConeBoth.coneBoth_chart` handles two-sided junction neighborhoods. All chart package uses of global injection are explicit hI inputs.
- `PCTSInteger` proves exact integer periodicity and transports both compatibilities and open embeddings, with the negative-window center translated too. `PCTSPiecePackages.fundamental_phase_cover` covers [0,1), including exact endpoints. `PCTSSmoothAll` translates this open cover over all integers and applies `compatOn_open_cover` to the full negWindow.

## Official evidence and remaining integration

`PCTSAudit4-001.json` records exit 0. The throwing audit checks 30 proof modules, 196 owned declarations, 154 theorems and a 43736-declaration dependency closure. The only axioms are `propext`, `Quot.sound`, `Classical.choice`; no forbidden superseded universal-assembly hypothesis occurs. `INPUT_BINDINGS4.json` binds 144 files. `VERIFICATION4.json` checks every new receipt/source/snapshot/object/log/environment hash, the successful matching pre-build probes, and preservation of accepted prior inputs. Run `python3 dev/verify4.py` for read-only revalidation without Lean compilation.

Next action belongs to the lead: review/import `PCTSMain4`, gate with `PCTSAudit4`, and supply the independently owned upstream hJ/hI/hE producers. No original Poincare completion or independent acceptance is claimed. No network, sub-agents, environment edits, installs, Git mutations or writes outside this scope were used. Every old checkpoint and prior history below is preserved; its open/STOP statements are historical.

## Preserved history and execution notes

# HANDOFF — continuation 3, LEAD-CX-PCOLL-A2-TS (2026-11-16)

**FALSE-COINCIDENCE DIAGNOSIS / STOP for lead review, as explicitly requested.** Claude leads. The accepted gate AcceptPCollA2SmoothPieces and all prior PCTS source/objects remain byte-unchanged. Original `poincare_4d_topological` INCOMPLETE. No network, sub-agents, installations, environment edits, Git state changes or writes outside this scope. No questions pending.

## Result: the proposed shortcut is false in the frozen definitions

There are TWO different weights:

```text
jWeightR j lam q = 1 - smoothTransition (2*X/d)  (d>0; X=s_j*(Re x-tau_j))
jCut eta U      = smoothTransition (2-2*|U|/eta) (U=Re x-tau_j; |U|=|X|)
(jLocalR2 negative j lam eta q).1.re =
  (jLocalR negative j lam q).1.re - jCut eta U * (d-D)
jPolarR2 = jLocalR2 + jWeightR * (jOut-jLocalR2)
```

Here D=-Im x and d=sqrt(D^2+lam(norm zeta)^2). In the outer local-side shell the OUTSIDE blend jWeightR is indeed zero, so the cone equals jLocalR2. But its SEPARATE radial correction jCut is NOT zero. The exact table is:

| abs(X) | transition argument | jCut |
| --- | --- | --- |
| eta/2 | 1 | 1 |
| 3eta/4 | 1/2 | 1/2 |
| eta | 0 | 0 |

For eta/2<|X|<eta, **0<jCut<1**. In particular, the cutoff vanishes only at/outside |X|>=eta, not throughout the outer half-box. For the numerical allowed-cap illustration eta=1/128, these X values are 1/256, 3/512, 1/128 respectively; the THREE exact values are checked in PCTSAudit3. The actual chosen eta is not asserted equal to its cap.

The frozen PCollR2Sanity.jLocalR2_far explicitly requires **eta <= |X|**. jPolarR2_core requires **norm(zeta)<=delta**; it does not apply to the extended annulus.

## Actual produced-preparation witness, not an unused total branch

`PCTS.produced_shell_noncoincidence` proves this for every actual chosen preparation, for either sign and arbitrary n/sign/k/source-count N/epsilon0>0. Its ONLY geometric hypothesis is:

```lean
(hJ : junctionSmallTarget)
```

No hI, hE, angular hypothesis, freely chosen profile, new axiom or numeric sampling is used. With T=chosenTube hJ sign k epsilon0 hpositive, put

```text
delta = radius sign k
eta   = T.coordinates.eta
eps   = T.coordinates.eps
q     = (3eta/4 - i*eps/2, delta+eps/2)
D     = eps/2
d     = sqrt(D^2 + T.coordinates.lam(delta+eps/2)^2)
```

The proof establishes q in the ACTUAL parent domain, Im x<0, norm(zeta)>delta, lam(norm zeta)>0 and therefore d>D. The actual pieceMap selects the left cone at q. Exactly:

```text
jWeightR(false,lam,q) = 0
jCut(eta, Re x-tau_false) = 1/2
local base radius - produced cone base radius = (d-D)/2 > 0.
```

Both `C = jDisk(jPolarR2 ... q)` and `L = jDisk(jLocalR ... q)` have genuine membership in the SAME original `diskSource (k,false)`. The actual producedMap equals `diskChart sign (k,false) C`, its canonical base distance is precisely `jLocalR.base - (d-D)/2`, and **producedMap q != diskChart sign (k,false) L**. The last step uses the actual diskChart injection, so the radial difference is not lost in the plumbing quotient.

The more general `shell_radius_defect` proves the positive correction throughout an outer-shell point satisfying the displayed positive-depth defect conditions. `prepared_shell_defect` constructs those conditions for every actual PreparedTube at 3eta/4.

## Consequence and remaining work

This disproves the claimed **formula coincidence**, not SmoothNegProduced and not smoothness at the interface. The cutoff is smooth and flat at eta, so a genuine two-sided canonical formula/flat-jet/inverse-function argument may still prove the target. The supplied shortcut cannot justify enlarging the already accepted local segment into eta/2<X<eta: in that interval actual annular produced points are still radially corrected.

Per the lead's explicit false-premise branch, this run stops after the diagnosis and throwing audit. PCTSInteger, PCTSSmoothAll and PCTSMain3 are not supplied; neither smoothNegProduced_holds nor smoothNegProduced_of_inj is claimed. The already accepted A2 conditional still needs hJ, FundamentalInjectivityProduced hJ, EmbProduced hJ and SmoothNegProduced hJ. No false new enlarged-interval compatibility premise is hidden in an assembly.

A future resumed route must prove the actual eta-boundary flat-jet/canonical-coordinate identities, extend the cone representation onto the outside side at the junction slices, then transport open neighborhoods through integer shifts and apply the accepted compatOn_open_cover. The continuation-2 handoff below retains the exact remaining interfaces and periodic obligations.

## Verification

PCTSEndpoint final probe 044 exit 0; official 001 exit 0; 213 lines. PCTSAudit3 probe 045 exit 0; official status recorded below/REPORT.md/VERIFICATION3.json. No official failures or watchdog kills. All probes, including failed diagnostic iterations, are preserved.

Cumulative throwing audit checks 15 proof modules, 101 owned declarations, 91 theorem declarations, transitive closure 43624; only propext, Quot.sound, Classical.choice. Exact own source/snapshot/object/log/environment/receipt bindings and accepted input immutability are checked by dev/check_receipts3.py with INPUT_BINDINGS3.json. This is an author build and cumulative machine audit, not an independent new mathematical review or a fresh A2 dependency rebuild.

## Preserved previous handoffs and execution records

# HANDOFF — continuation 2, LEAD-CX-PCOLL-A2-TS

**PARTIAL / STOPPED at actual endpoint-neighborhood and periodic-window gluing.** Claude leads. Original `poincare_4d_topological` INCOMPLETE. Continuation-1 accepted modules (lead gate AcceptPCollA2TubesSmooth, 296b9ebcc) remain byte-unchanged. No questions pending. All writes stayed in this sole scope; no Git state mutation, network, installations, environment edits or sub-agents. The A2 injection/embedding worker was not duplicated.

## Completed tasks and exact hypotheses

1. **Cone discharge DONE:** `PCTS.prepared_cone_OK` proves actual jPolarOK for the prepared tube at the accepted scale. `PCTS.cone_phase_canonical_compat` proves BOTH compatOn directions with EVERY canonical blockMap on the WHOLE used-cone piece, for either junction and sign. Its only geometric hypothesis is `hJ : junctionSmallTarget`. Usual arbitrary parameters n, sign, k, N, epsilon0, hpositive, tau0, j, i remain universally quantified. No angular or coordinate hypothesis remains.

   Domain = `PCTS.coneNeg j delta epsilon eta tau0`: negWindow intersected with `0 ≤ jSide j * (Re x-jTau j) < eta`, with delta/epsilon/eta taken from the actual chosenTube preparation.

2. **Local open phase piece DONE:** `PCTS.local_phase_canonical_compat` (PCTSSmoothGlue) proves BOTH canonical directions on ALL of `PCTS.localPhaseNeg delta epsilon eta tau0`, i.e. negWindow intersected with `eta < Re x < 1/2-eta`. Exact geometric hypotheses: `hJ : junctionSmallTarget` and `hI : PCA2.FundamentalInjectivityProduced hJ`. No embedding, angular, derivative, or auxiliary coordinate input. The actual corrected local derivative and both canonical port-patch identities are proved, and the two port patches are proved to cover the whole central phase piece before applying the gluing theorem.

3. **Outside open phase piece DONE:** `PCTS.outside_canonical_compat` proves BOTH canonical directions on ALL of `PCTS.outsideNeg delta epsilon tau0`, i.e. negWindow intersected with `1/2 < Re x < 1`. Exact geometric hypotheses: hJ and hI as above. Uses the extended actual transverse disk, parent_base_free, the actual outside formula and fderiv_parentCoord_isInvertible. It does not use the narrower original-radius injection lemma.

4. **Genuine general gluing DONE:** `PCTS.compatOn_open_cover` glues both directions for an injective actual map f and a canonical open embedding g when the source is covered by open pieces, each actual piece map is an open embedding, and both compatibilities hold on each piece. It proves actual-overlap openness and controls ALL reverse overlap partners using global injection. `PCTS.openEmbedding_of_chart` supplies the needed open embeddings from the actual canonical coordinate formula, smoothness and differential invertibility. This is already applied to the WHOLE central local piece.

## What is NOT proved

Neither `smoothNegProduced_holds` nor `smoothNegProduced_of_inj` is supplied. PCTSMain2 is NOT created: removing SmoothNegProduced from A2 would currently be false advertising. The accepted assembly still requires exactly hJ, hI, hE : PCA2.EmbProduced hJ, and hS : PCA2.SmoothNegProduced hJ. No new unresolved proposition has been inserted as a replacement axiom or hidden assembly premise.

## Concrete remaining proof boundary

The present source pieces do not form an open cover of a whole negWindow. For example, with the actual eta>0, epsilon>0 and eta<=1/128, the point `q = (eta - i*epsilon/2, 0)` in the window centered at eta is in the parent negative domain but belongs to NONE of the four currently completed phase pieces: the left cone requires Re x<eta, central local requires eta<Re x, the right cone is near 1/2, and outside requires Re x>1/2. This diagnoses a coverage gap, NOT a counterexample to SmoothNegProduced.

Needed exact steps:

- At Re x=eta and Re x=1/2-eta, produce one smooth canonical-coordinate formula on a TWO-SIDED neighborhood, prove equality with the actual raw branch on both sides, and prove its derivative invertible at the switch. The available jLocalR2_far gives equality on the far side/point; it is not a neighborhood equality across the switch because the jCut correction is nonzero inside the cutoff shell. A route is to use the single redesigned polar formula and the cutoff's flat derivative at the boundary. The accepted analytic certificate's open jBoxR2 excludes |X|=eta itself, so its invertibility field cannot just be instantiated there.
- At Re x=0 and Re x=1/2, extend the cone representation to the outside side in a genuine open neighborhood using jPolarR2_outside, jDisk_jOut and the actual periodic branch identity. Current coneNeg has X>=0, so is one-sided at these junction slices despite proving the pointwise compatibility there.
- Transport these local open pieces through integer phase shifts, with exact producedMap equality, to cover an arbitrary negWindow. Existing negWindow_injective already handles uniqueness of all reverse partners; periodic source-coordinate transition and two-sided formula identities remain to be supplied.
- Then instantiate compatOn_open_cover on the actual whole window, prove smoothNegProduced_of_inj, and only then PCTSMain2 with exactly hJ, hI, hE.

No counterexample or theorem falsehood is claimed. Proof search reached the above missing actual formula/jet identities; it did not justify substituting piecewise smoothness for whole-window compatibility.

## New files and verification

Nine continuation-2 proof modules: PCTSSmoothCharts, PCTSSmoothOutside, PCTSSmoothAngles, PCTSSmoothOutAngles, PCTSSmoothDischarge, PCTSSmoothRadial, PCTSSmoothLocalAnalytic, PCTSSmoothLocal, PCTSSmoothGlue. Each was probed successfully before exactly one official build, 001 exit 0; no official failures or watchdog kills. All are <=155 lines. PCTSAudit2 probe 039 exit 0; final official status is recorded below and in REPORT.md / VERIFICATION2.json.

Cumulative audit: 14 proof modules, 88 owned declarations, 79 theorem declarations, transitive closure 43608, exactly Quot.sound/propext/Classical.choice. Exact source/object/snapshot/log/environment bindings and accepted input immutability checked by dev/check_receipts2.py / INPUT_BINDINGS2.json. This is an author build and cumulative machine audit, NOT an independent new semantic review or fresh A2 dependency rebuild. Every diagnostic/probe and official receipt is preserved; no counters reset.

## Preserved earlier handoff and progress notes

# HANDOFF — LEAD-CX-PCOLL-A2-TS

**PARTIAL / STOP at the unresolved complete-window smoothness proof.** Claude leads. No questions or automatic continuation. Original `poincare_4d_topological` remains INCOMPLETE. All writes are inside this scope; A2 was read-only, no Git state changes, network, installs, environment edits, or sub-agents.

## Exact target status

1. The requested `offTubesAnnulusProduced_holds (hJ)` is NOT proved. The complete annular predicate IS proved by the outer-namespace theorem:

```lean
offTubesAnnulusProduced_of_inj (hJ : junctionSmallTarget)
    (hI : PCA2.FundamentalInjectivityProduced hJ) :
    PCA2.OffTubesAnnulusProduced hJ
```

No additional label, source-count, coordinate or region assumption is hidden. The actual produced point has its own common-space label for every parent point; all different tube labels are excluded. Every original tube point has a genuine closed-core preimage for arbitrary source count N. Same-tube collision exclusion then uses hI. Do not call this an hJ-only producer. Consume the sibling worker's actual hI producer when it is delivered; none was present in the read handoff.

2. Neither `smoothNegProduced_holds` nor `smoothNegProduced_of_inj` is proved. PCTSSmooth proves actual `cone_disk_formula` and `cone_canonical_compat` in BOTH directions with EVERY canonical block chart on a negative used-cone subset S. Exact arguments are a PreparedTube T, N, junction j, S, canonical chart index i, and hS asserting at EVERY q∈S:
   - parentSide membership for T.coordinates;
   - q.1.im < 0;
   - 0 ≤ jSide j * (q.1.re - jTau j) < T.coordinates.η;
   - jPolarOK (sign k) (jPolarR2 (sign k) j T.coordinates.lam T.coordinates.η q).

The same canonical diskChart is used in both directions. The inverse is the analytic certificate's smooth inverse composed with jDiskInv and the actual blockFamily transition. No global injectivity input is needed for this restricted cone result. `negWindow_injective` separately proves all actual negative-window injections from precisely hJ and hI.

## Reduced assembly

Import `PCTSMain`. The exact theorem `pcollA2TargetR2_of_junctionSmall_inj_emb_smooth` assumes ONLY:

```lean
(hJ : junctionSmallTarget)
(hI : PCA2.FundamentalInjectivityProduced hJ)
(hE : PCA2.EmbProduced hJ)
(hS : PCA2.SmoothNegProduced hJ)
```

and concludes `pcollA2TargetR2`. The old separate annulus premise is derived. hI, hE and hS remain unproduced here; the result is conditional.

## Remaining mathematics / concrete blockers

`compatOn` is an existential TOTAL ambient transition smooth on the actual overlap. Imported `compatOn_of_local` can glue pointwise smooth formulas only when EACH formula recovers ALL nearby overlap partners. Thus a local inverse for one branch does not automatically prove the full-window reverse transition. Actual hI solves full-window coordinate uniqueness (integer shifts vanish on the length-1/2 window), but not the canonical transition identities/smoothness.

Needed for the full smooth target: supply jPolarOK for every used cone point; prove the corresponding canonical transition formulas and invertible derivatives in the central local and outside regions; extend the cone/local and cone/outside identities across the switch loci and phase wraps. Restricted cone formulas proved here do not cover those remaining regions. No falsehood or counterexample is claimed. No injectivity/embedding proof was duplicated.

## Verification and provenance

All six modules are ≤300 lines. Five proof modules each have successful probes and exactly one successful official receipt. PCTSAudit probe 016 passed; final official audit receipt/status is recorded in REPORT.md and VERIFICATION.json. Audit checks all 29 owned declarations and their 43161-constant closure, allowing only propext, Quot.sound, Classical.choice; it also throws on source/object/receipt/input drift. This is an author build and cumulative audit using imported A2 objects, not a fresh independent A2 rebuild or independent mathematical review.

INPUT_BINDINGS.json binds 78 source/object/environment/runner input files. dev/check_receipts.py checks the five proof receipts. Final audit source/receipt/object binding is checked separately in VERIFICATION.json. Scalar refinement cone_base_small adapts the read-only A2 cone_polar_bounds proof with attribution in its source. Every probe, failed diagnostic, source snapshot, official receipt and log is preserved.

## Preserved execution notes

# Handoff

Work in progress in the sole authorized scope. No modifications of A2. Exact targets remain open; see PLAN.md.

PCTSOffTubesComponent official 001 exit 0. Component and label laws compiled; chosen-map producer and both requested targets still pending. Exact scope/hypotheses in source. Final throwing audit pending.

PCTSOffTubesChosen official 001 exit 0. Actual chosen-map cross-label separation proved, no injectivity assumption. Working next on the same-label core comparison. Throwing audit pending.

PCTSOffTubesReduction official 001 exit 0. New outer-namespace theorem offTubesAnnulusProduced_of_inj : (hJ : junctionSmallTarget) → PCA2.FundamentalInjectivityProduced hJ → PCA2.OffTubesAnnulusProduced hJ. This removes the separate annulus premise whenever the other worker supplies actual injectivity; it does not produce injectivity. Both hJ-only requested targets remain open. Throwing audit pending.

PCTSSmooth official 001 exit 0. Both canonical transitions proved on negative used-cone subsets under explicit jPolarOK angular bounds. This is restricted-domain progress, not SmoothNegProduced. See cone_canonical_compat's complete hS conjunction. FundamentalInjectivityProduced implies negative-window injection (negWindow_injective). Missing complete-window branch/interface transitions and their inverse identities; do not export a smoothNegProduced_of_inj theorem from these results alone. Throwing audit pending.

PCTSMain official 001 exit 0. Import PCTSMain for the reduced assembly with hJ plus three remaining geometric predicates. No hJ-only producer of A2. Throwing audit next; proof work blocked at the full canonical negative-window transitions, with same-label annulus now delegated mathematically to the already-required injection premise.

FINAL: PCTSAudit official 001 exit 0. Six official attempts total, all exit 0, no kills/failures; hashes verified in VERIFICATION.json. STOPPED with the exact partial results and blockers above.

CONTINUATION 2 resumed explicitly by lead task. PCTSSmoothCharts official 001 exit 0; working on actual outside phase compatibility, then cone/local/glue. Previous STOP is historical. Full smooth target still open.

Continuation 2: PCTSSmoothOutside official 001 exit 0. Full open outside piece now has both canonical compatOn directions under only hJ and hI. No angular assumption or original-radius restriction. Phase interfaces/periodic copies and cone/local discharge/glue remain pending.

Continuation 2: PCTSSmoothAngles official 001 exit 0. Actual local angular estimates at eta≤1/128 are compiled. Discharging outside angles and cone jPolarOK next; full negative target still open.

Continuation 2: PCTSSmoothOutAngles official 001 exit 0. Outside angular windows are discharged at the actual small scale, including extrapolated cone time. No environment change or numeric certificate. Full smooth target still pending.

Continuation 2 item 1 DONE: PCTSSmoothDischarge official 001 exit 0. Import cone_phase_canonical_compat; only hJ, no hI or angular assumptions. Both used-cone pieces including X=0 are covered. Local open pieces and shared switch/phase-wrap neighborhoods remain pending before a SmoothNegProduced claim.

Continuation 2: PCTSSmoothRadial official 001 exit 0. True-depth polar local differential invertibility is available. Corrected local derivative and canonical local piece remain in progress.

Continuation 2: PCTSSmoothLocalAnalytic official 001 exit 0. Actual corrected local derivative invertibility is proved; canonical local port patches and their coverage are next. Full-window target still open.

Continuation 2: PCTSSmoothLocal official 001 exit 0. Actual local canonical patches, both transition directions under hJ+hI, and complete central-piece coverage are proved. Generic open-cover gluing and local total compatibility are being checked. Full phase-interface/periodic gluing remains open.

Continuation 2: PCTSSmoothGlue official 001 exit 0. Whole open central local piece compatibility and a genuine generic open-cover gluing theorem are proved. Cone pieces require hJ only; local/outside pieces require hJ+hI. Actual shared-endpoint neighborhoods and periodic phase transport remain unproved, so smoothNegProduced_of_inj and PCTSMain2 are NOT supplied. Preparing cumulative PCTSAudit2 and exact stopping handoff.

CONTINUATION-2 FINAL: PCTSAudit2 official 001 exit 0; all 10 new official attempts are 001 exit 0, hashes verified in VERIFICATION2.json. STOPPED at the endpoint and periodic gluing obligations stated at the top.

CONTINUATION 3 resumed by explicit 2026-11-16 lead task. PCTSEndpoint official 001 exit 0. The proposed coincidence in the outer half-box is FALSE for the frozen produced formula: jWeightR=0 there does not eliminate the separate jCut correction. At actual annular negative q=(3eta/4-i epsilon/2, delta+epsilon/2), jCut=1/2 and the same canonical diskChart images of jDisk(jPolarR2) and jDisk(jLocalR) are unequal. See produced_shell_noncoincidence, with only hJ as geometric hypothesis. Preparing PCTSAudit3 and the exact formulas/numbers requested by the lead; no unsupported enlarged-interval or Main3 theorem.

CONTINUATION-3 FINAL: PCTSEndpoint and PCTSAudit3 each official 001 exit 0. VERIFICATION3.json confirms exact bindings and accepted inputs unchanged. STOPPED per the lead's false-coincidence branch, with no further proof/compiler work from this task.

CONTINUATION 4 explicitly resumed by the lead. PCTSEdgePreflight official 001 exit 0: corrected A/B POLAR identities verified and actual epsilon+kappa<eta/8 established. Neither is yet claimed as the required two-sided produced-map chart formula. Numeric preflight preserved in dev/num/check4.json; direct jLocalR2 smoothness and edge derivatives next. Earlier STOP is historical.

Continuation 4: PCTSEdgeSmooth official 001 exit 0. Direct redesigned-formula smoothness across |X|=eta proved; flat boundary differential and actual port-coordinate identities are in progress. Full smoothness producer remains open.

Continuation 4: PCTSEdgeDeriv official 001 exit 0. The flat-jet obstacle at the eta boundary is resolved: fderiv jLocalR2 = fderiv jLocalR there, and the cutoff has zero differential. This module does not alone claim invertibility or whole-window compatibility. Actual enlarged port membership and coordinate identities next.

Continuation 4: PCTSEdgeCoords official 001 exit 0. The exact corrected localPoint/port-disk coordinate identity is available through patchCoord_jLocalR and jDisk_jLocalR. Enlarged two-sided membership and produced-map formula proof are next. Full SmoothNegProduced remains open.

Continuation 4: PCTSEdgeMembership official 001 exit 0. Enlarged two-sided edge port membership and positive radii are now produced from actual preparation data. The actual map formula on both edges is being probed next. Full smoothness producer still open.

Continuation 4 item 1 DONE: PCTSEdgeFormula official 001 exit 0. Explicit two-sided ACTUAL formulas at both signed box edges are proved. The positive-edge formula is jLocalR2, not jLocalR in the shell. Flat-jet equality at the boundary and direct smoothness are also official. Full edge differential invertibility/compatibility and integer/window assembly are being checked next.

Continuation 4: PCTSPortInverse official 001 exit 0. Local inverse and invertible derivative of jDisk at arbitrary positive radii are available; chosen local angular centers avoid an unproved enlarged fixed-window assumption. Full edge invertibility is being probed next.

Continuation 4 item 3 DONE: PCTSEdgeInvertible official 001 exit 0. The single actual positive-edge canonical formula has invertible derivative throughout its two-sided neighborhood, including the boundary. Direct smoothness and both-sided formula identities already official. Actual edge compatibility, two-sided junction cones and integer transport remain under verification.

Continuation 4: PCTSEdgeCompat official 001 exit 0. The previously missing POSITIVE-edge canonical compatibility is fully proved under hJ+hI, including the boundary. Checking integer shifts, outside-edge transport and full two-sided junction chart data before the final full-window cover.

Continuation 4: PCTSInteger official 001 exit 0. Arbitrary integer periodicity and smooth source-coordinate transport are proved, with no use of a discontinuous fract map as a chart transition. The two-sided junction-cone package and final open cover are being checked next. Accepted prior modules remain unchanged (check_receipts3 PASS).

Continuation 4: PCTSConeBoth official 001 exit 0. Both original junction slices now have complete two-sided open canonical charts with derivative invertibility and both compatibilities. Positive edges and arbitrary integer transport are also official. Checking the outside-edge transport and finite phase-cover package before the full-window theorem.

Continuation 4: PCTSOutsideEdge official 001 exit 0. Both signed box-edge compatibilities are complete under hJ+hI. The remaining work is the verified finite fundamental-phase cover, its integer translations and full-window/Main4 assembly; no new mathematical endpoint hypothesis remains.

Continuation 4: PCTSPiecePackages official 001 exit 0. Verified open phase charts now cover the entire fundamental interval, including all former gaps. Whole-window proof transports these packages by arbitrary integers and invokes the accepted compatOn_open_cover; compiling that exact producer next.

Continuation 4 TARGET PROVED: PCTSSmoothAll official 001 exit 0. smoothNegProduced_of_inj has exactly hJ and PCA2.FundamentalInjectivityProduced hJ as hypotheses and concludes the full original PCA2.SmoothNegProduced hJ. All earlier endpoint/periodic gaps are discharged. Main4 and cumulative audit are the remaining administrative/compiler checks; original global Poincare theorem remains incomplete.

Continuation 4 MAIN PROVED: PCTSMain4 official 001 exit 0. A2 conditional now needs precisely hJ, actual FundamentalInjectivityProduced hJ, actual EmbProduced hJ. SmoothNegProduced is removed as an input, having been proved under hJ+hI. Final cumulative PCTSAudit4 and source/receipt binding checks next; prior accepted inputs still pass check_receipts3.

PCTSFinal: probe 080 exit 0, official 001 exit 0. Nine accepted-theorem compositions: certified and ordinary A2 from the sole actual fundamental-injectivity input at junctionSmallTarget_holds; finite remaining-case assembly; and the three-field variant with outside supplied by the accepted gamma theorem. Exactly core_other, cone_local, cone_far remain in that variant. No new residual mathematics is proved. Prior sources/objects/receipts unchanged; lead-authorized environment transition recorded in PLAN5.md. Final audit pending.
