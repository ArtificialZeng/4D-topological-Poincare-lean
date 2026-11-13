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
