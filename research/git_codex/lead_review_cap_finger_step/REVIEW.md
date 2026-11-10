# Independent pre-proof review: frozen cumulative cap finger step

Reviewer: Codex, under Claude lead. Date: 2026-11-11. Scope: LEAD-CX-REVIEW-CAPSTEP.

This is a review of conditional statements and their proposed supplier interfaces. It is not a proof of the geometric step, a new official proof receipt, or completion of the original Poincaré theorem. All writes are confined to this review directory; the reviewed sources, suppliers, and Git state were not modified. No sub-agents or installs were used.

## Verdicts

| Reviewed module | Verdict | Meaning |
|---|---|---|
| `OriginalAccumulatedCapFingerStepTarget.lean` | **PASS_WITH_SCOPE** | The output explicitly supplies every next-round input, with exact cumulative updates. The geometric assembly is still unproved; baseline history, initialization, and exit selection remain external inputs. |
| `OriginalAccumulatedCapFingerStepLiteral.lean` | **PASS** | The full literal is definitionally the raw target, including both state reads and the entire transition. |
| `OriginalAccumulatedCapFingerIterationTarget.lean` | **PASS_WITH_SCOPE** | The statement follows by finite induction with the complete step as a hypothesis. Its terminal condition clears interior lens–cap mixed pairs, not cap self-intersections or all whole-lens intersections. |

There is no BLOCKER or MAJOR defect in the declared conditional interfaces. The unclosed initialization obligation below would be a MAJOR gap in any claim of an unconditional original application; TASK.md:76 explicitly excludes that claim.

Verification scope: the generic finite induction compiled cleanly. Target-import probes hit the unchanged 240-second cap, so the exact imported-type re-entry/iteration and optional initialization checks do not have a clean reviewer exit. The verdicts above are conditional source-interface verdicts, not a completed fresh-build gate.

Evidence labels throughout this report: **COMPILED** means checked in a successful reviewer scratch run under the prescribed runner; **ARGUED** means source-level reasoning only. Scratch is not official project evidence. Hash/receipt checks are reported separately as **FILE-CHECKED**, not as independent supplier rebuilds.

File references: `StepTarget`, `StepLiteral`, and `IterationTarget` below mean the three `source/OriginalAccumulatedCapFinger…lean` files in `../actual_original_accumulated_cap_finger_step/`. `Q1 Target` means `../actual_original_accumulated_sphere_qt_matched_window/source/OriginalAccumulatedSphereQtMatchedWindowTarget.lean`. The predecessor proof inspected is its `OriginalAccumulatedSphereQtMatchedWindowCore.lean:47–134`.

## Findings by severity

1. **SCOPE / MAJOR if promoted to an unconditional application — initialization is not supplied.** StepTarget:208–220; IterationTarget:56–68; TASK.md:76. The bundle includes genuine finite/general-position history, a baseline lens state and a fixed qualified historical exit. Q1 assumes these rather than producing them. The named finger, transfer, ledger and room suppliers do not construct the entire initial bundle either. **ARGUED**, with the initialization reduction below **ARGUED**. Concrete fix for the eventual original consumer: prove one initialization theorem returning the SAME `F,g,S,E,i,j,D,C,β₀,O,t₀`, the history read, the baseline lens properties, and the three exit properties; instantiate the conditional iteration with that tuple. Keep TASK.md's current nonclaim until this exists. No weakening of the frozen step is needed.

2. **SCOPE — mixed-pair termination must not be called removal of cap double points.** StepTarget:95,99–105,164–185,226; IterationTarget:77–78. The decreasing set consists of pairs `(z,x)` with `z ∈ interior complexLens` and `β z = f x`. A finger adds two distinct physical cap double images and four ordered cap self-pairs. **COMPILED**: numeric strict decrease, exact single-deletion cardinal arithmetic for a finite set, and the generic conditional induction. **ARGUED**: finiteness derived from the actual read predicates, the exact frozen-target instantiation, and interpretation of the geometric ledgers. Concrete fix for downstream statements/reports: say “no remaining interior lens–cap mixed pairs”; if an embedded cap or whole closed-lens avoidance is required, supply the additional theorem. The frozen TASK already makes the cap-double distinction correctly.

3. **INFORMATION / consumer interface — cumulative values are retained, but a final signed chart ledger is not a field of the state.** StepTarget:179–196; IterationTarget:72–78. Each edge records the same-chart signed pair at its own terminal state. The state retains exact cumulative pair/image sets and conditional native transversality, not a package of every earlier chart and coefficient at the final time. **ARGUED**. This does not obstruct the stated iteration. Concrete fix only if the next consumer needs simultaneous terminal signed coefficients: derive preservation using the later all-source protected germs and the stored sequence of edges, or export a dedicated final signed-ledger corollary. Do not claim that corollary is already a literal field of the iteration target.

4. **VERIFICATION SCOPE — exact frozen-type probe not completed.** This affects reviewer verification of StepTarget:220–226 and IterationTarget:45–78, not a detected false clause. Runs 004, 006 and 007 hit the fixed time cap without diagnostics. **FILE-CHECKED** logs, not successful compilation. Concrete follow-up: obtain a clean bounded run of `ReviewChecks.lean` (or split its actual-type checks further) before calling the exact reviewer compilation gate complete. The parametric induction and projection checks below are explicitly distinguished from that pending instantiation.

## (a) Output-to-input iterability

**ARGUED for the actual frozen types**: `ReviewChecks.lean`, `reentry`, writes the exact logical implication below; its complete run timed out. **COMPILED parametrically**: `ReviewParametric.lean`, `output_reentry`, proves the universal projection with arbitrary `Input`, `Move` and `measure`, which applies to this implication by substitution:

```lean
(capFingerStateRead X Fw g β₀ d R S Qt s' ∧
 capFingerStepRead X g R S Qt s s' p y exitLens exitCap ∧
 (mixed R s').ncard + 1 = (mixed R s).ncard) →
capFingerStateRead X Fw g β₀ d R S Qt s'
```

The exported raw target instantiates `Fw` by `OriginalImmersionWitness T hT w F`, not an arbitrary predicate. StepTarget:220 and :223 use the identical predicate and identical historical parameters. No input field is missing. The transition additionally fixes `s'.O = s.O ∪ U`, `s'.β = B 1`, `s'.Pacc = s.Pacc ∪ Pnew`, `s'.Removed = insert (p,y) s.Removed`, `s'.f = G 1` and the two ledger unions (:124,151–152,179–180).

In the following table, re-entry of **every row is ARGUED by the identical state predicate**; the universal logical projection is COMPILED separately. The proposed geometric suppliers in the last column are also **ARGUED**, not compiled applications of the assembled step.

| Next-round state input | Raw location | Proposed producer of that next state field |
|---|---:|---|
| Complete same-`F` witness for the current cap | 84 | `originalProtectedFingerWitnessTransferTarget_holds`, applied to the CURRENT cap witness and this `G`, with Qt avoidance from this Ewin. |
| `O` open; compact closure; closure inside lens interior | 84–85 | Q1's same `U` and its `Ocur ∪ U` output, Q1 Target:280–284. |
| Lens agrees with the fixed `d` off closure `O` | 85 | The same Q1 `Ocur ∪ U` output, :284. |
| Global lens smoothness, native rank and lens interior values | 86–88 | Q1 Target:278–279 and `TransportTail`:76. |
| Whole-lens collision iff against historical `β₀` | 89 | Q1 `TransportTail`:86, not a claim of global lens injectivity. |
| Full-source pointwise iff over historical `g '' K ∪ range S` | 90 | Q1 `TransportTail`:78. |
| Germ against `β₀` over historical cap values | 91 | Q1 `TransportTail`:79. |
| Germ against `β₀` over sphere values | 92 | Same Q1 historical germ, restricted to the sphere summand. |
| Germ against `β₀` on the lens frontier | 93 | Q1 `TransportTail`:80. |
| Accumulated support compact and inside the original open cap ball | 94 | `accumulatedRoomTarget_holds`, Target:37–38. |
| Current cap equals historical `g` off accumulated support | 94 | Same room output, :38, at time 1. |
| Removed subset of historical mixed set and finite | 95 | Same room output, :40, with exact inserted selected pair. |
| Exact current mixed ledger `M₀ \ Removed` | 95 | Same room output, :41, using Q1's preserved pre-finger mixed ledger. |
| Exact whole-lens preimage of the cumulative obstacle complement | 96 | Same room output, :42; this is an exact source equation, not only trace avoidance. |
| All-source cap value iff against `g` over sphere/Qt | 97 | Current state iff composed with this finger's all-source protected iff. |
| Both accumulated added ledgers finite | 98 | Finite old ledgers union the explicit four ordered pairs / two images. |
| Exact cumulative cap self-pairs | 99 | `actual_second_cap_finger_native`:121 and old state equality, by union associativity. |
| Exact cumulative physical double images | 100 | Same native supplier :122 and old state equality. |
| Added pairs disjoint from historical pairs | 101 | Old disjointness and native new-pair freshness against all CURRENT self-pairs (:123). |
| Added images disjoint from historical double images | 102 | Old disjointness and native new-image freshness against all CURRENT double images (:124). |
| All added images belong to the terminal cap image of accumulated support | 103 | Old values fixed on `Pacc`; the new images are `G 1 (a.symm (±r))`, with these two points in `Pnew`. |
| Exact historical triple ledger | 104 | Native supplier :125 composed with old state equality. |
| Historical native self-transversality implies current native self-transversality | 105 | Native supplier :142 composed with the old conditional implication; no extra historical transversality assumption is inserted. |

**ARGUED**: all Q1 input fields at Q1 Target:152–180 are present in the immutable history, fixed global hypotheses, current state, and selected current mixed pair. In particular both original witnesses are present: the historical witness is raw :208 and the current one is state :84. The cumulative support's ball containment is an extra usable state field needed by the room supplier, not a missing Q1 input.

**ARGUED**: the all-source protected iff/germ clauses at raw :161–162 do not require an unprovided all-source finger theorem. The native supplier gives support compactness, identity off `Pnew`, and disjointness of `(G t) '' Pnew` from `Qsafe` for every real time, including time 0. If `before.f x ∈ Qsafe`, then `x ∉ Pnew`; compactness in a Hausdorff source gives a neighborhood off `Pnew`. This gives the full-source germ and both directions of the value iff, including source points outside `K`.

## (b) Measure and induction

**ARGUED**: `finite_and_ledger` in the actual-type scratch writes the derivation of `(mixed R s).Finite`, `s.Removed ⊆ M₀`, and `mixed R s = M₀ \ s.Removed` from the actual two read predicates. This excludes the infinite-set `Set.ncard = 0` pitfall.

**COMPILED**: `ReviewParametric.lean`, `strict_cardinal_progress`, derives numeric strict decrease from a successor equation. Its `exact_delete_cardinal` independently checks `(M \ {a}).ncard + 1 = M.ncard` for finite `M` and `a ∈ M`. The selected current member is not already removed by the exact ledger. Therefore exact deletion justifies, rather than merely suggests, the numerical clause.

**COMPILED**: `ReviewInduction.lean`, `finite_walk`, is ordinary induction on the remaining finite cardinal. For zero, finiteness turns `ncard = 0` into emptiness. For a successor, choose a member, apply the step hypothesis, and prepend the starting state to the recursively obtained sequence. The ledger and `Removed ⊆ M₀` give terminal `Removed = M₀`, including the zero-step case. The sequence is defined on all naturals, while only the first `n` edges are constrained.

**ARGUED / exact instantiation written but not cleanly compiled**: `ReviewChecks.lean` instantiates that induction with the exact frozen `originalAccumulatedCapFingerIterationTarget`, taking `originalAccumulatedCapFingerStepTarget` as a hypothesis and retaining the original global tuple and fixed exit. This is reviewer scratch explicitly requested for question (b), not a geometric step proof or official target implementation.

**ARGUED**: the terminal equation implies the terminal lens INTERIOR image is disjoint from the terminal cap image of `K`. It says nothing by itself about intersections on the lens frontier. It also does not assert `selfPairs f K = ∅` or `doublePointImages f K = ∅`; these sets can grow. This is the appropriate local cap-clearing result described in TASK.md:17–21,72,76, but no named next-stage theorem in this packet proves that it suffices for an embedded Whitney disk, framing or a Whitney move. Those remain separate consumers.

## (c) Premises, initialization and suppliers

**ARGUED**: there is no future arc, future matched window, isotopy, or successful next state in the exported step's input. `CapFingerState` is data only. The exact current obstacle/source equation and historical mixed simplicity/transversality are substantive geometry, but they describe the BEFORE state and are returned again for the AFTER state. They are legitimate induction invariants, not a successful next construction hidden as a premise. Likewise the fixed `t₀` asks for a historical singleton exit, not an assumed chart or an exit avoiding an unknown future support.

**ARGUED**: the canonical initialization reduces the read predicate for

```lean
s₀ := { β := β₀, f := g, O := O,
        Pacc := ∅, Removed := ∅, addedPairs := ∅, addedImages := ∅ }
```

from `Fw g` and the seven baseline lens properties: `IsOpen O`, `IsCompact (closure O)`, closure contained in lens interior, equality with `d` off that closure, global lens smoothness, native rank on the lens, and lens interior values. History and exit existence are not produced by this reduction. The attempted scratch `initial_state` did not obtain a clean successful run, so no compiled initialization claim is made. This is a relative initialization argument, not an inhabitance proof for the whole original tuple.

The complete field supplier accounting for this initial state is below. “Reflexivity/empty-set identities” and claims about available geometric theorems are **ARGUED** here; the initial-state probe is not accepted compilation evidence.

| Initial input field(s) | Supplier / actual status |
|---|---|
| Same original `F,g` and full witness | Explicit raw input. `originalImmersionCapPairTarget_holds` in `actual_original_immersion_cap_pair/source/OriginalImmersionCapPairMain.lean:19` is an existing existential supplier for an original witness tuple; use its SAME outputs, not arbitrary re-chosen maps. This review did not compile that application or rebuild it. |
| `S,s₀,E,i,j,D,C`, sphere continuity and original mark | Explicit raw tuple and hypotheses (:209–214); no construction of this whole SAME tuple by the seven pinned suppliers is supplied here. |
| Initial `O` open, compact closure, interior support, equality of `β₀` with `d` off it | Baseline lens inputs in the canonical initialization argument; NOT produced by Q1 or the seven pinned suppliers as an initialization theorem. |
| Initial `β₀` globally smooth, lens rank, lens interior values | Baseline lens inputs in the canonical initialization argument; NOT supplied as a closed original initialization application here. |
| Whole-lens collision iff | Reflexivity with `β = β₀`. |
| Historical cap/sphere all-source lens value iff | Reflexivity with `β = β₀`. |
| Historical cap, sphere, frontier lens germs | Reflexive eventual equality with `β = β₀`. |
| Support compactness, support in open cap ball, cap equality off support | Empty support and `f = g`. |
| Removed subset, Removed finite, exact mixed ledger | Empty Removed and `β = β₀`, `f = g`. |
| Exact obstacle/source equation | Empty support makes the obstacle empty, so `Wacc = univ`; Removed is empty. |
| Cap sphere/Qt full-source value iff | Reflexivity with `f = g`. |
| Added-pair and added-image finiteness | Both empty. |
| Exact old/new self-pair and double-image ledgers | Union with empty set and `f = g`. |
| Disjointness from historical pair/image sets | Empty added sets. |
| Added-image containment in cap support image | Empty subset. |
| Exact historical triple ledger | Reflexivity with `f = g`. |
| Conditional native self-transversality | Identity implication with `f = g`. |
| Historical frontier simplicity | Explicit history input (:62); Q1 assumes it (:156), no initial producer in the pinned list. |
| Finite historical lens self-pairs and finite historical mixed set | Explicit history inputs (:63); Q1 assumes them (:157). |
| Historical mixed open-ball membership and whole-cap/whole-lens singleton fibres | Explicit history input (:64–67); Q1 assumes it (:158–161). |
| Historical mixed native tangent complementarity | Explicit history input (:68–70); Q1 assumes it (:162–164). |
| Finite historical sphere feet | Explicit history input (:71); Q1 assumes it (:165). |
| No historical lens/cap/sphere mixed triple | Explicit history input (:72); Q1 assumes it (:166). |
| Fixed `t₀` in the jet interval | Explicit raw input (:216); Q1 assumes it (:172). |
| Fixed historical exit in the open cap ball | Explicit raw input (:217); Q1 assumes it (:173). |
| Fixed historical exit has a whole-`K` singleton cap fibre | Explicit raw input (:218); Q1 assumes it (:174). |
| Selected pair when a step is needed | Positive finite remaining cardinal supplies a member, **COMPILED** in `finite_walk`; no selection is needed at cardinal zero. |

Thus the answer to “is every initial input supplied by a proved theorem?” is **NO for this frozen packet and its named supplier interfaces**. The algebraic state fields initialize without an additional geometric construction; the baseline lens/history/exit geometry still needs an exact source-bound original supplier/application. This is the declared scope, not proof of inconsistency.

**ARGUED**: the fixed historical exit remains admissible at every round. Q1 explicitly concludes `D.Δ t₀ ∉ Pacc` and complete CURRENT endpoint fibres (Q1 Target:181,191–198), using the current exact whole-lens obstacle equation and historical boundary/exit data. It does not require a new exit to be guessed. After a step the same state predicate and same historical exit hypotheses are available again. The conclusion `y ≠ D.Δ t₀` and disjoint start/exit charts are supplied by Q1, not added as success-shaped inputs to the step.

## (d) Same-witness discipline and supplier match

**ARGUED**, checked against source binders and the supplier signatures:

- Raw :199–218 fixes one `T,hT,w,F,g,S,E,i,j,D,C,β₀,t₀`. The local child index and the later hit-label `j` are lexically distinct; `Qt` is defined before the latter binder and uses the original child index. There is no torus re-selection through shadowing.
- Raw :116–120 binds one `γ,U,Hβ,B,A₂,Ewin,a,b,Rsrc,r,hr,Pnew,G` for the whole conjunction. The same `γ` is the closed axis of BOTH `A₂` and `Ewin`, with forward AND inverse reads (:132–138). `Ewin.target ⊆ A₂.target` and original `Qsafe` avoidance use those witnesses (:131).
- Both chart centres are fixed (:134): `a.symm 0 = y`, `b.symm 0 = D.Δ t₀`. The whole-cap inverse-image read, whole-lens read, and selected-pair uniqueness are :139–145. No replacement historical signed-boundary data on `f` is assumed.
- `actual_second_cap_finger_native` (:62–142) is generic in its current cap argument (called `g` locally in that supplier). Instantiate that argument by `s.f`, its ambient chart by THIS `Ewin`, and its lens by THIS `B 1`. Its ambient chart binder called `D` (:74) is a partial diffeomorphism, not the historical signed-boundary object `D`. Q1 supplies its chart inputs. This avoids the invalid shortcut of feeding historical signed-boundary data to a current-cap theorem.
- The radius is chosen by that supplier with its OWN complete tube bound; no equality with an old tube radius is assumed (:146–149). The actual `StraightArcCassonMove.move r hr` formula uses this radius and chart (:157–159).
- `originalProtectedFingerWitnessTransferTarget_holds` (Target:32–40) is applied to `F`, the CURRENT cap `s.f`, its full current witness, and THIS `G`. Its conclusion retains the original `F`. It does not assert that `f` remains pointwise the historical cap on its moving support.
- `accumulatedRoomTarget_holds` (Target:13–30,37–48) accepts historical `g,β₀`, current `f`, pre/post lens maps, this `G,Pacc,Pnew,a.source,Removed`. Its required pre-finger ledger is Q1's unchanged mixed ledger; its exact source obstacle equation is the old state invariant. Its hypotheses do not assume the after-state that it concludes.
- The native double ledger, complementarity and signs are in THIS `Ewin.symm` and at THIS terminal `G 1`; all four source points, both complete fibres, two distinct images, and reverse-order coefficients remain in the raw conclusion (:166–196).

The seven pinned suppliers appear sufficient for the proposed construction as a source-level DAG, but the actual assembly of all these witnesses and clauses has not been compiled in this review. That is the proof author's remaining work.

## (e) Truth, nonvacuity and literal strength

**ARGUED**: the empty-support initialization reduction demonstrates no extra algebraic obstacle in the state predicate once baseline lens geometry and a full cap witness are supplied. **ARGUED / NOT ESTABLISHED**: simultaneous existence of the original history/exit tuple is not proved here. Therefore this review does not claim the complete hypotheses have actually been instantiated at the original initial state. It also finds no contradiction forcing their negation.

**ARGUED**: with a selected current pair the conclusion is nontrivial: exact deletion and the successor equation forbid a stationary ledger; the finger creates distinct physical double images with complete two-point fibres. The universal step has no selected-pair obligation at an already terminal state. The generic conditional induction handles zero steps correctly, as compiled; its exact frozen-target instantiation remains source-argued.

**ARGUED + FILE-CHECKED existing compiled receipt**: reviewer `literal_exact` and reviewed StepLiteral:227–228 use direct `Iff.rfl` between the raw and full-literal definitions. In runs 002 and 003 the reviewer literal declaration elaborated and printed only standard axioms, but those whole runs failed on other declarations and are not counted as clean reviewer compilation. The existing source/object-bound StepLiteral-001 receipt has exit 0. Text inspection finds no retained `capFingerHistoryRead`, `capFingerStateRead` or `capFingerStepRead` use in the expanded proposition. Both the input and output state, the exact transition, and the cardinal equation are present. This is full definitional expansion, not a weaker consequence or producer.

## File integrity and provenance

**FILE-CHECKED**: `shasum -a 256 -c TARGET_FREEZE.sha256` was run in the reviewed directory before source review; all three entries returned OK. It is repeated after review below. Frozen source hashes:

| File | SHA-256 |
|---|---|
| StepTarget | `56d4d6db801dce94fb67c2224a705681e0b17069d2c197260abd05232a65b0fb` |
| StepLiteral | `fa5aa55437155dd22ee055032b4ba19a363fc6c8f8cbb39deb4bd39b7a893b4d` |
| IterationTarget | `e0e6489afccd1d1f72767b0b071663589bfceaffcf66ad0b800ff1ec16c145df` |

**FILE-CHECKED**: all seven entries in the reviewed `DEPENDENCIES.json` matched their actual source, object and receipt SHA-256 pins. Each named receipt has exit 0 and matches its source/object hash. The three reviewed modules' `*-001.json` receipts likewise have exit 0 and match the actual frozen source and imported object. These are provenance checks of existing receipts, NOT independent fresh builds or full transitive axiom/safety audits of the supplier closure.

## Scratch manifest and run results

Commands used exactly the prescribed runner, with its 240-second / 8-GiB watchdog and 8,000,000-heartbeat limit. Successful helper objects were written under `dev/probe/objs/`; no dependency was rebuilt. All logs and per-attempt source snapshots are preserved under `dev/probe/runs/`.

| Scratch source (current contents) | SHA-256 | Result |
|---|---|---|
| `dev/probe/Imp.lean` | `f41a72dd84a966e59953610a36b218477ce01c2948f0afcdbeeab757e96dab4a` | Pre-existing supplied import probe: run 001 exit 0; not launched by this review. |
| `dev/probe/ReviewBase.lean` | `3195bc0cc52a0a5acf9debd8cbad7b866a0bd5986abdf03880d50d5230f12e06` | Final contents run 006: TIME; earlier snapshots below. No successful object. |
| `dev/probe/ReviewInduction.lean` | `2547b00fda9fddfffd385875d295dd5de820ec5e13ecba72e8633837a349efd4` | Run 005: exit 0; generic finite induction and terminal Removed equality. |
| `dev/probe/ReviewIteration.lean` | `e4d2f7f030ed8225355531120398d289ea8e3bf60bc423d84c6a4dd1083f71a4` | Staging file; not run separately. Its body is included in run 007, which timed out. |
| `dev/probe/ReviewChecks.lean` | `b1c21e239ec619484e076616ac0eae4ff35e0ac5a7ffb6facbf843c428b4d86e` | Run 007: TIME; actual frozen-type checks NOT cleanly compiled. |
| `dev/probe/ReviewParametric.lean` | `90d5cda2a1655d82d0af0e5b21c6e2f5650dc7ca2662ef1bed132f8f31a6f611` | Run 008: exit 0; universal re-entry and cardinal arithmetic. |

| Run | Lean exit / runner exit | Guard | Seconds | Peak RSS KiB | Snapshot SHA-256 |
|---|---|---|---:|---:|---|
| `001-Imp` | 0 / 0 | None | 152 | 4756544 | `f41a72dd84a966e59953610a36b218477ce01c2948f0afcdbeeab757e96dab4a` |
| `002-ReviewBase` | 1 / 1 | None | 162 | 4802992 | `801666f55e2af67fffb2920a98152bf4284e930752a1a204ab5a4bf5aeb67d5a` |
| `003-ReviewBase` | 1 / 1 | None | 151 | 4828640 | `9cd3670a06b0813b242c5f589bc88198d2fba25c5f34d8e5a64ff0736eb0f969` |
| `004-ReviewBase` | -15 / 1 | TIME | 240 | 1009280 | `6e7d1c584fd4f7cd0ac2869947114b66db72a29da7eedcd384d80fc04c4f2dce` |
| `005-ReviewInduction` | 0 / 0 | None | 35 | 1517088 | `2547b00fda9fddfffd385875d295dd5de820ec5e13ecba72e8633837a349efd4` |
| `006-ReviewBase` | -15 / 1 | TIME | 241 | 899952 | `3195bc0cc52a0a5acf9debd8cbad7b866a0bd5986abdf03880d50d5230f12e06` |
| `007-ReviewChecks` | -15 / 1 | TIME | 241 | 844064 | `b1c21e239ec619484e076616ac0eae4ff35e0ac5a7ffb6facbf843c428b4d86e` |
| `008-ReviewParametric` | 0 / 0 | None | 68 | 1508592 | `90d5cda2a1655d82d0af0e5b21c6e2f5650dc7ca2662ef1bed132f8f31a6f611` |

Run 002 failed on reviewer namespace resolution. Run 003 failed on a reviewer set-finiteness cast and an unfinished initialization simplification. Its automatically generated `sorryAx` dependencies were from failed elaboration and are not accepted evidence; no such axiom was added in a successful helper. Runs 004, 006 and 007 were terminated by the unchanged TIME guard and emitted no diagnostics before termination. Run 005 cleanly compiled `finite_walk`; run 008 cleanly compiled `output_reentry`, `strict_cardinal_progress`, and `exact_delete_cardinal`, and imported the compiled `finite_walk`. The universal projection uses no axioms; the other successful declarations use subsets of `propext`, `Classical.choice`, `Quot.sound` only.

| Successful helper object | SHA-256 |
|---|---|
| `dev/probe/objs/ReviewInduction.olean` | `d077c1773c2735e04f44082c6fbc767691761433f3aba0561e7491b7a62945da` |
| `dev/probe/objs/ReviewParametric.olean` | `3ffacaab01391eafde87c7836c73859ff0a2277e7dc6e5f88757cfaa5eeeb400` |

Runner SHA-256 (`dev/probe/run.py`): `2fdf4e6e9dfb2c70b53b3617fc23a5fff80ab1acaaeb85ef308786d706a488c5`.
Environment SHA-256 (`environment/environment.json`): `ae7dafe00749ab7b3694f2abebc7374c87614a7f90b1d0ef2222a56e539ec1fb`.

No claim is made that the exact frozen-target induction, actual-type re-entry, or initial-state lemma obtained a clean fresh reviewer compilation. The source-level contract review and the generic compiled logical arguments are the stated scope of the PASS_WITH_SCOPE verdicts.

Final freeze recheck: **FILE-CHECKED PASS** on 2026-11-11: `shasum -a 256 -c TARGET_FREEZE.sha256` again returned OK for all three reviewed sources; hashes equal the initial check. No reviewed source was changed.
