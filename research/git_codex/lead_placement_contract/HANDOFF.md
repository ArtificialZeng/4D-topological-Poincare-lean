# LEAD-CX-PLACEMENT handoff

2026-11-11. **AUTHOR_COMPLETE / TARGETS_FROZEN / INDEPENDENT_REVIEW_PENDING. Original theorem INCOMPLETE.** STOPPED after items 1–5 of the lead's brief. No further proof work, dispatch, integration or Git operation was attempted.

Scope: `/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_placement_contract`.

## Delivered

- `SPEC.md`: source sentences/pages, all data/equations, actual versus missing objects, model/collar qualification and finite-substitute semantics.
- `source/PlacementGeometry.lean`: original core/relative mapping cylinders, generator connecting cylinders and computed lower spines; separate simple/actual-edge finite framing calibrations; smooth finite models and boundary; native S–B quotient, retained pair and marked model/radius comparisons.
- `source/ControlledSBPlacementTarget.lean`: `SixStageGeometry`, `ControlledSBPlacement` and the explicit **UNPROVED** `controlledSBPlacementTarget`.
- `TARGET_FREEZE.sha256`: both final statement hashes. The initial successful freeze is retained as `TARGET_FREEZE-v1.sha256`; superseded snapshots/logs/receipts remain intact.
- `source/PlacementProjection.lean`: official elementary projection and compactness/noncompactness/type-level separation checks.
- `ROW8_STATE.md`: read-only row-8 packet/theorem inventory and exact remaining gap for each field. The historical 82% estimate is not changed or used as proof evidence.
- `source/AuditPlacementContract.lean`: throwing all-owned safety/std3, target-kind, constructor, exact-supplier, raw-edge-twist and upstream-module checks.
- `REPORT.md`, `VALIDATION.json`, `INPUT_PROVENANCE.sha256`: results, limits, all attempts, final receipts/hashes and 26 read-only input pins. `ARTIFACTS.sha256` covers the finished deliverables.

## Exact proved consumer

Namespace `Poincare4D.PlacementContract`:

```lean
ControlledSBPlacement.toPlacement (P : ControlledSBPlacement G) :
  ThreadingContract.OpenCassonPlacement F P.defining.Retained
```

The map is P.intoTower after the retained subtype inclusion. The same P.collar supplies the frame and attaching restriction; `toPlacement_attaching_model` proves its exact agreement with the marked candidate comparison under P.root.openMap. No new K, tree, chart or normalization is selected.

Other official elementary results: `SBDefiningData.compactK`, `ControlledSBPlacement.closedEmbedding`, `toPlacement_intoTower`, `retained_not_compact`, `no_finiteStage_retained`, `no_compactHandle_substitute`. The compiled `modelTowerStandard_not_record_cast` is a type-level failed-coercion test, with True as its exported type. It is not a proof of a logical nonimplication.

The finite substitute cannot supply **retainedGeometry**: a compact finite stage/compact handle cannot be the dense retained CH with its excluded quotient end. It also has no K embedding/frontier/four-spine data. This does not claim that finite standardness and genuine geometric placement are incompatible.

## Final official results

| Module | Accepted receipt | Exit |
|---|---|---:|
| PlacementGeometry | build/PlacementGeometry-003.json | 0 |
| ControlledSBPlacementTarget | build/ControlledSBPlacementTarget-002.json | 0 |
| PlacementProjection | build/PlacementProjection-002.json | 0 |
| AuditPlacementContract | build/AuditPlacementContract-001.json | 0 |

All 285 owned declarations in the three mathematical modules pass: no owned axiom/unsafe/partial/implementedBy declaration; transitive axioms only `propext`, `Classical.choice`, `Quot.sound`. Final math logs are empty; audit prints only success markers and standard axiom lists. No watchdog kill. Final target compile precedes final freeze, which precedes final proof compile. Current source/snapshot/log/object/environment hashes match the final receipts.

Commands are the prepared `python3 environment/build.py <Module>` and `python3 dev/probe/run.py dev/probe/<Module>.lean [<Module>.olean]`, Lean 4.35.0, caps 240 s / 8 GiB. No environment/config edit or dependency rebuild. Failed official builds: **0 per module**. Failed probes: geometry 3/15, projection 1/15, others 0. No strike threshold reached. REPORT.md lists every archived probe/hash/exit and superseded success.

## Three points for the different reviewer

1. **Source geometry and scope.** Verify the native S–B quotient/positive frontier, finite marked exterior comparisons, actual original boundary, the full relative negative mapping-cylinder clause and computed first-four spines against pp.379,393–395. The target is model-qualified with calibrated infinitely extendable input, not a theorem for every arbitrary old LevelTree or arbitrary collar. No instance/nonvacuity of the entire geometric input is proved here. Check the required piecewise smooth/Whitehead meaning of the presentations; typing and finite topology alone do not establish that meaning.
2. **Actual edge framing and model comparison.** Check `edgeFillRel` keeps the child `markingTwist` in the correct direction from CandidateTargets' diagnostic. The existing zero-child finite marked pair does not by itself supply `edgeFill/edge_outer_eq` for actual children. Check the full retained raw/corrected comparison and root-radius equations; if the raw model cannot satisfy them, revise to the certified corrected carrier rather than counting a vacuous model-qualified target as Theorem 5.1. No universal raw-model correctness is asserted.
3. **Same-map projection and collar boundary.** Verify the projection, pointwise model-root equation, noncompactness separation and exact closed/open collar lift. The extended geometric collar is not the row-10 automorphism-extension/normalization conclusion. The source's fixed full-collar equation remains an explicit relative construction output. No RelativeOpenStandard, actual return tube, Whitney move, reembedding or geometric existence theorem is proved.

## Final hashes

| File | SHA-256 |
|---|---|
| `SPEC.md` | `b5aa31577eeee9f6da00b85d2700e261b1e0bec2f1c7eb57bb9f5323c8aaa365` |
| `ROW8_STATE.md` | `25a3f13ae637607ecfb27eb74f22c0820eacc558cfa897376e9d25fda04ac138` |
| `source/PlacementGeometry.lean` | `6c3536e314857e2057ffc3e93ab50b3aa007e75145e1d388d180c09ddfd1adbc` |
| `source/ControlledSBPlacementTarget.lean` | `27ba3b3b90dad44246dae3249fce46d3ec9e859a4b913e4ce2862a4c0b71b94d` |
| `source/PlacementProjection.lean` | `703721d0df03ab64b283e4218c856e80ae1897ee19b94f6bd8f0f0582b5a286d` |
| `source/AuditPlacementContract.lean` | `d5a4237c6a1c106e26c395bcb0976c263a229535426bff9e407f438b2f674044` |
| `TARGET_FREEZE.sha256` | `e70cdcb9e513cf00280894ec76496848740eaeada37e8ebea0c84c8eabd2f7ce` |
| `INPUT_PROVENANCE.sha256` | `e1e1541ef27375db758a86bf1fde5ead75fe0b49e3057cbcdf238b09667eead9` |
| `REPORT.md` | `02aad5a5ba0d68eda061bbb6eb7b050310a626f161b794022906c2f991b9312c` |
| `VALIDATION.json` | `bd8dd8d8d406f55a236e44c51e349f1483fa19663c113593445a50f2f662e0ba` |

All writes remained in this scope. The threading/collar/handle-model/ideal scopes and integration/source records were read-only. No Git state change, install, sub-agent, configuration edit or session control occurred.
