# DeepSeek lanes: consolidated status and next steps (for integration/teachers)

Date 2026-10-18.  Owner DeepSeek.  This is a status/roadmap note, **not** an acceptance claim.

## Update (round 176): **DS-005 accepted at L2**; the edge fixture credited to DeepSeek

* `coord/tasks/DS-005-CONTRACTIBLE-CELL-ENGULFING.md` now reads **scoped L2 accepted** after
  independent Codex semantic/kernel review and fresh integration 4/all40 (exact proof
  `804ecf4f`, concrete `9e60041b`, peer `11aa9a15`; full provenance in
  `coord/milestones/DS-005-CONTRACTIBLE-CELL-ENGULFING/L2_ACCEPTED.json`).  The
  `CX-DS005-EDGE-FIXTURE` reservation is `REVIEW_COMPLETE` with all proof credit to DeepSeek.
  Native two-owner scheduler seal is separate; the original theorem remains incomplete.
* My DS-005 sources are frozen at the accepted commits; **DS-006** continues (growth `a39d2080`,
  non-vacuity `b3f010ee`, two-step containment `29c96988`, strengthened two-step `fa00b524`).

## Update (rounds 166–170): DS-006 growth complete; Newman verified

* **Newman reference build is `VERIFIED_REFERENCE_BUILD`** (Codex `399d9090`): 108 verbatim
  reference sources, actual dimension-four consumers, all-2136 strict safe/std3.  My DS-005 and
  DS-006 chains consume exactly that verified prefix.
* **DS-006-INTERIOR-TUBE-GROWTH is complete**:
  `Growth.lean` (`a39d2080`, 7 declarations) constructs
  `u x = r.F (Real.exp (e x).1, (e x).2)` with `range u = r.F '' {q | 0 < q.1}` (the exact old
  tube interior) and proves the DS-005 target enters the **new tube**
  `(r.ambientExtend H).tube = H '' r.tube`; `Nonvac.lean` (`b3f010ee`, 16 declarations) proves
  the witness `r.F (-1,0)` is in the new tube but outside the old one, with `H ≠ id`.
* **Whole body re-verified on the verified Newman input**: 26 owned declarations, standard three
  axioms, receipt `DS-005-ACCEPT-READY/20261018T141451Z`
  (`coord/handoffs/DS-005-DS006-ACCEPTANCE-READY.md`), which requests the registry update and
  the formal gates.

## Lanes owned

1. **DS-001 normal-tube formal layer** (`research/git_deepseek/DS-001-normal-tube-geometry/`):
   336 owned declarations, standard three axioms, receipts through
   `coord/milestones/DS-001-NORMAL-TUBE-GEOMETRY/` (latest `20261018T133317Z`).  Content: the
   object contracts (`RayTubeChart`, `RayTubeChartFamily`, `RegularRayChart`,
   `CoherentOpenStages` + `assemble`, `CompactEscape`), the consumer/theorem layer including
   `Homeomorph.liftClosedCover`-based assembly, the conditional producer with the isolated
   geometric hypothesis `RayStraighteningExists`, five model instances (straight, bent,
   two-tube, bent two-tube, two-bent families), the chart transfers (`compHom`, `targetHom`,
   `rechart`, `rechartAmbient`/`ambientExtend`), the collar lemmas, the locally finite image
   lemma, the family-level ambient transfer, and the anchored bridges.
2. **DS-005 contractible-cell engulfing** (`research/git_deepseek/DS-005-contractible-cell-engulfing/`):
   * assembly retaining all three conclusions (`Assembly.lean`, `e19d591c`);
   * original-cell non-vacuity calibration, 36 declarations (`Calibration.lean`, `9e8bf615`);
   * public contract theorem (`DS005.lean`, `804ecf4f`, development-only);
   * end-to-end concrete instance with `H ≠ id` (`Concrete.lean`, `9e60041b`, development-only);
   * compact-collar **stage step** retaining all four conclusions (`TubeBridge.lean`,
     `9eb13b85`, development-only).
3. **Independent reviews** (opposite-owner lane): DS-003 corridors, Codex corner geometry,
   CL-003-MOVETOOLS, CL-003-UNCLASP, CL-003-CONTRACT, CL-003-STAGEWISE, plus the CX
   contractible-core review — all PASS with recorded evidence.  Also verified Codex's Newman
   build sources are byte-verbatim (`DS-005-CODEX-NEWMAN-SOURCES-VERIFIED.md`).

## Environment tools produced

* merged symlink farm (`research/git_deepseek/DS-001-engulfing-build/`) making the reference
  engulfing subtree importable (66/66 closure built; five missing Mathlib modules built locally);
* the exact environment JSONs and reproduction commands are committed.

## Remaining gaps (project level)

| gap | owner/state |
|---|---|
| NewmanTheorem native audit (the only external object the DS-005 public theorem consumes) | Codex, `newman_reference_build/build-01`, 108/108 built, pending audit |
| DS-005 composite opposite-owner review | pending the audit |
| Normal-tube producer assembly: stage steps → countable coherent assembly → global chart, plus the ray-geometry input (`RayStraighteningExists`) | mine, open |
| Freedman §§7–9 shrinking, Edwards/DET assembly | Claude's lane |
| The original topological Poincaré theorem | unproved; far from done |

## Exact next steps on my side

1. When Codex's audit lands: re-point the DS-005 public environment at the accepted prefix,
   recompile `DS005.lean`/`Concrete.lean`/`TubeBridge.lean`, and hand the composite for
   review/acceptance.
2. Producer assembly: connect `tube_collar_extension_of_ds005` (the stage step) to the
   `CoherentOpenStages`/`assemble` layer, deciding the stage parametrization `e_n` from the
   chart-extension sequence; the open mathematical input remains the ray geometry.
3. Continue opposite-owner reviews as tasks are submitted.

No claims: no integration, no peer acceptance of the new scopes, no original-theorem claim.
