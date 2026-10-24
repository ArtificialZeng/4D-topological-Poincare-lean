# DELTA — committed finite-band (multiband) proof, appended to review `a958644c8`

- Contract: integration `dd33c490c`, the appended section of `CL-ACTUAL-NATIVE-CLEARING-MILESTONE-REVIEW/TASK.md`.
- The prior findings and the independence disclosure of `REPORT.md` / `a958644c8` are retained unchanged.
- **Added disclosure.** This delta consumes my `06f540abb` (finite-band core and cover). Independence again covers only
  root's bodies and assembly.

## Verdict: root `09707401c` / `61828afbe`, `actual_native_multiband_avoidance` — PASS_WITH_SCOPE

**Statement** (`NativeMultibandAvoidanceTarget.lean`, frozen at `09099456b` and byte-identical at the proof):
- the single-band `NT` with `B = ⋃ l, range (nativeBand sign (k l) (r l) (s l))` for a finite `κ` with
  `0 < r l < s l < 1`;
- PLUS the output `CurveImage sign (H 1 '' A)`.

**The delta is exactly the single-band chain re-instantiated:**
- `MultibandCoreStep.lean:16-48` = `NativeCoreStep.native_core_step`, with root's single-band target core replaced by
  my `06f540abb` `.1`. That is ONE common move for ALL bands, with `P = A ×ˢ T` and `ε = 1`. The protection, `Controlled`
  and `CurveImage` transport are the same.
- `NativeMultibandAvoidanceMain.lean:16-71` = `NativeFiniteAvoidanceMain`, with:
  - `B` as the finite union, compact by `isCompact_iUnion` (`:23-24`);
  - the cover from my `06f540abb` `.2` (`:25-27`);
  - the SAME `O`, `C j`, `T = B \ O` and `step`;
  - the SAME imported `finite_clearing` (reviewed in `a958644c8`; imported, not copied);
  - the SAME final coverage `hclear` (`:57-64`).
- **New:** `hQnew` is now EXPORTED (`:66`). This resolves the `CurveImage` part of my observation O1. The
  `SmoothChartTransport`/marks/arbitrary-`P` outputs are still not exported; this remains non-blocking.

**Evidence (no rebuild).**
- All 5 final receipts were re-hashed (Target, Raw, MultibandCoreStep, Main, Audit). The source equals both the proof
  blob and the live file, the olean matches, exit 0, 0 warnings, 0 `sorry`.
- Frozen Target/Raw are unchanged.
- The audit is ALL5 (private 0, generated 0), closure 86,307, std3, with the safety and exactRaw PASS line.
- Root's LEAN_PATH resolves my `FiniteNativeBandCore` to my scope, and its olean equals my receipt.

Every checklist item of `a958644c8` carries over: the ORIGINAL objects, the canonical topology, the inputs, the inverse
margin, the exact equalities, the step discharge, residual protection, composition, coverage, empty cases and std3. The
only change is from one band to a finite family, cleared by one common move per chart.

**Scope.** This is p389 arc/annular-shadow general position for a FINITE family of ORIGINAL bands and GIVEN arcs. It
does NOT supply native changed-`C_j` arcs (4.2), 4.3, Whitney, infinite Casson or DET. The original theorem is OPEN.
