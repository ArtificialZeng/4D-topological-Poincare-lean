# Handoff: genuine explicit strip and sheet-normal winding

Exclusive scope: `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/actual_boundary_twist_strip/`.

Import `StripRawConsumer` for CP1 and `SheetWindingConsumer` for CP2; namespace `Poincare4D.ActualBoundaryTwistStrip`.

- `exact_raw_consumer` is the FULL expanded certificate-free CP1: globally smooth/injective/immersive root formula, actual full differential, exact CLOSED-square sheet incidence, unique transverse point with actual normal derivative `(-pi*a,b/2)`, exact boundary/end formulas and top mismatch.
- `actual_unique_transverse_parameter` gives the real unique interior parameter and bijective normal derivative.
- `vertical_no_germ` and `right_vertical_no_germ` prove that vertical edge value matching does NOT give a smooth gluing germ when v≠0.
- `exact_sheet_winding_consumer` constructs the actual nonzero ellipse loop, explicit nonzero homotopy to `standardTwist (-1)`, and integer winding -1.
- `actual_boundary_normal_winding` ties that loop to the actual boundary differential. This is SHEET-normal winding, not the original prescribed Whitney DISK-normal integer.

CP1 gate: `build/AuditStripCP1-001.json` (ALL63). Combined gate and complete counts: `RECEIPT.json`. Official435, bounded 240s/8m builds, all-owned/private/generated std3/safety; failures and source/object/log receipts preserved. `MANIFEST.json` and `host_commit_files.json` seal the artifacts for host commit. No Git/models/push/foreign writes/dependency rebuild.

Freeze caveat is explicit: initial Target002 had an implication/iff precedence transcription error, caught by raw theorem assembly. Target003 parenthesizes the intended SPEC incidence and was frozen before successful composite proof. Component proofs predate that corrected freeze. Both freezes and every attempt remain preserved; do not claim a perfectly unchanged initial target.

Open leaves: smooth localization with open outer gluing band and reproved rank/injectivity/incidence; actual SAME original beta-collar/sheet adapted room; actual modified disk and NEW collar germ; complete prescribed frontier lift and corner data; geometric comparison to the true DISK-normal quotient/integer; finite correction with introduced intersections; tower/DET/Whitney moves/cancellation/product. The top is not fixed, and old whole-boundary eq_open does not survive unchanged. Optional Psi/reflection are not proved here.

The sealed predecessor remains unchanged. Interrupted self-pair Target WIP remains UNSEALED and uncompleted; do not mistake that WIP for a finished self-pair producer. Host-held lock authority and the sandbox-denied process inventory are recorded in `provenance/WRITER_CHECK.json`.
