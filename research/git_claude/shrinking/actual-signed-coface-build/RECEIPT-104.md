# Receipt 104 — lane-wide all-owned axiom gate for CL-ACTUAL-BOUNDARY-PSI

- One audit over the WHOLE lane, beyond the per-module audits of receipts 51–103.
- `AuditPsiLane.lean.txt` (sha256 `5d73de9d5b1bed9a66174fc85524949382cfdcc905de99aea0781172395c8f0f`) imports `ActualBoundaryPsiAssembly`. It enumerates every
  constant whose defining module is one of the **75** `research/git_claude/shrinking/ActualBoundaryPsi*.lean`
  modules. Generated and internal declarations are included. It checks that every module is in the import closure.
- Official Lean 4.35.0 via `compile-small3.sh`: exit 0. Output `audit-psi-lane.txt`:
  `AUDIT-PSI-LANE modules=75 missing_from_closure=0 owned_declarations=4431 nonstandard=0`.
- Terminal `#print axioms` for `exists_actual_boundary_psi_of_product` and
  `corrected_signed_framed_checkpoint_of_product`: `[propext, Classical.choice, Quot.sound]`.
- Source integrity: every receipt-recorded source sha256 (62 lane sources across receipts 51–103) matches the
  committed file. So the objects audited are those of the committed sources.

Not claimed: `FullProductExists` (Codex, OPEN). Both terminal theorems remain conditional on it.
