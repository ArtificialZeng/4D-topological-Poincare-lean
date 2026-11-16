# LEAD-CX-ROW2-WRAPPER

Status: DONE.
Lead: Claude. Assigned scope only; no Git mutations, network, sub-agents or dependency rebuilds.

Target: `forall T m, Nonempty (PlacementContractR3.Spines T m)`, exactly the R3 spine record used by `GeometricTower.spines` and `SBDefiningData.spines` (at five).
Proof: accepted `blockSpine`, accepted R2 finite edges and the normal-zero center-circle equality. No nonterminal, valence, sign or smooth-stage hypotheses.
Scope: finite topological spine record and connecting endpoints only. Whole-tube/framing comparisons, raw-stage comparisons, smooth stages and geometric placement are not proved. The original `poincare_4d_topological` is INCOMPLETE.

## SpinesR3Target: DONE
- Source sha256: `6ef934650358264d05e0c010409c966d37249d0049d8f1c19bc9cc35928a5ec4`.
- Failed official builds: 0/3; failed probes: 0/15.
- Official `build/SpinesR3Target-001.json`: exit 0; source sha256 `6ef934650358264d05e0c010409c966d37249d0049d8f1c19bc9cc35928a5ec4`.

## SpinesR3Instances: DONE
- Source sha256: `3b5a65c914bf76a58a1d9e3b52665b0efbed50010706093f29950fca3cc3e31d`.
- Failed official builds: 0/3; failed probes: 1/15.
- Official `build/SpinesR3Instances-001.json`: exit 0; source sha256 `3b5a65c914bf76a58a1d9e3b52665b0efbed50010706093f29950fca3cc3e31d`.

## AuditSpinesR3: DONE
- Source sha256: `dca2a4a8651902307e8ad7af6a75b11a172ee80824e0b7d4edf51ac816a062b3`.
- Failed official builds: 0/3; failed probes: 1/15.
- Official `build/AuditSpinesR3-001.json`: exit 0; source sha256 `dca2a4a8651902307e8ad7af6a75b11a172ee80824e0b7d4edf51ac816a062b3`.

## Audit result
PASS: 10 owned declarations, including finiteSpines._proof_1; each root explicitly walked, no unknown constants. Exact target/producer/both contract fields and required supplier edges passed. Only propext, Classical.choice, Quot.sound. All three official builds exited 0; no watchdog kills. See REPORT.md and preserved run logs for the two corrected probe failures.

## Recovery
Use only `python3 environment/build.py <Module>` or the supplied probe runner. Environment and supplier files remain read-only. Do not rerun successful unchanged builds.
Pending: none; see REPORT.md for the proved boundary.

## File integrity
TARGET_FREEZE.sha256 freezes the target. FILE_SHA256SUMS lists SHA-256 for every newly created artifact (including this handoff), except its own necessarily self-referential digest. Pre-existing supplied environment/runner/Imp files are excluded. All files below source/ and all recorded official sources match their receipts.
