# Actual compact supported annular coordinate isotopy

Task CX-ANNULAR-COMPACT-SUPPORTED-ISOTOPY. Exact raw `AnnularCompactTarget001` frozen at890f708a72a033fdd9c1a5d3263b240173a38dc3. Read REPORT.md and VERIFICATION.json.

API: `Poincare4D.ActualAnnularCompactSupportedIsotopy.annularCompactSupportedTarget_holds`, module `AnnularCompactMain`.

Inputs are only the actual native zero-fixed map on an OPEN base, native derivative invertibility, compact core and original caller-open room. Output is a genuine global coordinate diffeomorphism isotopy with joint smooth forward/inverse, initial identity, full compact closed-core tracking of the nonidentity fibre jet J_f to f, entire zero-plane fixation and one actual compact support inside the SAME caller V. Successful charts, inverse-axis reflection and isotopies are proved outputs, not inputs. Empty compact S is allowed.

Two real uniform rooms and the large-room augmented injection supply the inverse-axis reflection required by the existing CompactLocalIsotopy theorem. No normal-loop contraction, zero framing, physical ambient-X extension or full Poincare completion is claimed.

Source validation: `python3 environment/verify_receipts.py`. Actual official4.35 guarded builds use `python3 environment/build.py ModuleName`. Root owns commits/integration. Previous frozen scopes remain untouched, all failed attempts retained, independent semantic acceptance separately recorded.
