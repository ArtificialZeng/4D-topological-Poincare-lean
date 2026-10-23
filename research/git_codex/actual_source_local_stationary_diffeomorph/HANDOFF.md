# CX-ACTUAL-SOURCE-LOCAL-STATIONARY-DIFFEOMORPH handoff

Proof commit: `b1bf78e205ac1d0e549194c9bf78181d87e7698d`.
Corrected task contract: `2776fd51b`; initial contract: `940d31c22`.
Author: Codex `/root/local_stationary_chart`.
Recorded: 2026-10-23T02:45:43.927141+00:00.

Import `SourceDomainStationaryRaw` from this scope's existing objects directory.
API:
`Poincare4D.ActualSourceLocalStationaryDiffeomorph.actual_source_local_stationary_boundary_chart`.
Arguments: δ S Uδ US hUδ hUS hδarc hSarc hδ hS hinj hclean.

The theorem constructs the SAME `stationaryBoundaryMap δ S` as one genuine
smooth partial diffeomorphism on an open neighborhood of the entire compact
central axis, with a single positive coordinate width and the full exact
zero/sheet formulas. Inputs use only ContDiffOn∞ on actual open Uδ and US,
containing the respective complete closed arcs, plus the original arc injection
and clean three-column independence. No global smoothness, globally smooth
extension or successful local chart is assumed.

Supporting proof supplies local smoothness of the actual polynomial fourth
direction, unchanged moving-map derivative and stationary-map derivative from
ContDiffAt inputs. A single explicit open neighborhood is made from all four
actual coordinate reads, then inverse-function and compact-injective gluing
construct the chart. This avoids the unsupported conversion from pointwise C∞
to one C∞ neighborhood.

The initial pointwise specification is retained as withdrawn/unsupported, with
its own freeze and compilation. It is NOT proved, and no formal falsehood or
impossibility claim is made. Root's corrected contract2776fd51b is the theorem
actually proved. Its Target compiled and froze before construction Core;
earlier supporting differential work is disclosed in TARGET_FREEZE.json.

Final official Lean4.35 receipts: corrected Target-001, Differential-002,
Core-001, Raw-001, Audit-001. ALL17 (2 generated,0 private), std3/safety and
exact corrected Target/Main/raw PASS, zero final warnings. The owned audit
also includes the withdrawn specification definition. All final source/object,
wrapper/environment hashes match receipts. Failed Differential-001 is preserved.
Author verified; independent semantic acceptance remains separate.

Real next consumer: root supplies original δ/S, actual ambient-inverse source
domains, arc injection and clean3, composes this adapted Euclidean chart with
the original ambient chart, and applies source-local native cleaning a0429d551.
These original producers and native composition are not claimed supplied here;
they must not be added as fresh assumptions to the original Poincaré theorem.
Later corner compatibility and full band assembly remain consuming obligations.
Original theorem incomplete/unsubmitted; no Whitney/DET/infinite Casson or
same-W product completion claimed.

Only this exclusive scope was written. Shared CD index used only in root's
seal window; no foreign files, dependency rebuild, UI/model call or public push.
