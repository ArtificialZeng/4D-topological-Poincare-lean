# Handoff to root

Import `RoundExitRegularityRaw` for the frozen-target literal consumer
`Poincare4D.ActualRoundExitRegularity.actual_fixed_round_exit_regularity`.
It takes the actual X/tube/collar/F/N/B context and SAME alpha with hs/he/hr,
and returns q sphere membership, q outside the actual exception set,
injective mfderiv at q and unique whole-closed-disk preimage, for q = -Complex.I.

For convenient implicit context use the already compiled
`actual_round_boundary_regularity B alpha hs he hr q hq hcorner` in
`RoundExitRegularityCore`; specialize with ActualRoundExitGerm.lower_exit_sphere
and lower_exit_not_corner. Output is
`q ∉ Eδ ∧ Injective (mfderiv IPlane JFour δ q) ∧ wholeClosedDiskUnique`.

The old B and alpha remain literal. B.boundary_clean and B.rank are consumed;
no q-clean or embedded-disk premise is added. ExitData remains owned separately.
Target001/Core001/Main001/Raw001/Audit001 all passed with zero warnings and
no failed attempts. ALL8/std3/safety, private0/generated1; final source-bound
receipts and provenance passed verify_evidence.py and are in VERIFICATION.json.
Proof/evidence seal: `1131272f2d3546f76b3f54b23992c08cebaa9dcb` (32 exact manifest files).
Root explicitly granted this isolated index window. Manifest hashes bind the
proof-commit bytes; this handoff is updated separately in a metadata-only commit.
No mathematical content changed and no new build or push was performed.
Index is released to root after the handoff-only commit. Independent review pending.
