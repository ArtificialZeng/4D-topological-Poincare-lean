# Initial harness attempt

The first author runner stopped before invoking Lean: the older accepted contract peer stores its authoritative lists as `evidence/actual-loader-provenance.json` and `evidence/source-resolution.json`, while the newer TimeCover peer uses `actual-loader.json` and `real-headers.json`. The initial empty evidence directory and the exact initial verifier are preserved as `evidence-initial-peer-schema-mismatch/` and `verify-initial-peer-schema-mismatch.py.txt`.

The corrected verifier recognizes these two exact schema variants, checks each root receipt against the accepted verification/report/freeze, and checks every actually selected source and physical object against those peer records. It then starts with a new empty object directory. Neither Lean source changed after `SOURCE_FREEZE.json`; the final successful gate is `evidence/verification.json`. The initial manifest-loader stop is not counted as a successful compilation or verification.
