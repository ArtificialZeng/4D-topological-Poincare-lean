# Freeze — CL-ACTUAL-C3-PAIRED-CAP-LEDGER

- `source/PairedCapTarget.lean`: built by `environment/build.py` into `build/PairedCapTarget-001.json`, exit 0, zero warnings, std3. It is byte-identical to probe run `001`. Committed BEFORE any proof.
- Frozen: `Poincare4D.ActualC3PairedCapLedger.originalC3PairedCapLedgerTarget`, with its raw consumer `originalC3PairedCapLedgerExactRaw`.
- Body check: root `RetainedUnitTarget.lean` lines 45-77 (`originalC3NativeUnitTarget`, freeze `2f0cf4d50`) differ from this body ONLY by the inserted conjuncts (1)-(5). `diff` shows insertions only. All SAME witnesses `χ, d, ε, a, b, θ, ell, S, p` and all previous conclusions are verbatim.
- Environment: own objects, then root `actual_original_c3_transverse_assembly/environment/environment.json` LEAN_PATH verbatim (committed in `383ba1279`, sha `023eac700d3f…`).
