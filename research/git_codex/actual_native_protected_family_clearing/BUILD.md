# Reproducing the owned package

Use the source-bound official Lean wrapper with the supplied environment and already compiled suppliers:

```sh
python3 environment/build.py NativeProtectedFamilyTarget
python3 environment/build.py NativeProtectedFamilyCore
python3 environment/build.py NativeProtectedFamilyRaw
python3 environment/build.py AuditNativeProtectedFamily
python3 verify_recorded_evidence.py
```

Run from the package's parent checkout with the corresponding package-relative wrapper path, or from this package as shown. Each invocation preserves its own numbered source snapshot, compiler output and receipt. The fixed evidence checker names the accepted historical receipt IDs and verifies their actual source bytes; new reproduction receipts do not replace the historical record.

The compiler is the pinned official Lean 4.35.0 binary. The wrapper imposes a 240-second and 5-GiB-RSS per invocation bound and refuses identical repeats after resource termination. All actual source attempts, including initial errors, are preserved. The all-owned gate checks the literal raw theorem against the frozen target and enumerates generated/private declarations alongside public declarations, including transitive axiom dependencies. No supplier is rebuilt in this package.
