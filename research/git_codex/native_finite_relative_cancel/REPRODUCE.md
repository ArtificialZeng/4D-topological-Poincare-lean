# Reproduce this assigned scope

Run sequentially from this directory using the official bounded wrapper.
Dependencies and the previous finite assembler remain read-only.

Checkpoint 1:

```sh
python3 environment/build.py NativeFiniteRelativeCancelTarget
python3 environment/build.py NativeFiniteRelativeCancel
python3 environment/build.py NativeFiniteRelativeConsumer
python3 environment/build.py AuditNativeFiniteRelative
```

Checkpoint 2, using the same frozen Target module:

```sh
python3 environment/build.py NativeFiniteCriticalCore
python3 environment/build.py NativeFiniteCriticalFinal
python3 environment/build.py NativeFiniteCriticalConsumer
python3 environment/build.py AuditNativeFiniteRelativeFinal
python3 environment/verify_delivery.py
```

The Target source must retain its frozen hash. Current selected receipt numbers
are listed in REPORT/RECEIPT; each build appends a new numbered receipt and
preserves its complete log/source snapshot. The wrapper watches time and RSS
and refuses an unchanged source/environment retry after its own watchdog kill.
The verifier seals the current matching sources, objects, environment, logs,
snapshots and all-owned gate, including the preserved failed attempt. It does
not rebuild predecessors or perform Git operations. The coordinator commits.
