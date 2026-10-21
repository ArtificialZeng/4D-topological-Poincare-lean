# Reproduce the two assigned checkpoints

Use the existing official compiler and read-only supplier objects in each
scope's archived environment. Each command retains a new numbered attempt,
its full log, source snapshot, watchdog and object receipt. Compile sequentially.

In `../native_cancel_pair_strip_final/`:

```sh
python3 environment/build.py NativeCancelPairStripFinal
python3 environment/build.py NativeCancelPairStripFinalConsumer
python3 environment/build.py AuditNativeCancelPairStripFinal
```

In this scope:

```sh
python3 environment/build.py NativeFiniteDisjointCancelTarget
python3 environment/build.py NativeFiniteDisjointCancelCore
python3 environment/build.py NativeFiniteDisjointCancelFinal
python3 environment/build.py NativeFiniteDisjointCancelConsumer
python3 environment/build.py AuditNativeFiniteDisjointCancel
python3 environment/verify_delivery.py
```

Both Target source hashes must retain their frozen values. The existing delivery
uses batch Target001/Core002/Final001/Consumer001/Audit001 and strip
Final001/Consumer001/Audit001. The verifier validates their current matching
records and the actual combined gate; it does not rebuild the root or any
other dependency. The coordinator handles all Git operations.
