# Reproduce this assigned slab-product packet

Compile sequentially from this scope with the official bounded wrapper:

```sh
python3 environment/build.py CancelledNativeSlabTarget
python3 environment/build.py CancelledEndRegularity
python3 environment/build.py CancelledSlabData
python3 environment/build.py CancelledSlabGeometry
python3 environment/build.py CancelledSlabConsumer
python3 environment/build.py AuditCancelledNativeSlab
```

The source of all three Targets must retain its frozen hash. The delivered
passing attempts are Target001, EndRegularity002, Data001, Geometry001,
Consumer001 and Audit001. New builds append numbered source-bound receipts;
the failed EndRegularity001 evidence is retained. Dependencies remain read-only.

`python3 environment/verify_delivery.py` validates current matching compiler
evidence, all source/object/log/snapshot/environment hashes, Target freeze,
checkpoint records, read-only suppliers and the complete all-owned gate.
It creates the delivery receipt/manifest only once and otherwise requires
the existing seals to match exactly. It never overwrites a different historical
seal; a changed future packet must preserve this delivery's evidence separately.
The coordinator performs all Git operations.
