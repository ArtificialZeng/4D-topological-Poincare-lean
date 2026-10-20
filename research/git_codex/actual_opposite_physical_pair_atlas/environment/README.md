# Author build environment

The configured compiler is the pinned official Lean 4.35.0 binary. The new
scope's object directory has priority, followed by the already built DS158
object directory and its existing tested dependency path. The configuration
and driver are local to this scope. No dependency source or object was rebuilt.

Actual author commands, from this packet directory:

```
python3 environment/build.py OppositePairChart
python3 environment/build.py ActualOppositePhysicalPairAtlas
python3 environment/build.py Audit
```

Each was run once. The primary logs are empty. The audit log contains all 14
owned declarations and six explicit axiom queries. The receipts bind source
before/after, compiler command, log and output object. The inherited driver
does not hash its environment at process start; the frozen environment identity
in the packet manifest is an observed freeze-time identity, not a fabricated
start-time observation.
