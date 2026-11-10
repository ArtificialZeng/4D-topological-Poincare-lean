# Optional statement checks (not official or independent evidence)

`python3 dev/probe/run.py dev/probe/StatementChecks.lean` returned **exit 0** in
`dev/probe/runs/008-StatementChecks/log.txt`: 138 seconds, peak RSS 4,140,640 KiB, no watchdog kill.

The probe elaborates applications of the EXISTING S3 theorem to `.tubes` from each new adapter contract. Both the
parameter and root argument lists are accepted. These are conditional type checks; no adapter witness or target
proof is supplied or declared.

The probe also enumerates every declaration owned by the three imported target modules, including generated and
private declarations, and rejects owned axioms, unsafe/partial/implementedBy declarations and nonstandard transitive
axioms. It reports:

```
STATEMENT_ONLY_SAFE_STD3 IdealOneStepAdapterTarget 22
STATEMENT_ONLY_SAFE_STD3 IdealTreeAdapterTarget 37
STATEMENT_ONLY_SAFE_STD3 IdealDecompositionAdapterTarget 3
```

All four target names are checked to be DEFINITIONS of `Prop`, not assertions of those propositions. This confirms
that the frozen packet contains statements, with allowed dependencies; it is not a proof-acceptance gate or an
independent semantic review. The three official `-001` target-build receipts remain the official evidence.

Other new probes: 002 / 003 / 005 failed and are retained as explained in HANDOFF; 004 / 006 / 007 passed.
The prepared 001 import probe predated this run. No target reached either strike threshold.
