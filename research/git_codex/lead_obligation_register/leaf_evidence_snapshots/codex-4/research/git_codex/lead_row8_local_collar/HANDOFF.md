# LEAD-CX-ROW8-COLLAR handoff

Status: DONE. Latest finished item: Official throwing audit passed; conditional local row-8 package complete.
Claude leads. No external writes, Git state changes, network, subagents,
environment edits or direct Lean invocations. Only the supplied runners used.

Conditional scope: the theorem takes the SAME supplied SourcePlacement and a
supplied root-chart configuration. The identity standard-model chart witnesses
only the local coordinate structure. Source/chart existence in the full
controlled construction, rows 5–7, raw comparisons, frame provenance, row-10
normalization and poincare_4d_topological remain OPEN/INCOMPLETE.

## Official receipts

| Receipt | Exit | Source SHA256 |
|---|---:|---|
| build/AuditLocalCollar-001.json | 0 | d1005a0def798a1376b06f44f514d625857a9ecd4ffdad71ffc36d116f3d6667 |
| build/LocalAdmissibleCollar-001.json | 0 | 0e0fa93c49ea9308c55e4da05ae8e467c20e9f6ff86e4fd524fed0371a86aa95 |
| build/LocalCollarTarget-001.json | 0 | ce43100ee00da3b0f6a117f04f8e5c8e4ddf3138e22e1eef02ac9ff761f46cd0 |
| build/RootChartRoom-001.json | 0 | 08f004a38194b1e327be8f5dddd1f138645071e7e690e48d76193b8bb8abdd78 |
| build/StandardRootChart-001.json | 0 | f16ab7259622df760de306a0592933b8d9853227557a780a032d158ff935be43 |

Failed official builds per module: {"AuditLocalCollar": 0, "LocalAdmissibleCollar": 0, "LocalCollarTarget": 0, "RootChartRoom": 0, "StandardRootChart": 0}.
Failed probes per module: {"AuditLocalCollar": 0, "LocalAdmissibleCollar": 2, "LocalCollarTarget": 0, "RootChartRoom": 1, "StandardRootChart": 0, "prepared import": 0}.
Failed probes (archived; per-module budget at most 15):
- 004-Room: exit=1 killed=None peak_rss_kb=4110960 secs=18 run=004-Room
- 006-Collar: exit=1 killed=None peak_rss_kb=4089776 secs=11 run=006-Collar
- 007-Collar: exit=1 killed=None peak_rss_kb=3923744 secs=12 run=007-Collar

All created files, including probe snapshots, receipts, objects and this handoff,
have SHA256 in SHA256SUMS. The manifest itself is the sole self-hash exception.
Prepared environment files, Imp.lean and run001 were supplied by the lead.
See PLAN.md, TARGET_FREEZE.sha256 and REPORT.md (when present) for exact scope.
