# HANDOFF — LEAD-CX-CAPINIT

Status: DONE.

All four requested items DONE, conditional scope only. Twelve official modules all exit 0, all with prior identical passing probes. All five statement files remain byte-identical to TARGET_FREEZE.sha256. Throwing audits PASS: owned 28/generated 15/closure 94896/std3; seven exact contracts, nine origins, six actual single calls, exactly three residual hypotheses. VERIFICATION.json PASS binds source/object/receipt/supplier commits. Failed official builds: 0 for every module. Failed probes: InitialEmptyCore 1, InitialLensCore 2, InitialExitCore 2; others 0, no watchdog kills. R1–R3 and compatible original joint tuple existence remain unsupplied; no unconditional original initialization, embedded cap, terminal signed-chart ledger, or original theorem completion is claimed. Lead review is pending; no next packet started.

The original theorem is INCOMPLETE. Each round removes one mixed lens–cap pair and adds cap double points. The original joint tuple remains a fixed input, not an existence theorem.

## Official receipts and failed-build counts

- build/InitialAuditContracts-001.json: exit 0; peak 4819664 KiB; source 23ac326b3a01586dfd252d1c41f482c3def0101998a64f0b69ebb55692c0293a
- build/InitialAuditOwned-001.json: exit 0; peak 5360880 KiB; source 2b3afab0c44b61389b58b798df0aa74e36ae8dc10a0691faaa9b16650064f926
- build/InitialEmptyCore-001.json: exit 0; peak 4609504 KiB; source 9f06b4dfa63c5614c6a55175889e605c08f90b7c5885edf8a6a5196ba2252052
- build/InitialEmptyTarget-001.json: exit 0; peak 4596288 KiB; source 6b4b751692714b599521260e9bc7d19bd1d07bcdbea0f12dfea1679526b3fbaa
- build/InitialExitCore-001.json: exit 0; peak 4728528 KiB; source 618247a2abcc0c2f8065d1c0ac85e7cd8c2f14a03c44e13168fcec7ba08b5010
- build/InitialExitTarget-001.json: exit 0; peak 4588768 KiB; source 197794c51119f65e507d5349711a18fab7a60ad685a023a452b03dc61d3dbdfd
- build/InitialLensCore-001.json: exit 0; peak 4739520 KiB; source a7e803b82496b40f80500dac040b369041b01b551b231b3fa357c9540b38e42b
- build/InitialLensTarget-001.json: exit 0; peak 4759584 KiB; source ab7648e72a1512b5b435a7fc658316c9cc2496bda748db00009c506b43dc4bc4
- build/InitialResidualTarget-001.json: exit 0; peak 4775344 KiB; source 8f4d1865e104894c03541afc5ad38b18a27206aa3fe6eda17cfd5a1f74c934cd
- build/InitialStateAssembly-001.json: exit 0; peak 4759200 KiB; source 1b9e5d9e949af0e2550b91fbb0fff7fd231f7eccbcecd09d0bee6b40b0d3d472
- build/InitialStateAssemblyTarget-001.json: exit 0; peak 4754208 KiB; source 91ccd519ce78f6cf6c8430ffe1e17a3b09277973d342bbb4f6d1fc40a4f7c481
- build/InitialStateAudit-001.json: exit 0; peak 4595904 KiB; source 148dba00da040be35c479f449bbfa8595be300703b633d5c75b08ddfc9c46f28
- InitialAuditContracts: 0 failed official builds.
- InitialAuditOwned: 0 failed official builds.
- InitialEmptyCore: 0 failed official builds.
- InitialEmptyTarget: 0 failed official builds.
- InitialExitCore: 0 failed official builds.
- InitialExitTarget: 0 failed official builds.
- InitialLensCore: 0 failed official builds.
- InitialLensTarget: 0 failed official builds.
- InitialResidualTarget: 0 failed official builds.
- InitialStateAssembly: 0 failed official builds.
- InitialStateAssemblyTarget: 0 failed official builds.
- InitialStateAudit: 0 failed official builds.

## Probe attempts

- dev/probe/runs/001-Imp: exit=0 killed=None peak_rss_kb=4614752 secs=61 run=001-Imp
- dev/probe/runs/002-InitialEmptyTarget: exit=0 killed=None peak_rss_kb=4780960 secs=50 run=002-InitialEmptyTarget
- dev/probe/runs/003-InitialEmptyCore: exit=1 killed=None peak_rss_kb=4781536 secs=44 run=003-InitialEmptyCore
- dev/probe/runs/004-InitialEmptyCore: exit=0 killed=None peak_rss_kb=4717984 secs=48 run=004-InitialEmptyCore
- dev/probe/runs/005-InitialLensTarget: exit=0 killed=None peak_rss_kb=4760944 secs=43 run=005-InitialLensTarget
- dev/probe/runs/006-InitialLensCore: exit=1 killed=None peak_rss_kb=4655744 secs=52 run=006-InitialLensCore
- dev/probe/runs/007-InitialLensCore: exit=1 killed=None peak_rss_kb=4765744 secs=47 run=007-InitialLensCore
- dev/probe/runs/008-InitialLensCore: exit=0 killed=None peak_rss_kb=4634912 secs=57 run=008-InitialLensCore
- dev/probe/runs/009-InitialExitTarget: exit=0 killed=None peak_rss_kb=4626928 secs=44 run=009-InitialExitTarget
- dev/probe/runs/010-InitialExitCore: exit=1 killed=None peak_rss_kb=4777808 secs=45 run=010-InitialExitCore
- dev/probe/runs/011-InitialExitCore: exit=1 killed=None peak_rss_kb=4760752 secs=49 run=011-InitialExitCore
- dev/probe/runs/012-InitialExitCore: exit=0 killed=None peak_rss_kb=4767024 secs=44 run=012-InitialExitCore
- dev/probe/runs/013-InitialResidualTarget: exit=0 killed=None peak_rss_kb=4667616 secs=49 run=013-InitialResidualTarget
- dev/probe/runs/014-InitialStateAssemblyTarget: exit=0 killed=None peak_rss_kb=4664816 secs=45 run=014-InitialStateAssemblyTarget
- dev/probe/runs/015-InitialStateAssembly: exit=0 killed=None peak_rss_kb=4783264 secs=44 run=015-InitialStateAssembly
- dev/probe/runs/016-InitialAuditOwned: exit=0 killed=None peak_rss_kb=5435104 secs=52 run=016-InitialAuditOwned
- dev/probe/runs/017-InitialAuditContracts: exit=0 killed=None peak_rss_kb=4817776 secs=50 run=017-InitialAuditContracts
- dev/probe/runs/018-InitialStateAudit: exit=0 killed=None peak_rss_kb=4632576 secs=64 run=018-InitialStateAudit

## Files and hashes

`FILES.sha256` lists every current scope file (including this handoff) except the manifest itself. Pre-existing environment/runner/import-probe files are included for preservation binding. Objects and all failed-attempt snapshots/logs are retained.

## Review points

1. The canonical d/empty-support choice is conditional on R2; it does not construct relative general position.
2. The SAME original tuple is an explicit parameter; R1 binds its continuous sphere and mark, without supplying tuple existence.
3. The qualified exit fibre uses the SAME midpoint and still requires R3 source-ball membership.
