05:20:21 START LEAD-R18-C
05:28:18 probe LeadImport exit=0 secs=448
05:43:34 probe H3YModelNegHelper exit=1 secs=691
06:01:11 probe AllModels-004 exit=124(TIME) secs=901
06:20:46 probe AllModels-005 exit=1 secs=685
06:39:52 probe AllModels-006 exit=124(TIME) secs=901
06:56:00 probe ProbePart1-007 exit=124(TIME) secs=901
07:07:28 probe Probe123-008 exit=1 secs=589
07:18:40 probe Probe123 exit=0
07:27:27 build H3YModelNegHelper exit=0
07:43:23 build H3YModelNegDomains-001 exit=124(TIME) secs=900
07:55:34 build H3YModelNegDomains exit=0
07:59:09 build H3YModelNegligible exit=0
08:03:03 probe AuditBuilt exit=0
08:03:58 DONE HANDOFF.md REDUCED (3/10 modules built & audited)
08:07:22 START CONTINUATION 1
08:17:09 probe Probe456-011 exit=1 secs=419
08:24:15 probe Probe456 exit=0
08:30:00 build H3YModelNegChain exit=0
08:32:26 build H3YModelBMono exit=0
08:36:36 build H3YModelBStage exit=0
08:47:41 probe 013-Probe78910 exit=1 secs=293 (diagnosed 6 fixes)
09:06:53 probe 014-Probe78910 exit=-15 secs=901 (M7 0 errors; M8 2 errors; split next)
09:14:12 build H3YModelBCompl exit=0
09:18:02 probe 015-ProbeLift exit=1 secs=193 (1 subtype_mk _ fixed)
09:22:17 probe ProbeLift exit=0
09:25:20 build H3YModelLift exit=0
09:29:56 probe 017-Probe910 exit=1 secs=123 (fixed 11 one-liners in M9+M10)
09:35:48 probe 018-Probe910 exit=1 secs=313 (only 1 redundant `; rfl` on M9 L101; removed)
09:39:12 build H3YModelMiddleR5F exit=0
09:40:46 build H3YModelPackageR5F exit=0
09:48:32 probe AuditR5FModel exit=0
09:48:49 ALL 10/10 modules officially built + 020-AuditR5FModel exit=0 (owned=465, closure=48423, std3, zero _unsafe_rec); HANDOFF.md updated; CLOSED
