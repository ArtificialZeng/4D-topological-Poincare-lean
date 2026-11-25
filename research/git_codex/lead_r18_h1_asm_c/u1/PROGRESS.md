05:20:47 START session; launching LeadImport.lean probe
05:25:38 LeadImport.lean probe finished (run=001-LeadImport, 249s) exit=1: missing NegDual.olean under lead_h1_i5_chain_r16_cx/dev/staging/union/DifferentialGeometry
05:51:20 Created nested scope u1 via mkscope_from.py (1880 read-only DG symlinks + M4 before H1 union) exit=0
05:59:39 u1 probe 001-LeadImport exit=1 (missing .olean.server companion symlinks); added 1361 .olean.server/.olean.private/.ilean/.ir read-only symlinks exit=0
06:07:10 u1 probe 002-LeadImport: all 4 imports and T1-T3 proofs compiled cleanly; fixed paren typo in run_cmd check
06:13:59 u1 probe 003-LeadImport PASS (ALL_THREE_EXACT_TYPES_VERIFIED_OK, 349s) exit=0
06:17:26 Official build H1AAssembly-001 exit=0
06:32:33 Audit probe 004-AuditH1A timed out at 905s (exit=1)
06:34:40 004-AuditH1A timed out at 905s due to 3x interpreted 140k-constant closure walk; streamlined AuditH1A to moduleData walk + C++ collectAxioms + direct consumes + #print axioms
06:45:37 005-AuditH1A verified CLEAN constants/axioms/types; fixing 2 namespace prefixes in example for clean exit=0
06:57:46 006-AuditH1A PASS exit=0; HANDOFF.md written; all gate-mirror checks PASS; CLOSED
