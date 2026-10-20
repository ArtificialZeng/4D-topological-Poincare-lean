# Connelly expanded regions: repaired author packet

The two root-authored mathematical modules now actually compile under official Lean 4.35.0: ConnellyExpandedRegions-006 and ConnellyAdjoinedRegions-004, both exit 0 with empty logs. ONE all-owned Audit-001 passed ALL23 declarations: 21 named and 2 generated/internal, private count 0. All transitive axiom dependencies are confined to propext, Classical.choice, Quot.sound. New owned axioms, unsafe, partial and implementedBy declarations are rejected. Twelve key #print axioms checks also passed.

## Preserved contracts and repairs

The mathematical contracts and argument order are unchanged:

- graphPoint e a ha b;
- adjoined_mem_expandedRegion_iff e he h hzero a ha q.

Their signatures were checked identical after removing whitespace. The first repair uses the explicit unitInterval equality -(-1)=1 in graphPoint_neg_one. The second repairs Prod.ext elaboration in adjoined_at_graphPoint. Remaining edits only normalize typed forall/function-application whitespace, including h (b,0). No hypothesis, proposition, definition or mathematical theorem was replaced. Root authored the original mathematical sources; this subagent supplied the bounded compiler repairs and frozen author metadata. This is not an independent peer review.

## Actual compiled mathematical boundary

ConnellyExpandedRegions defines the literal SAME MappingCylinder e region as original X union the attached product points with u ≤ -a(b). It proves closedness from continuous a and closed-embedding e, antitonicity in a, the original-X stage at a=0, the whole cylinder at a=-1, changed-fiber control, actual retraction-marker formulas, and compact closure of every stage difference when B is compact. Compactness of X or a global collar is not assumed.

Its actual graphPoint is the product point at height -a(b) for a(b) in [-1,0]. It belongs to the expanded region, is continuous for continuous a, equals original(e b) at zero, and equals product(b,1) at -1.

ConnellyAdjoinedRegions consumes the SAME already compiled local adjoinedCollar H. Its exact source preimage of the global expanded region is a(base) ≤ signed time. The local signed graph maps to the original global graphPoint, and a global graph point belongs to the local H range iff its original base belongs to K, using the original local-collar boundary law. No desired region-image or graph certificate is input.

These are the region/graph interfaces for the separate single-patch/finite-push producer. They do not construct that push, a global G, a global collar, rounding, relative exchange, global pi0, Whitney/DET, a proper product or the original theorem.

## Receipt numbering correction

The scope already contained ConnellyAdjoinedRegions-001 before this repair. The subagent's three launched local compiles actually produced 002 (failed), 003 (passed) and 004 (passed). It initially read the old001/002 failures as current, so it unnecessarily normalized whitespace and launched004 after003 had passed. The initial suspicion of a concurrent writer was retracted after diagnosing the numbering mistake. There was no external writer; root and the compact author confirmed no source writes/compiles here.

The exact003 source hash b7658278864a3e9fecded725ee306e282bfacffe8070fcc2fd1fc000cccc01d9 is reconstructed from current004 merely by reversing the recorded binder-whitespace normalization; reversing the prior application-space change also reproduces failed002 exactly. Thus003→004 is whitespace only. Both successful receipts bind the identical olean SHA256 9290ef738544c4e084ac0b6a357f4ccab70072a11e3aa2ee865b67366f3e9b8a. Current004, with source a5c25cce502cba941c99b7ec03a816e242933775b02222c157a7067914452cb1, is the FINAL source binding. No old source or receipt was overwritten or reverted. Audit-001 checked that same object; no second audit or dependency build was needed.

## Frozen evidence

source-manifest.json records current mathematical and audit source hashes. successful-receipts.json records the exact final006/004/Audit001 commands, source-before/source-after, logs and objects, plus the separately observed frozen environment hash. The transferred driver was used unchanged and did not record an environment hash at build start; this limitation is explicit rather than retroactively fabricated. Its environment was checked unchanged throughout Audit-001.

All failed and intermediate receipts remain in build. Objects and caches are excluded from the exact host list. No Git/index, Engine, other scope, dependency object or synced source was changed. Root owns independent acceptance and the commit.
