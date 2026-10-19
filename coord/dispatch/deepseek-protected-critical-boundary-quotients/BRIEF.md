# DS088 genuine prescribed-low-cut CRITICAL boundary quotient consumer

Write ONLY /Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/DS-088-protected-critical-boundary-quotients/. No other author source edits, Git/Engine/GUI/new-model calls, broad grep or predecessor rebuild. Root commits. Existing cumulative ledgers and daily cap retained. Prior DS087 is genuinely finished a7ff1288c9546bbbb719f6c87daf26d9099fea2a (regular gaps); do not reprove it.

## Actual consumer and new obligation

Finite 4D boundary Morse source assembly needs both CRITICAL original-end quotients with a prescribed old cut fixed. DS085124ca provides both quotient-to-upper maps for an independently selected ordinary crossing but no prescribed-d protection. Codex exists_protected_common_crossing supplies the actual protected crossing C on the SAME original all-strata source. This task connects that REAL output to both actual 4D quotients, arbitrary-point/lower/cell values, and forward/inverse fixing of every old original boundary point. Do not call old DS081 producer to choose a different A. Do not add C/desired maps as FINAL producer inputs.

## Read ONLY these exact relevant files

1. Codex a378ebaa546aacfb8d269d3759738d4868db1634: /Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_protected_finite_critical_attachments/ProtectedCommonCrossing.lean (70lines). Actual original-F producer exists_protected_common_crossing returns C,hbound,hfix,hinverse.
2. Codex e3b61b69e07261c7f4657417fea35a66a0fe700c: /Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_finite_common_critical_attachments/CommonCrossingProducer.lean (~70lines) for CommonCrossing fields.
3. DS081 d30747b0a6ddd843ef820221bf7f6e24a464273e: ../DS-081-original-adjunction-end-restrictions/OriginalAdjunctionEndRestrictions.lean generic originalBottomTraceHomeomorph, originalTopTraceHomeomorph and originalBottomSublevelHomeomorph/Top plus _apply. These generic constructions DO NOT choose A; reuse them on C.scales/C.homeo.
4. DS08394c9ea1ecedfd3005b3c1df1c6712c359a537861 BottomCompositeValues.lean and DS084b29d2409ccbcf312ddab8ea5d7a43b18d711f358 TopBoundaryQuotient.lean ONLY the existing bottomBoundaryAdjunctionHomeomorph_lower/cell and top mirror. Quotient constructors from these imports are already actual, no new Sigma topology or quotient proof.

All objects and TRANSITIVE environments were merged into the preseeded environment. Root ImportSmoke.lean is a no-new-declaration import preflight with saved actual receipt. Do not delete it or edit its successful source. No missing-slab path search.

## Exact context and constructions

Suggested module ProtectedCriticalBoundaryQuotients; namespace Poincare4D.ProtectedCriticalBoundaryQuotients. Imports ProtectedCommonCrossing, BottomCompositeValues, TopBoundaryQuotient, OriginalAdjunctionEndRestrictions. Standard P:Type original Euclidean4 charted/smooth/T2, U:Opens P, g native capped W, original f0/f1 and JointFamily F for u,v,N. Open original namespaces as in the exact source. Use local actual native boundary instances, never WholeWBoundaryless.

For an INTERMEDIATE already produced C:CommonCrossing F c eta, let A=C.scales. Its actual homeo is C.homeo:A.cut.adjunction homeomorphic SublevelSpace g(c+A.b/4). Its ends z is EXACT originalBottomTrace A z and originalTopTrace A z (the predicates are definitionally the literal original lower-or-whole-cell formulas, not extra inputs).

Define the true trace maps with
 eB := (originalBottomTraceHomeomorph A C.homeo (fun z => (C.ends z).1)).trans (originalBottomSublevelHomeomorph A hbottom).symm
 and top mirror eT using .2.
Let QB := bottomBoundaryAdjunctionHomeomorph A hbottom hg.continuous, QT top mirror.
Then EB:=QB.trans eB, ET:=QT.trans eT. Output types are exactly
 EB:bottomBoundaryAdjunction(T:=A.cut) hbottom homeomorphic {x:P//f0 x<=c+A.b/4}
 ET:topBoundaryAdjunction(T:=A.cut) htop homeomorphic {x:U//f1 x<=c+A.b/4}.
No two independent choices A, no new zero-time cells or boundary definitions, and U empty stays valid.

## Checkpoints

CP1: Build generic actual EB/ET from C with arbitrary-point physical values
 bottom U ((EB z).val) = (C.homeo ((QB z).val)).val,
 top U ((ET z).val) = (C.homeo ((QT z).val)).val,
 plus inverse versions for all original upper-sublevel points. Expose complete literal lower/cell specializations using DS083/084 already-proved FULL-composite formulas. Generic helper inputs C/hbottom/htop/hg are fine; the final producer constructs C internally.

Save/compile CP1+Audit+READY first. No giant uncompiled expansion at step40.

CP2: Consume hbound:d<=c-C.scales.b, hfix and hinverse returned by the original protected producer. On EVERY bottomBoundaryLower x with f0 x.val<=d, prove
 (EB (adjunctionLower (bottomBoundaryAttaching ... hbottom) x)).val=x.val
 and top mirror. Use arbitrary-point formula, existing QB_lower, hfix at the literal original bottom/top lower copy, and actual original end embedding injectivity. In proof terms for membership, explicitly `change g(bottom/top ... x.val)<=...` before rewriting baseline.

For EVERY actual upper point y with f0 y.val<=d, prove existence of hlow:f0 y.val<=c-C.scales.cut.delta (Lean field is Greek delta, actual source uses A.cut.δ), with
 EB.symm y = adjunctionLower ... <y.val,hlow>
 and top mirror. The inequality follows from hbound, C.scales.cut_eq, C.scales.positive; do not assume y already in lower subtype. You may prove inverse by EB.injectivity/true homeomorphism inverse laws and the forward fixing lemma. For differing lower/upper SUBTYPE types, compare .val, not ill-typed equality across fiber types. These are exactly the requested physical fixed-point statements.

CP3 FINAL: original inputs exactly F,hends,d,c,hdc:d<c,hc:c in allCriticalValues F,eta>0,hg,hsub,hbottom,htop. Invoke exists_protected_common_crossing F hends d c hdc hc eta heta hg hsub hbottom htop ONCE. Return that same C, hbound, both EB/ET and proved CP1/CP2 values/fixes. No caller-supplied C/desired trace map/field/flow/relative certificate. A structure packaging these explicit proved fields is acceptable. No infinite assembly/cancellation/Whitney/DET/product/Poincare claim.

## Verification and bounded execution

Current compiler official4.35.0. Helpers compile.py/make_audit.py (cached moduleNames) and finalize.py already work. Audit only your actual mathematical modules, all-private/generated-owned, standard three axioms, no custom axioms/unsafe/partial/implementedBy. ImportSmoke has no mathematical declarations but its saved successful receipt is included by finalize.

python3 compile.py ProtectedCriticalBoundaryQuotients
python3 make_audit.py ProtectedCriticalBoundaryQuotients
python3 compile.py Audit
python3 finalize.py --main ProtectedCriticalBoundaryQuotients --next-step 'honest exact completed CP status' --inherited a378ebaa546aacfb8d269d3759738d4868db1634 d30747b0a6ddd843ef820221bf7f6e24a464273e 94c9ea1ecedfd3005b3c1df1c6712c359a537861 b29d2409ccbcf312ddab8ea5d7a43b18d711f358

Checkpoint by step20-24. After step30, stop expanding; compile current source, Audit and fresh READY. Preserve failed receipts, but ensure newest current saved-source receipts pass zero warnings. After final READY do NOT append more Lean. Short REPORT then regenerate final manifest. Root handles next precise consumer. No repeated predecessor audits/whole-project census.
