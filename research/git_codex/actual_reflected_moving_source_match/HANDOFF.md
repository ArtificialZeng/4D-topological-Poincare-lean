# CX-REFLECTED-MOVING-SOURCE-MATCH handoff

Proof commit: `981468f790abcf2abda244a3e490ffea6b92dac5`.
Author and committer: Codex proof engineer <codex@local.invalid>.
The proof commit contains exactly the 34 paths in HOST_COMMIT_FILES.txt. This separate handoff commit contains only this file.

## Consumer

Import `ReflectedMovingSourceMain`.
Namespace `Poincare4D.ActualReflectedMovingSourceMatch`.
Producer `reflectedMovingSourceMatchTarget_holds`; target `reflectedMovingSourceMatchTarget`; full expanded raw `actual_reflected_moving_source_match`.

Pass the SAME original cM.toOpenPartialHomeomorph, SAME real-fixing R, native Phi, original moving map f, native filling delta, and patched Fm. Inputs retain the producer's genuine open JM sharing, actual UM subset cM.target with native MapsTo Phi.target, and the existing local-band Fm plane formula on open Om containing movingZero. No successful full branch match or successful restricted domain is added.

The output b' is exactly cM.trans R.symm.toHomeomorph.toOpenPartialHomeomorph. It retains the full inverse b'.symm z = cM.symm (R z), identical source, target R inverse-image cM.target, and SAME JM shared equality. The reflected read domain R inverse-image UM is open, includes the closed real axis and has all source/native target memberships. The constructed V is open, contains all movingZero, lies in Om, and its real read lies in JM while its reflected sheet read lies in UM. Every real t,u with ((t),(u)) in V satisfies Phi(Fm((t),(u))) = f(b'.symm(t+u*I)). Conversion to Complex.mk t u is by Complex.ext and simp.

The final inverse cancellation is explicitly Phi.right_inv applied to actual native moving-point membership in Phi.target. The proof never infers an open clock from a closed one or invokes inverse identities outside a true target. The underlying OpenPartialHomeomorph API requires less source structure than the original PartialDiffeomorph, without choosing another chart.

## Validation and remaining original inputs

Frozen Target SHA256: `9154d2ecf0d25bec42e588d8a46ec50db7429a5ba9f7dd3ecd15237049a2625b`.
All five final modules passed official bounded Lean 4.35 compilation with exit 0 and zero warnings: Target001, Core002, Main001, Raw001, Audit001. Core001 succeeded with two unused-simp warnings, which remain recorded and were removed in Core002. Exact expanded raw proposition equals the frozen target text; target, producer, and raw types are definitionally equal. ALL 4 / private 0 / generated 1 and standard-three-axiom/safety checks passed. VERIFICATION.json records exact source/object receipts; SOURCE_PINS.json records five supplying/interface source pins.

These are author mechanical checks; independent semantic review remains pending. Root retains the actual original same-witness source-chart fields, R, and patched Fm, then supplies the native glued-band assembly. The generic NativeBoundaryData consumer can use V as its moving patch domain and JM as its shared interval. This packet alone does not claim complete BoundaryData, embedded Whitney disks, DET, or the final original theorem. No supplier was edited or rebuilt.
