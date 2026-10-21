# CL-NATIVE-OTHERARM-ROBUST-ESCAPE

Status: OPEN_PROOF; exact target module typechecked with official Lean 4.35.0. No target theorem is proved by this packet.

Exclusive author scope: /Users/zeng/Lean4D-worktrees/claude/research/git_claude/native_otherarm_escape

Prove source/NativeOtherArmEscape.lean, importing NativeOtherArmEscapeTarget. Do not edit any frozen dependency or the target definitions. Terminal theorems:

- nativeOtherArmIndexAlignmentTarget_holds : NativeOtherArmEscapeTargets.nativeOtherArmIndexAlignmentTarget
- nativeOtherArmFiniteEscapeTarget_holds : NativeOtherArmEscapeTargets.nativeOtherArmFiniteEscapeTarget
- nativeOtherArmRobustEscapeTarget_holds : NativeOtherArmEscapeTargets.nativeOtherArmRobustEscapeTarget

The third is the principal difficult producer. Read the actual target definitions for all exact binders. They use ONLY original D/F/hg/hε/hgood/hchart/gap and the SAME CanonicalBufferCone C. No nonbasin/exit/index-equality/closed-flow-tube-basin/uniform-neighborhood certificate is an input. The other point is at the ORIGINAL epsilon and index C.arm_index+1; C's stored entry is at nu=upperEps, so identify the indices rather than silently changing C.

## Existing suppliers, and exact missing work

F.nativeGoodPairAt ε p q hp hq is k_p=0 and an index-one q-chart plus i:Fin 2 with arm ε i IN indexZeroBasin and arm ε (i+1) NOT IN that SAME basin. CanonicalBufferCone stores its selected arm at nu with genuine entry into the original p model ball, not the second-arm nonbasin statement.

1. Establish positive nu<epsilon from C.nu_eq and the original chart radius inequality. C.data.entry gives selected nu-arm basin membership. Use compiled F.exists_native_flow_armPt_eq and F.flow_mem_indexZeroBasin_iff to move this statement to the original epsilon arm, with the SAME index. Compare with hgood's two-arm witness and Fin 2 cases. Produce the exact iff in CP0 and hence the opposite arm's nonbasin fact.

2. REUSE compiled F.leftSphere_terminal. Its literal F.bottom is already {x | ∃ T, 0≤T ∧ g(F.flow T x)<a}; do not rebuild a boundary-crossing argument. Apply it to the actual other q-arm in leftModelSphere ε. With crit={p,q}, a captured alternative different from q is p, and F.nativeCaptured_index_zero_eq_basin excludes it. This produces the exact strict finite exit. F.f_flow_antitone supplies monotonicity.

3. Prove the actual closed p-model ball belongs to indexZeroBasin for index-zero p. This is a geometric lemma to prove, not an input: boundary-radius points enter the open p-model ball under a short positive actual model-flow time; the interior is immediate. Then nonbasin and genuine flow invariance exclude the entire closed p ball along the other trajectory. Do not claim the openness of avoidance of an OPEN p ball proves robust avoidance; use the actual CLOSED p ball and prove its closedness (compact chart-ball image plus Hausdorff).

4. With the finite T2 from CP1, joint actual flow continuity and compact Icc(0,T2) give a neighborhood N of z_other whose whole segment avoids that closed p ball, and whose endpoint has g<a. Use the concrete opposite q sheet, not a supplied desired neighborhood certificate. One convenient sheet is
   sheetNeg(v) = (sqrt(2ε+‖v‖²)/sqrt(2ε)) • armPt(chartq,hkq,ε,C.arm_index+1) + recombine hk 0 v.
   At v=0 this is precisely the other arm. Establish its continuity near zero on the actual chart source, normal-form identity, and uniqueness for nf=gq−ε and C.sigma*uq<0. A small v ball maps into N.
   Choose rho1>0 with rho1²≤ε. From nf and 4(neg²*pos²)≤rho1⁴ obtain pos²≤rho1²/8 and hence ‖posPart y‖<the chosen radius. Return the literal CP2 rho1,T2 and its universal coordinate statement. This is the same compact-segment mechanism as reference CancelGoodExists exists_rho1, with the p-support portion made independent of any missing middle-tube basin fact.

## Scope and non-overlap

Reference: /Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry/DifferentialGeometry/Topology/Morse/Cancellation/Flow/CancelGoodExists.lean:136–227. In particular exists_T₂ and exists_ρ₁ depend on closedFlowTube⊆basin in the boundaryless reference. That fact is NOT currently a consequence stored in arbitrary C, and is NOT an allowed hidden input here.

DS173 NativeArmFlowComparison and NativeArmAvoidsOfTube are two-field comparison/thick-tube avoidance providers; they do not already supply this exact same-C second-arm robust escape. DS192 owns the SELECTED sheet r1 neighborhood. Do not duplicate or edit DS192. Your opposite-sheet proof is disjoint.

This target supplies the original p-support avoidance and finite escape needed by later Good.harm. The entire perturbationSupportRegion avoidance additionally needs the REAL selected-sheet/closed-middle-tube basin producer and q-support height separation; do not claim full Good or silently assume that missing producer. No cancellation/DET/product/CH standardness claim.

## Compilation and freeze

Inherited environment/environment.json is from frozen native_cancel_zeta_lower_bound, including DS191 actual carrier objects. Existing old objects only; no dependency rebuild. Run:
python3 environment/build.py NativeOtherArmEscape

Retain every attempt/source snapshot/log/receipt. After main passes, run ONE all-new-owned/private/generated std3 + safety + exact-target audit. Allowed axioms are propext, Classical.choice, Quot.sound only; no sorry/customaxiom/unsafe/partial/implementedBy. Add exact raw target examples. Freeze all selected own files with hashes and READY; report each actual theorem and exact remaining scope. Independent review PENDING; human expert NOT_REVIEWED; original target NOT_COMPLETE.

No Git, shared Engine/state, UI, new model, foreign math edits, or old-bank rebuild. Root handles actual dispatch and commits. The task is mathematical proof, not another spec or review.
