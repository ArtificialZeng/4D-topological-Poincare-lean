from pathlib import Path
import json,hashlib,re
r=Path(__file__).resolve().parent.parent
mods=['NativeCancelModificationTarget','NativeCancelInterpolation','NativeCancelTimeCalculus','NativeCancelCollars','NativeCancelDynamicsTools','NativeCancelCollarDynamics','NativeCancelCollarTransport','NativeCancelCollarExact','NativeCancelSmoothTransfer','NativeCancelGivenSmooth','NativeCancelModificationCore','AuditNativeCancelModification','CoreGateAcceptance']
receipts={}
for m in mods:
 good=[]
 for f in (r/'build').glob(m+'-*.json'):
  v=json.loads(f.read_text())
  if v.get('exit_code')==0 and v.get('source_sha256')==hashlib.sha256((r/'source'/(m+'.lean')).read_bytes()).hexdigest() and v.get('source_sha256')==v.get('source_sha256_after'):good.append(f)
 if not good: raise SystemExit('NO current success receipt '+m)
 receipts[m]=str(sorted(good)[-1].relative_to(r))
(r/'CORE_VERIFICATION.json').write_text(json.dumps({'task':'LEAD-005','stage':'CORE_AUTHOR_KERNEL_VERIFIED','frozen_targets_commit':'a18321ca73dbcbaf1e8a16b0c3d43785a73907a9','core':'Poincare4D.NativeRelativeCriticalSwap.NativeCancelModificationCore.nativeCancelModificationTarget_of_reach','explicit_remaining_inputs':['nativeReachBottomTarget','nativeReachTopTarget'],'all_owned_core_declarations':178,'audit_module_own_declarations_checked_separately':True,'allowed_axioms':['propext','Classical.choice','Quot.sound'],'no_boundaryless_instance':True,'same_given_flow_retained':True,'receipts':receipts,'original_theorem_complete':False,'peer_review':'PENDING'},indent=2)+'\n')
(r/'REPORT.md').write_text('''# LEAD-005 checkpoint

Raw target freeze: a18321ca73dbcbaf1e8a16b0c3d43785a73907a9.

## Core closed, conditional on the two exact raw reach Props

`NativeCancelModificationCore.nativeCancelModificationTarget_of_reach` proves `nativeCancelModificationTarget` from `nativeReachBottomTarget` and `nativeReachTopTarget`. The function lives on the original capped W, is smooth for fiveModel, is ModifiedWithin the original open height strip, has no critical values there, and satisfies the literal native MorseStrip.

The actual field and GIVEN Flow are preserved. Native C1 uniqueness transfers smoothness to that same Flow. Compact carrier and closed chart caps supply a positive common collar width internally. No Boundaryless instance, successful exit/stay/entry certificate, new axiom, sorry or replacement manifold is used.

178 owned Target/Core declarations, including private/generated declarations, pass std3/safety; the exact expanded raw consumer also passes. The audit module's own declarations are checked by CoreGateAcceptance. Actual receipts are in CORE_VERIFICATION.json. Failed compiler attempts and source snapshots are preserved.

## Pending work in this assigned packet

1. Compile the backward/top argument; reference reaches_top depends on reaches_bottom (CancelFlowBack:153).
2. Freeze/report the exact bottom leaf DAG, using the new LEAD-001/LEAD-004 suppliers rather than redoing them.

This is author-verified conditional function cancellation, not unconditional cancellation, geometric handle removal, DET, product, or the original Poincare theorem. Independent semantic review is pending.
''')
print('CORE_RECEIPTS_CONFIRMED',len(receipts))
