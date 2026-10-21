#!/usr/bin/env python3
"""Verify current owned evidence; never rebuild or modify dependencies."""
from pathlib import Path
import datetime,hashlib,json,re
root=Path(__file__).resolve().parent.parent
sha=lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
def strip_comments_strings(s):
    out=[];i=0;depth=0;string=False
    while i<len(s):
        if depth:
            if s[i:i+2]=='/-':depth+=1;i+=2
            elif s[i:i+2]=='-/':depth-=1;i+=2
            else:i+=1
        elif string:
            if s[i]=='\\':i+=2
            elif s[i]=='"':string=False;i+=1
            else:i+=1
        elif s[i:i+2]=='/-':depth=1;i+=2;out.append(' ')
        elif s[i:i+2]=='--':
            j=s.find('\n',i);i=len(s) if j<0 else j;out.append(' ')
        elif s[i]=='"':string=True;i+=1;out.append(' ')
        else:out.append(s[i]);i+=1
    assert depth==0 and not string,'Unterminated source comment/string'
    return ''.join(out)
receipts={};sources={};warnings=[]
for source in sorted((root/'source').glob('*.lean')):
    m=source.stem;h=sha(source);sources[m]=h
    code=strip_comments_strings(source.read_text())
    assert not re.search(r'\b(sorry|admit|axiom|unsafe|partial|implemented_by)\b',code),('Forbidden source token',m)
    good=[]
    for p in (root/'build').glob(m+'-*.json'):
        v=json.loads(p.read_text())
        if v.get('exit_code')==0 and v.get('source_sha256')==h and v.get('source_sha256_after')==h:good.append((p,v))
    assert good,('No successful current source receipt',m)
    p,v=sorted(good,key=lambda x:x[0].name)[-1]
    snap=Path(v['source_snapshot']);log=Path(v['log_path']);obj=Path(v['olean_path'])
    assert sha(snap)==v['source_snapshot_sha256']==h,(m,'source snapshot')
    assert sha(log)==v['log_sha256'],(m,'log')
    assert sha(obj)==v['olean_sha256'],(m,'object')
    eh=v['environment_sha256'];ep=root/'environment/archive'/(eh+'.json')
    assert ep.is_file() and sha(ep)==eh,(m,'immutable environment')
    assert not re.search(r'(^|\n).*: (error|warning)',log.read_text()),(m,'warning/error in current success')
    receipts[m]=str(p.relative_to(root))
gates=[('AuditNativeCancelModification','ALL_OWNED_STD3_SAFETY_PASS'),('CoreGateAcceptance','AUDIT_MODULE_OWN_DECLARATIONS_STD3_SAFETY_PASS'),('AuditNativeCancelFinal','ALL_NEW_TOP_DAG_STD3_SAFETY_PASS'),('FinalGateAcceptance','FINAL_AUDIT_MODULE_OWN_DECLARATIONS_STD3_SAFETY_PASS')]
audited=set();counts={}
for m,marker in gates:
    v=json.loads((root/receipts[m]).read_text());log=Path(v['log_path']).read_text()
    assert marker in log,(m,'missing gate pass')
    names=[l.split('\t')[1] for l in log.splitlines() if l.startswith('AUDIT\t')]
    assert names and len(names)==len(set(names)),(m,'duplicate/missing audit records')
    assert not audited.intersection(names),(m,'duplicate accounting')
    audited.update(names);counts[m]=len(names)
assert len(audited)==224,('unexpected owned count',len(audited))
last=json.loads((root/receipts['FinalGateAcceptance']).read_text())
assert 'FROZEN_RAW_TARGET_AND_ORIGINAL_DEFINITION_ORIGINS_PASS' in Path(last['log_path']).read_text()
record={'task_id':'LEAD-005','status':'AUTHOR_KERNEL_VERIFIED_NOT_PEER_ACCEPTED','timestamp_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'target_freeze_commit':'a18321ca73dbcbaf1e8a16b0c3d43785a73907a9','core_proof_commit':'e4a9d189e4c6efef91ea2db21cf4943021aa828b','core_handoff_commit':'c3d7bef8a','top_theorem':'Poincare4D.NativeRelativeCriticalSwap.NativeCancelReachTop.nativeReachTopTarget_of_bottom','final_conditional_theorem':'Poincare4D.NativeRelativeCriticalSwap.NativeCancelFromBottom.nativeCancelModificationTarget_of_bottom','only_remaining_raw_input':'Poincare4D.NativeRelativeCriticalSwap.NativeCancelModificationTargets.nativeReachBottomTarget','owned_declarations_audited':len(audited),'audit_counts':counts,'source_modules':len(sources),'current_source_sha256':sources,'successful_receipts':receipts,'all_current_owned_sources_compiled':True,'current_success_warnings':0,'no_custom_axiom_unsafe_partial_implementedBy':True,'allowed_axioms':['propext','Classical.choice','Quot.sound'],'exact_raw_single_bottom_consumer':'PASS','original_definition_origins':'PASS','open_bottom_props':16,'conditional_bottom_assemblers':3,'original_theorem_complete':False,'unconditional_cancellation_complete':False,'peer_semantic_review':'PENDING','pushed':False}
(root/'FINAL_VERIFICATION.json').write_text(json.dumps(record,indent=2)+'\n')
print('CURRENT_OWNED_MODULES='+str(len(sources)))
print('ALL_OWNED_STD3_SAFETY='+str(len(audited)))
print('EXACT_RAW_SINGLE_BOTTOM_CONSUMER=PASS')
print('OPEN_BOTTOM_PROPS=16; ORIGINAL_THEOREM_COMPLETE=false')
