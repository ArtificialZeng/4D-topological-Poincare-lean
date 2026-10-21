#!/usr/bin/env python3
"""Generate an honest source-bound full or partial handoff. Does not run an agent or Git."""
from pathlib import Path
import argparse,hashlib,json,re,datetime
root=Path(__file__).resolve().parent.parent; worktree=root.parents[2]
hashof=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def lean_code_only(text):
    out=[];i=0;depth=0
    while i<len(text):
        if depth:
            if text.startswith('/-',i):depth+=1;i+=2
            elif text.startswith('-/',i):depth-=1;i+=2
            else:i+=1
        elif text.startswith('/-',i):depth=1;out.append(' ');i+=2
        elif text.startswith('--',i):
            end=text.find('\n',i);i=len(text) if end<0 else end;out.append('\n')
        elif text[i]=='"':
            i+=1
            while i<len(text):
                if text[i]=='\\':i+=2
                elif text[i]=='"':i+=1;break
                else:i+=1
            out.append(' ')
        else:out.append(text[i]);i+=1
    return ''.join(out)
parser=argparse.ArgumentParser();parser.add_argument('--partial',action='store_true');args=parser.parse_args()
ready=root/('PARTIAL_FOR_ROOT.json' if args.partial else 'READY_FOR_COMMIT.json')
assert not ready.exists(), 'Preserve existing handoff; do not overwrite after finalization'
prep=json.loads((root/'ROOT_PREP_READY.json').read_text())
expected=prep['new_target_sha256']
frozen=json.loads((root/'environment/FROZEN_INPUTS.json').read_text())
for item in frozen['source_identities']+frozen.get('object_identities',[]):
    dependency=Path(item['path'])
    assert dependency.is_file() and hashof(dependency)==item['sha256'], 'Frozen dependency changed: '+str(dependency)
assert hashof(root/'source/NativeMiddleTubeBasinTarget.lean')==expected, 'Exact target changed'
assert (root/'REPORT.md').is_file(), 'Actual author REPORT.md required'
modules=['NativeMiddleTubeBasinTarget','NativeMiddleTubeBasin']+([] if args.partial else ['Audit'])
records=[]
for module in modules:
    source=root/'source'/(module+'.lean');assert source.is_file(), 'Missing actual source: '+module
    paths=sorted((root/'build').glob(module+'-*.json'));assert paths, 'Missing actual compile receipt: '+module
    path=paths[-1];rec=json.loads(path.read_text());assert rec['module']==module
    assert rec['exit_code']==0, 'Latest actual compile failed: '+module
    assert rec['source_sha256']==rec['source_sha256_after']==hashof(source), 'Receipt/source mismatch: '+module
    snapshot=Path(rec['source_snapshot']);log=Path(rec['log_path']);obj=Path(rec['olean_path'])
    for p in [snapshot,log,obj]:assert p.is_absolute() and p.is_relative_to(root), 'Foreign artifact: '+str(p)
    assert hashof(snapshot)==rec['source_snapshot_sha256']==hashof(source)
    assert hashof(log)==rec['log_sha256'] and hashof(obj)==rec['olean_sha256']
    env=Path(rec['environment']);assert env==root/'environment/environment.json'
    assert hashof(env)==rec['environment_sha256'], 'Environment changed after compile'
    assert not re.search(r'\b(sorry|admit|axiom|unsafe|partial|implemented_by)\b',lean_code_only(source.read_text())), 'Forbidden source declaration/token: '+module
    assert not re.search(r'(?im)^.*(?:error:|declaration uses .sorry.|BUILD_TIMEOUT)',log.read_text()), 'Compiler failure/warning: '+module
    records.append({'module':module,'receipt':str(path),'source':str(source),'source_sha256':hashof(source),'log':str(log),'olean':str(obj),'olean_sha256':hashof(obj)})
all_sources=set((root/'source').glob('*.lean'));allowed_sources={root/'source'/(x+'.lean') for x in modules}
assert all_sources==allowed_sources, 'Every .lean source must be included and actually compiled; preserve unused probes as .lean.txt'
if not args.partial:
    gate=(root/'build'/Path(records[-1]['receipt']).name).with_suffix('.log').read_text()
    assert 'DS193_ALL_OWNED_STD3_SAFETY_PASS' in gate
    assert 'DS193_EXACT_SHEET_INVERSE_AND_CLOSED_TUBE_BASIN_PROOF' in gate
    assert 'NativeMiddleTubeBasin' in gate and 'NativeMiddleTubeBasinTarget' in gate
    assert 'nativeMiddleTubeSheetInverseTarget_proof' in gate
    assert 'EXACT_EXAMPLE_STD3_SAFETY' in gate
    next_step='Use the raw-produced width ceiling when choosing deltaPrime, before FullCancelConsts; the closed original middle tube is then in the same p basin. Combine with actual other-arm escape later; this proves no Good or cancellation.'
    status='AUTHOR_ACTUAL_CLOSED_MIDDLE_TUBE_BASIN_COMPILED_OWNED_STD3_SAFETY_PASS'
else:
    assert 'UNPROVED' in (root/'REPORT.md').read_text(), 'Partial REPORT must identify exact UNPROVED target/clause'
    next_step='Root inspect real compiled partial lemma(s); the exact target is NOT established.'
    status='REAL_COMPILED_PARTIAL_FULL_TARGET_UNPROVED'
files=[p for p in root.rglob('*') if p.is_file() and not p.is_relative_to(root/'objects') and '__pycache__' not in p.parts]
files.append(ready)
data={'task':'DS-193-NATIVE-MIDDLE-TUBE-BASIN','status':status,'mathematical_author':'DeepSeek','full_target_proved':not args.partial,'human_expert':'NOT_REVIEWED','original_theorem':'NOT_COMPLETE','exact_target':'Poincare4D.NativeRelativeCriticalSwap.NativeMiddleTubeBasinTargets.nativeMiddleTubeBasinTarget','required_producer':'Poincare4D.NativeRelativeCriticalSwap.NativeMiddleTubeBasinTargets.nativeMiddleTubeBasinTarget_proof','explicit_T2_binder':True,'source_bound_compiles':records,'files':[str(p.relative_to(worktree)) for p in sorted(set(files))],'file_sha256':{str(p.relative_to(worktree)):hashof(p) for p in sorted(set(files)) if p!=ready},'next_step':next_step,'created_at':datetime.datetime.now(datetime.timezone.utc).isoformat()}
data.update({'actual_closed_middle_tube_basin_proved':not args.partial,'FullCancelConsts_or_Good_proved':False,'new_field_escape_proved':False,'cancellation_proved':False})
data['source_files']={str(Path(r['source']).relative_to(worktree)):r['source_sha256'] for r in records}
data['build']=json.loads(Path(next(r['receipt'] for r in records if r['module']=='NativeMiddleTubeBasin')).read_text())
if not args.partial:data['audit']=json.loads(Path(records[-1]['receipt']).read_text())
ready.write_text(json.dumps(data,indent=2)+'\n');print(str(ready))
