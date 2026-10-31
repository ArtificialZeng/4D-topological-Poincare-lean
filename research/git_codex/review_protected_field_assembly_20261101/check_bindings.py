#!/usr/bin/env python3
"""Independent read-only source/evidence checks; writes only EVIDENCE.json here.

Does not invoke a foreign verifier, Lean, a rebuild, or Git mutation.
"""
import datetime
import hashlib
import json
import pathlib
import re
import subprocess

HERE = pathlib.Path(__file__).resolve().parent
REPO = HERE.parents[2]
PACKETS = {
    'actual_protected_boundary_normal_seed': ('7f5d50ca7d212caf41f154d310b67fc6cbc40bc4', 5, 58, 47370, 12, 1),
    'actual_original_normal_germ_foot_inputs': ('f2cf5e906cf832e86032ed746d0cd17eed09f0ba', 5, 14, 30455, 18, 1),
    'actual_relative_protected_normal_field': ('0bb5932a8f0d1d0be3e1c1afc53ffcdb1c4f1e54', 4, 8, 50019, 10, 2),
    'actual_same_g_protected_normal_field': ('2d2a2b17fc43499b8e575fff2ebd27127f017ab4', 6, 51, 65470, 44, 1),
}
def digest(p):
    return hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest()
def git(*args, cwd=REPO):
    return subprocess.check_output(['git', '-C', str(cwd), *args])
def load(p):
    return json.loads(pathlib.Path(p).read_text())
def require(test, context):
    if not test:
        raise AssertionError(context)
def first_object(env, module):
    frag = pathlib.Path(*module.split('.')).with_suffix('.olean')
    return next(pathlib.Path(d)/frag for d in env['LEAN_PATH'].split(':') if (pathlib.Path(d)/frag).exists())
def check_receipt(rp, source=None, env=None, require_current_env=False, final=False, legacy=False):
    j=load(rp)
    root=pathlib.Path(rp).parent.parent
    if source is not None:
        require(digest(source)==j['source_sha256']==j['source_sha256_after'], ('current source',str(rp)))
    require(digest(j['source_snapshot'])==j['source_snapshot_sha256']==j['source_sha256'], ('source snapshot',str(rp)))
    require(digest(j['log_path'])==j['log_sha256'], ('log',str(rp)))
    if not legacy or 'environment_snapshot' in j:
        require(digest(j['environment_snapshot'])==j['environment_sha256'], ('environment snapshot',str(rp)))
    if not legacy or 'wrapper_sha256' in j:
        require(digest(root/'environment/build.py')==j['wrapper_sha256'], ('wrapper',str(rp)))
    if require_current_env:
        require(digest(root/'environment/environment.json')==j['environment_sha256'],('current environment',str(rp)))
        if not legacy or 'environment_sha256_after' in j:
            require(j['environment_sha256']==j['environment_sha256_after'],('post environment',str(rp)))
    if final:
        require(j['exit_code']==j.get('raw_exit_code',0)==0 and not j.get('watchdog_reason') and not j['timed_out'], ('compiler exit/guard',str(rp)))
        require(legacy or ('raw_exit_code' in j and 'watchdog_reason' in j),('modern compiler fields',str(rp)))
        require(not re.search(r'warning:|error:|sorryAx|SELF_WATCHDOG',pathlib.Path(j['log_path']).read_text()), ('final diagnostics',str(rp)))
        require(digest(j['olean_path'])==j['olean_sha256'], ('output object',str(rp)))
        if env is not None:
            obj=first_object(env,j['module'])
            require(obj==pathlib.Path(j['olean_path']) and digest(obj)==j['olean_sha256'],('effective first object',str(rp),str(obj)))
    return j

results=[]
for name,(proof,nmods,owned,closure,nsup,nraw) in PACKETS.items():
    root=HERE.parent/name
    v=load(root/'VERIFICATION.json')
    env=load(root/'environment/environment.json')
    final_rows=v.get('final_modules',v.get('accepted'))
    require(len(final_rows)==nmods, ('module count',name))
    tracked=git('ls-tree','-r','--name-only',proof,'--',str(root.relative_to(REPO))).decode().splitlines()
    gitrows=[]
    for rel in tracked:
        data=git('show',proof+':'+rel)
        require((REPO/rel).read_bytes()==data,('proof Git current bytes',proof,rel))
        gitrows.append({'path':rel,'sha256':hashlib.sha256(data).hexdigest()})
    raw=v.get('raw_freeze',v.get('raw_freeze_commit'))
    target=next(p for p in (root/'source').glob('*Target.lean'))
    require(git('show',raw+':'+str(target.relative_to(REPO)))==target.read_bytes(),('raw Git bytes',name))
    bound=[]
    for row in final_rows:
        module=row['module'];src=root/'source'/(module+'.lean');rp=pathlib.Path(row['receipt'])
        j=check_receipt(rp,src,env,True,True)
        require(digest(src)==row['source_sha256'],('verification source',module))
        require(digest(j['olean_path'])==row.get('object_sha256'),('verification object',module))
        require(digest(j['log_path'])==row['log_sha256'],('verification log',module))
        if 'receipt_sha256' in row:require(digest(rp)==row['receipt_sha256'],('verification receipt',module))
        bound.append({'module':module,'source':str(src),'source_sha256':digest(src),'receipt':str(rp),'receipt_sha256':digest(rp),
                      'source_snapshot':j['source_snapshot'],'log':j['log_path'],'log_sha256':digest(j['log_path']),
                      'effective_first_object':str(first_object(env,module)),'object_sha256':digest(j['olean_path']),
                      'environment_sha256':j['environment_sha256'],'wrapper_sha256':j['wrapper_sha256'],
                      'exit_code':j['exit_code'],'warnings':0,'peak_rss_bytes':j['peak_rss_bytes']})
    audit=next(r for r in bound if r['module'].startswith('Audit'))
    log=pathlib.Path(audit['log']).read_text()
    gate=re.search(r'ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+)',log)
    require(gate is not None,('audit summary',name))
    require((int(gate[1]),int(gate[2]),int(gate[4]))==(owned,0,closure),('audit counts',name))
    uses=re.findall(r'^USES (.+)$',log,re.M)
    supplied=re.findall(r'^SUPPLIED (.+)$',log,re.M)
    require(len(uses)==len(set(uses))==nsup and len(supplied)==nraw,('suppliers/raw count',name))
    require('STD3 #[propext, Classical.choice, Quot.sound]' in log,('standard axioms summary',name))
    attempts=[]
    for rp in sorted((root/'build').glob('*.json')):
        j=check_receipt(rp)
        attempts.append({'receipt':str(rp),'receipt_sha256':digest(rp),'exit_code':j['exit_code'],
                         'guard':j['watchdog_reason'],'snapshot_sha256':j['source_snapshot_sha256'],'log_sha256':j['log_sha256']})
    require(env['watchdog']['timeout_seconds']==240 and env['watchdog']['rss_limit_bytes']==8589934592,('finite guards',name))
    for row in final_rows:
        j=load(row['receipt']);require('-DmaxHeartbeats=8000000' in j['command'],('heartbeats',name))
        require(j['peak_rss_bytes']<=8589934592,('peak rss',row['module']))
    parentp=root/'environment/parent_environment.json'
    if parentp.exists():
        parent=load(parentp)
        require(parent['watchdog']==env['watchdog'] and parent['explicit_module_aliases']==env['explicit_module_aliases'],('inherited guards/aliases',name))
        extras=env.get('explicit_assembly_providers',[])
        if name!='actual_relative_protected_normal_field':
            require(env['LEAN_PATH'].split(':')==[str(root/'objects')]+extras+parent['LEAN_PATH'].split(':'),('exact parent inventory',name))
        if extras:
            added=[]
            for prefix in extras:
                for obj in pathlib.Path(prefix).rglob('*.olean'):
                    frag=obj.relative_to(prefix)
                    require(not any((pathlib.Path(p)/frag).exists() for p in parent['LEAN_PATH'].split(':')),('new prefix shadow',str(obj)))
                    added.append(str(frag))
            require(len(added)==len(set(added)),('new duplicate module',name))
    providers=[]
    prows=v.get('selected_provider_pins',[])
    for p in [root/'environment/explicit_providers.json',root/'environment/mathlib_selected_providers.json',root/'environment/official_prebuilt.json']:
        if p.exists():
            rows=load(p);prows+=rows if isinstance(rows,list) else [rows]
    for row in prows:
        module=row['module'];src=pathlib.Path(row.get('source',row.get('current_source')))
        obj=pathlib.Path(row.get('first_object',row.get('effective_object')))
        require(digest(src)==row['source_sha256'] and digest(obj)==row['object_sha256'],('provider metadata bytes',name,module))
        require(first_object(env,module)==obj,('provider first resolution',name,module))
        out={'module':module,'source':str(src),'source_sha256':digest(src),'effective_first_object':str(obj),'object_sha256':digest(obj)}
        if row.get('receipt'):
            rp=pathlib.Path(row['receipt'])
            legacy=(module=='GlobalPlumbingTarget' and rp.name=='GlobalPlumbingTarget-002.json')
            historical_env=(module=='FinitePlumbingRoomsTarget' and rp.name=='FinitePlumbingRoomsTarget-002.json')
            j=check_receipt(rp,src,env,not historical_env,True,legacy)
            if row.get('receipt_sha256'):require(digest(rp)==row['receipt_sha256'],('provider receipt bytes',name,module))
            out.update(receipt=str(rp),receipt_sha256=digest(rp),source_snapshot=j['source_snapshot'],log=j['log_path'],
                       log_sha256=digest(j['log_path']),environment_sha256=j['environment_sha256'],wrapper_sha256=j.get('wrapper_sha256'))
            if legacy:
                out['legacy_receipt_absent_fields']=[k for k in ['environment_snapshot','environment_sha256_after','wrapper_sha256','raw_exit_code','watchdog_reason'] if k not in j]
            if historical_env:
                old=load(j['environment_snapshot']);current=load(rp.parent.parent/'environment/environment.json')
                oldpaths=old['LEAN_PATH'].split(':');newpaths=current['LEAN_PATH'].split(':')
                require(newpaths[:len(oldpaths)]==oldpaths,('historical env precedence changed',module))
                require(current['watchdog']==old['watchdog'],('historical env guard changed',module))
                out['current_environment_sha256']=digest(rp.parent.parent/'environment/environment.json')
                out['historical_environment_only']=True
                out['current_environment_lower_precedence_appended_paths']=newpaths[len(oldpaths):]
        pin=row.get('actual_proof_git_commit',row.get('git_pin'))
        if pin:
            src_repo=next(a for a in src.parents if (a/'.git').exists())
            require(git('show',pin+':'+str(src.relative_to(src_repo)),cwd=src_repo)==src.read_bytes(),('provider Git bytes',module))
            out['git_pin']=pin
        providers.append(out)
    results.append({'scope':name,'proof_git_commit':proof,'frozen_raw_git_commit':raw,'all_git_tracked_bytes_match':True,
                    'git_tracked_files':gitrows,'final_modules':bound,'audit':{'owned':owned,'private':0,'generated':int(gate[3]),
                    'actual_closure':closure,'suppliers':uses,'exact_suppliers':supplied,'standard_axioms':['propext','Classical.choice','Quot.sound']},
                    'historical_attempts':attempts,'selected_providers':providers,'foreign_verification_sha256':digest(root/'VERIFICATION.json'),
                    'guard':env['watchdog'],'raw_bytes_match':True})

assembly_env=load(HERE.parent/'actual_same_g_protected_normal_field/environment/environment.json')
resolution={}
for m in ['RelativeNormalTarget','RelativeNormalConsumer','RelativeNormalMain','NativeInteriorCharts']:
    frag=m+'.olean';matches=[str(pathlib.Path(d)/frag) for d in assembly_env['LEAN_PATH'].split(':') if (pathlib.Path(d)/frag).exists()]
    resolution[m]={'first':matches[0] if matches else None,'all':matches}
require('actual_relative_finite_normal_regularization' in resolution['RelativeNormalTarget']['first'], 'Wrong RelativeNormalTarget provider')
require('actual_relative_finite_normal_regularization' in resolution['RelativeNormalConsumer']['first'], 'Wrong RelativeNormalConsumer provider')
report={'status':'PASS_READ_ONLY_EXACT_BYTE_BINDINGS','checked_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),
        'script':str(HERE/'check_bindings.py'),'script_sha256':digest(HERE/'check_bindings.py'),
        'packets':results,'final_module_count':sum(len(r['final_modules']) for r in results),
        'owned_total':sum(r['audit']['owned'] for r in results),'exact_raw_total':sum(len(r['audit']['exact_suppliers']) for r in results),
        'relative_normal_and_legacy_first_resolution':resolution,'foreign_verifiers_executed':False,
        'lean_invoked_by_reviewer':False,'whole_library_rebuild':False,
        'scope':'Checks source, exact proof/raw Git bytes, receipts/snapshots/logs/effective first objects/environments/wrappers and recorded selected providers. Reuses existing successful official Lean complete closure gates; does not independently reconstruct the full library.'}
(HERE/'EVIDENCE.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:report[k] for k in ['status','final_module_count','owned_total','exact_raw_total']},indent=2))
