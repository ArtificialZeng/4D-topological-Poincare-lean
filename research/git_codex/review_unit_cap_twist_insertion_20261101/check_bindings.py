#!/usr/bin/env python3
"""Bounded independent read-only checks of the five assigned packets.
No Lean, foreign verifier, library census, Git mutation or foreign write.
"""
import datetime,hashlib,json,pathlib,re,subprocess
HERE=pathlib.Path(__file__).resolve().parent
REPO=HERE.parents[2]
TASK=pathlib.Path('/Users/zeng/Lean4D-worktrees/integration/coord/lead/tasks/CX-REVIEW-UNIT-CAP-INSERTION-20261101/task.json')
EXPECTED=[(30,103165,58,4,2),(74,34621,10,3,0),(93,31987,55,1,0),(111,37265,32,1,0),(44,15294,14,2,0)]
def sha(p):return hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest()
def load(p):return json.loads(pathlib.Path(p).read_text())
def check(ok,what):
    if not ok:raise AssertionError(what)
def gitblob(pin,src):
    repo=next(a for a in src.parents if (a/'.git').exists())
    data=subprocess.check_output(['git','-C',str(repo),'show',pin+':'+str(src.relative_to(repo))])
    check(data==src.read_bytes(),('Git bytes',pin,str(src)))
def first(env,m):
    frag=m.replace('.','/')+'.olean'
    return next(pathlib.Path(p)/frag for p in env['LEAN_PATH'].split(':') if (pathlib.Path(p)/frag).exists())
def receipt(rp,src=None,env=None,owned=False):
    j=load(rp);root=pathlib.Path(rp).parent.parent
    check(sha(j['source_snapshot'])==j['source_snapshot_sha256']==j['source_sha256'],('snapshot',str(rp)))
    check(sha(j['log_path'])==j['log_sha256'],('log',str(rp)))
    if src is not None:check(sha(src)==j['source_sha256']==j['source_sha256_after'],('current source',str(rp)))
    if j.get('environment_snapshot'):
        check(sha(j['environment_snapshot'])==j['environment_sha256'],('archived env',str(rp)))
    else:
        check(j['module']=='RealizedCutTarget' and not owned,('missing archived env',str(rp)))
        check(sha(j['environment'])==j['environment_sha256'],('legacy current env',str(rp)))
    if 'wrapper_sha256' in j:check(sha(root/'environment/build.py')==j['wrapper_sha256'],('wrapper',str(rp)))
    else:check(j['module']=='RealizedCutTarget' and not owned,('missing wrapper',str(rp)))
    if env is not None:
        check(j['exit_code']==0 and not j.get('timed_out') and not j.get('watchdog_reason'),('exit/guard',str(rp)))
        check(sha(j['olean_path'])==j['olean_sha256']==sha(first(env,j['module'])),('first object',str(rp)))
        log=pathlib.Path(j['log_path']).read_text();check(not re.search('error:|sorryAx',log),('provider diagnostics',str(rp)))
        warnings=len(re.findall(r'(?m)^.*\.lean:\d+:\d+: warning:',log))
        if owned:check(warnings==0,('owned final warning',str(rp)))
        if owned:
            check(sha(root/'environment/environment.json')==j['environment_sha256']==j['environment_sha256_after'],('current/post env',str(rp)))
            check(first(env,j['module'])==pathlib.Path(j['olean_path']),('owned object path',str(rp)))
            check(j['raw_exit_code']==0 and '-DmaxHeartbeats=8000000' in j['command'],('official command',str(rp)))
        return j,warnings
    return j,None

rows=[]
for item,expected in zip(load(TASK)['scope_pins'],EXPECTED):
    scope=item['scope'];root=HERE.parent/scope;v=load(root/'VERIFICATION.json');env=load(root/'environment/environment.json')
    owned=[]
    check(len(v['accepted'])==item['final_modules'],('final count',scope))
    for row in v['accepted']:
        src=pathlib.Path(row['source']);gitblob(item['proof_commit'],src)
        rp=pathlib.Path(row['receipt']);j,w=receipt(rp,src,env,True)
        check(sha(rp)==row['receipt_sha256'] and sha(src)==row['source_sha256'],('metadata source/receipt',scope,row['module']))
        check(sha(j['log_path'])==row['log_sha256'] and sha(j['olean_path'])==row['object_sha256'],('metadata log/object',scope,row['module']))
        owned.append({'module':row['module'],'source':str(src),'source_sha256':sha(src),'git_pin':item['proof_commit'],
                      'receipt':str(rp),'receipt_sha256':sha(rp),'snapshot':j['source_snapshot'],'log':j['log_path'],'log_sha256':j['log_sha256'],
                      'effective_first_object':str(first(env,row['module'])),'object_sha256':j['olean_sha256'],
                      'environment_sha256':j['environment_sha256'],'wrapper_sha256':j['wrapper_sha256'],'warnings':w})
    frozen=v.get('frozen')
    if not frozen:
        frozen=[{'module':next(p.stem for p in (root/'source').glob('*Target.lean')),'freeze':v['raw_freeze_commit']}]
    for f in frozen:gitblob(f['freeze'],root/'source'/(f['module']+'.lean'))
    audit=next(r for r in owned if r['module'].startswith('Audit'));log=pathlib.Path(audit['log']).read_text()
    g=re.search(r'ALL (\d+) private (\d+) generated (\d+) CLOSURE (\d+)',log)
    uses=re.findall(r'^USES (.+)$',log,re.M);raws=re.findall(r'^SUPPLIED (.+)$',log,re.M);lits=re.findall(r'^LITERAL (.+)$',log,re.M)
    check(g and (int(g[1]),int(g[4]),len(uses),len(raws),len(lits))==expected,('gate counts',scope))
    check(int(g[2])==0 and len(set(uses))==len(uses) and 'STD3 #[propext, Classical.choice, Quot.sound]' in log,('std3 summary',scope))
    gs=pathlib.Path(audit['source']).read_text()
    check('Unknown closure constant' in gs and 'throwError' in gs and 'vals.push ci.type' in gs or
          'Unknown closure constant' in gs and 'values.push ci.type' in gs,('hard proof/type closure',scope))
    for field in ['watchdog','explicit_module_aliases']:
        pp=root/'environment/parent_environment.json'
        if pp.exists():check(env[field]==load(pp)[field],('parent guard/aliases',scope,field))
    check(env['watchdog']['timeout_seconds']==240 and env['watchdog']['rss_limit_bytes']==8589934592,('finite limits',scope))
    attempts=[]
    for rp in sorted((root/'build').glob('*.json')):
        j,_=receipt(rp)
        attempts.append({'receipt':str(rp),'sha256':sha(rp),'source_snapshot_sha256':j['source_snapshot_sha256'],'log_sha256':j['log_sha256'],
                         'exit_code':j['exit_code'],'watchdog_reason':j.get('watchdog_reason')})
    providers=[]
    for key in ['explicit_source_bound_providers','selected_providers','selected_provider_pins','actual_source_bound_providers','official_library_pins']:
        for p in v.get(key,[]):
            src=pathlib.Path(p['source']);obj=pathlib.Path(p.get('first_object',p.get('effective_object',p.get('object'))))
            check(sha(src)==p['source_sha256'] and sha(obj)==p['object_sha256'] and first(env,p['module'])==obj,('selected provider',scope,p['module']))
            out={'module':p['module'],'source':str(src),'source_sha256':sha(src),'effective_first_object':str(obj),'object_sha256':sha(obj)}
            if p.get('receipt'):
                rp=pathlib.Path(p['receipt']);j,w=receipt(rp,src,env)
                check(sha(rp)==p['receipt_sha256'],('provider receipt metadata',scope,p['module']))
                expected_w=p.get('warnings',p.get('historical_warning_count',w));check(w==expected_w,('provider warnings',scope,p['module']))
                out.update(receipt=str(rp),receipt_sha256=sha(rp),snapshot=j['source_snapshot'],log=j['log_path'],log_sha256=j['log_sha256'],warnings=w,
                           environment_sha256=j['environment_sha256'],wrapper_sha256=j.get('wrapper_sha256'),
                           absent_modern_fields=[k for k in ['environment_snapshot','wrapper_sha256','raw_exit_code','watchdog_reason'] if k not in j])
            else:out['boundary']=p.get('boundary',p.get('limitation','Existing source/object prebuild; no new compiler receipt claimed'))
            pin=p.get('actual_source_git_commit',p.get('git_commit'))
            if pin:gitblob(pin,src);out['git_pin']=pin
            providers.append(out)
    extra=[]
    for p in v.get('inherited_cached_library_providers',[]):
        obj=pathlib.Path(p['effective_object']);src=pathlib.Path(p['current_source_inspected'])
        check(first(env,p['module'])==obj and sha(obj)==p['object_sha256'] and sha(src)==p['current_source_sha256'],('inherited cache',p['module']))
        check(sha(p['archived_manifest'])==p['archived_manifest_sha256'],('cache manifest',p['module']))
        extra.append(p)
    aliases=v.get('explicit_alias_pins',[])+([v['preserved_legacy_alias']] if v.get('preserved_legacy_alias') else [])
    for p in aliases:
        obj=pathlib.Path(p.get('first_object',p.get('effective_object')))
        check(first(env,p['module'])==obj and sha(obj)==p['object_sha256'],('legacy alias',p['module']))
        if p.get('source'):check(sha(p['source'])==p['source_sha256'],('alias source',p['module']))
    rows.append({'scope':scope,'proof_git_commit':item['proof_commit'],'final_modules':owned,'frozen_sources':frozen,
                 'gate':{'owned':int(g[1]),'private':int(g[2]),'generated':int(g[3]),'closure':int(g[4]),'suppliers':uses,'exact_targets':raws,'literal_consumers':lits},
                 'attempts':attempts,'providers':providers,'inherited_cache_boundary':extra,'aliases':aliases,
                 'environment_sha256':sha(root/'environment/environment.json'),'foreign_verification_sha256':sha(root/'VERIFICATION.json'),'guards':env['watchdog']})

# Independent complete old-ledger comparison: only the added callback and names differ.
base=HERE.parent
old=(base/'actual_original_global_push_off/source/OriginalGlobalPushOffTarget.lean').read_text()
new=(base/'actual_original_protected_field_euler/source/OriginalProtectedFieldTarget.lean').read_text()
def block(s,a,b):return s[s.index(a):s.index(b)]
on=block(old,'def NormalizedRealizedWithGlobalPushOff','\n/-- ENTIRE same-original ledger')
nn=block(new,'def NormalizedRealizedWithProtectedFieldEuler','\n/-- ENTIRE same-original ledger')
head,tail=nn.rsplit('      (∃ E : SameGGlobalPushOffData G\',',1)
oldtail='''
        ∀ delta ∈ ball (0 : ℂ) E.epsilon, ∀ u ∈ disk, G'.H (u,delta) ∈ U)
'''
check(tail.startswith('''
        (∀ delta ∈ ball (0 : ℂ) E.epsilon, ∀ u ∈ disk, G'.H (u,delta) ∈ U) ∧
'''), 'SAME original image callback')
restored=(head+"      (∃ E : SameGGlobalPushOffData G',"+oldtail).replace('NormalizedRealizedWithProtectedFieldEuler','NormalizedRealizedWithGlobalPushOff')
check(restored==on,'complete old normalization bytes')
orr=block(old,'def OriginalGlobalPushOffReady','\n/-- Exact original-only upgrade')
nrr=block(new,'def OriginalProtectedFieldEulerReady','\n/-- Exact original-only upgrade')
check(nrr.replace('OriginalProtectedFieldEulerReady','OriginalGlobalPushOffReady').replace('NormalizedRealizedWithProtectedFieldEuler','NormalizedRealizedWithGlobalPushOff')==orr,'complete old Ready bytes')
result={'status':'PASS_READ_ONLY_BINDINGS','at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'task':str(TASK),
        'checker_sha256':sha(HERE/'check_bindings.py'),'packets':rows,'final_modules':sum(len(r['final_modules']) for r in rows),
        'owned':sum(r['gate']['owned'] for r in rows),'generated':sum(r['gate']['generated'] for r in rows),
        'exact_targets':sum(len(r['gate']['exact_targets']) for r in rows),'literal_consumers':sum(len(r['gate']['literal_consumers']) for r in rows),
        'frozen_source_files':sum(len(r['frozen_sources']) for r in rows),'old_normalization_and_Ready_bytes_preserved':True,
        'reviewer_Lean_or_foreign_verifier_runs':False,'foreign_writes':False,'whole_library_census_or_rebuild':False}
(HERE/'EVIDENCE.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:result[k] for k in ['status','final_modules','owned','generated','exact_targets','literal_consumers','frozen_source_files']},indent=2))
