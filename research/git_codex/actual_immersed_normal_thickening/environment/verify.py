#!/usr/bin/env python3
"""Verify local compiled evidence, frozen target, suppliers and sealed predecessor."""
import datetime, hashlib, json, pathlib, re
root = pathlib.Path(__file__).resolve().parent.parent
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
freeze = json.loads((root/'environment/target-freeze.json').read_text())
assert sha(pathlib.Path(freeze['path'])) == freeze['sha256']
for name in ['atlas-target-freeze.json','original-target-freeze.json']:
    f = json.loads((root/'environment'/name).read_text())
    assert sha(pathlib.Path(f['path'])) == f['sha256'], name
tc=json.loads((root/'environment/toolchain.json').read_text())
assert tc['exit_code']==0 and 'version 4.35.0,' in tc['stdout']
assert sha(pathlib.Path(tc['command'][0]))==tc['lean_sha256']
receipts = []
for p in sorted((root/'build').glob('*.json')):
    r = json.loads(p.read_text())
    for name in ['source_snapshot','log_path','environment_snapshot']:
        key = {'source_snapshot':'source_snapshot_sha256','log_path':'log_sha256',
               'environment_snapshot':'environment_sha256'}[name]
        assert sha(pathlib.Path(r[name])) == r[key], (p,name)
    assert r['source_sha256'] == r['source_sha256_after'], p
    assert r['wrapper_sha256']==sha(root/'environment/build.py'), p
    assert r['command'][0]==tc['command'][0] and '-DautoImplicit=false' in r['command'], p
    config=json.loads(pathlib.Path(r['environment_snapshot']).read_text())
    assert config['watchdog']['timeout_seconds']==240, p
    assert config['watchdog']['rss_limit_bytes']==5*1024**3, p
    receipts.append((p,r))
for source in sorted((root/'source').glob('*.lean')):
    matches = [(p,r) for p,r in receipts if r['module']==source.stem and
               r['exit_code']==0 and r['source_sha256']==sha(source)]
    assert matches, source
    p,r = matches[-1]
    assert sha(pathlib.Path(r['olean_path']))==r['olean_sha256'], p
    text = source.read_text()
    assert not any(token in text for token in ['sorry','admit','Boundaryless']), source
for r in json.loads((root/'environment/reference-inputs.json').read_text()):
    for key in ['source','receipt','olean']:
        if key not in r: continue
        assert sha(pathlib.Path(r[key]))==r[key+'_sha256'], (r['module'],key)
        assert sha(pathlib.Path(r[key+'_snapshot']))==r[key+'_sha256']
pred=json.loads((root/'environment/predecessor-preservation.json').read_text())
manifest=pathlib.Path(pred['manifest'])
assert sha(manifest)==pred['manifest_sha256']
entries=json.loads(manifest.read_text())
for p,h in entries.items(): assert sha(manifest.parent/p)==h,p
sealed=root/'environment/sealed-ALL40'
oldmanifest=sealed/'MANIFEST.json'
oldentries=json.loads(oldmanifest.read_text())
assert sha(oldmanifest)=='6b1f38f4b070e0b6ad365fdf5d1e13c01a188792963480a53ce9e5766229959b'
for p,h in oldentries.items():
    assert sha(sealed/p)==h,p
    if p.startswith(('source/','objects/','build/')) or p.startswith('CP'):
        assert sha(root/p)==h,p
checkpoints={}
for p in root.glob('CP*.json'):
    cp=json.loads(p.read_text())
    assert cp['status']=='ACTUAL_COMPILED_STD3_SAFETY_PASS'
    for m,r in cp['records'].items():
        rp=pathlib.Path(r['receipt']);rr=json.loads(rp.read_text())
        assert sha(rp)==r['receipt_sha256']
        assert sha(root/'source'/(m+'.lean'))==r['source_sha256']
        assert sha(pathlib.Path(rr['olean_path']))==r['olean_sha256']
    checkpoints[p.stem]=cp['audited_declarations']
gate=json.loads((root/'build/AuditOriginalImmersedThickening-001.json').read_text())
assert gate['exit_code']==0
log=pathlib.Path(gate['log_path']).read_text()
modules=set(re.findall(r'^MODULE\t([^\t]+)\t\d+$',log,re.M))
owned={p.stem for p in (root/'source').glob('*.lean') if not p.stem.startswith('Audit')}
assert modules==owned,(modules ^ owned)
assert int(re.search(r'^COUNT\t(\d+)$',log,re.M)[1])==100
assert len(re.findall(r'^AUDIT\t',log,re.M))==100
assert 'GATE_CURRENT\tAuditOriginalImmersedThickening\t0' in log
assert 'STD3\t#[propext, Classical.choice, Quot.sound]' in log
for module in [p.stem for p in (root/'source').glob('Audit*.lean') if p.stem!='AuditOriginalImmersedThickening']:
    assert 'GATE_IMPORTED\t'+module+'\t0' in log,module
def target_body(file,name):
    s=(root/'source'/file).read_text().split('def '+name+' : Prop :=',1)[1]
    return re.split(r'\ndef |\n\nend ',s,1)[0].strip()
def consumer_body(file,name,rhs):
    s=(root/'source'/file).read_text()
    return re.search(r'theorem '+name+r'\s*:\s*([\s\S]*?)\s*:=\s*'+rhs,s)[1].strip()
literal=[]
for tfile,tname,cfile,cname,rhs in [
    ('ImmersedNormalThickeningTarget.lean','actualImmersedNormalThickeningTarget',
     'RawActualImmersedThickeningConsumer.lean','rawActualImmersedNormalThickeningConsumer',
     'actualImmersedNormalThickeningTarget_holds'),
    ('ImmersedNormalThickeningTarget.lean','normalThickeningZeroJetTarget',
     'RawNormalThickeningZeroJetConsumer.lean','rawNormalThickeningZeroJetConsumer',
     'normalThickeningZeroJetTarget_holds'),
    ('SubordinateNativeAtlasTarget.lean','subordinateNativeAtlasTarget',
     'AtlasAndWeightedConsumers.lean','rawSubordinateNativeAtlasConsumer',
     'subordinateNativeAtlasTarget_holds'),
    ('OriginalImmersedThickeningTarget.lean','originalImmersedNormalThickeningTarget',
     'RawOriginalImmersedThickeningConsumer.lean','rawOriginalImmersedNormalThickeningConsumer',
     'originalImmersedNormalThickeningTarget_holds')]:
    assert target_body(tfile,tname).split()==consumer_body(cfile,cname,rhs).split(),cname
    literal.append(cname)
def receipt(name): return json.loads((root/'build'/(name+'.json')).read_text())
for target,core in [('ImmersedNormalThickeningTarget-002','NormalBlockEquivalence-001'),
                    ('SubordinateNativeAtlasTarget-001','SubordinateNativeAtlasCore-001'),
                    ('OriginalImmersedThickeningTarget-001','OriginalImmersedThickeningCore-001')]:
    assert receipt(target)['exit_code']==0
    assert receipt(target)['finished_at']<receipt(core)['started_at'],(target,core)
result=dict(at=datetime.datetime.now(datetime.timezone.utc).isoformat(),
    status='VERIFIED_COMPILED_FULL_GENERIC_AND_ORIGINAL_AD_IMMERSED_THICKENING',
    receipts=len(receipts), failures=sum(r['exit_code']!=0 for _,r in receipts),
    watchdog_failures=sum(bool(r.get('watchdog_reason')) for _,r in receipts),
    predecessor_files_verified=len(entries), checkpoints=checkpoints,
    frozen_target_sha256=freeze['sha256'], sealed_ALL40_files_verified=len(oldentries),
    all_owned_modules=len(owned), all_owned_declarations=100,
    literal_expanded_consumers=literal,
    original_theorem_complete=False, global_injectivity_claimed=False,
    prescribed_boundary_framing_claimed=False)
(root/'VERIFICATION.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result,indent=2))
