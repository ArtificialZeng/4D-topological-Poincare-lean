"""Lock exact root-accepted inputs without compiling or editing a proof."""
from pathlib import Path
import datetime, hashlib, json

W = Path(__file__).resolve().parent
ROOT = W.parents[3]
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
full = lambda p: Path(p) if Path(p).is_absolute() else ROOT/p
control, artifacts, bank, expected, packs = {}, {}, {}, {}, []
def read(p):
    control[str(p.relative_to(ROOT))] = sha(p)
    return json.loads(p.read_text())
def frozen(p):
    d=read(p)
    for n,h in d.get('files',d.get('artifacts',{})).items():
        q=Path(n) if Path(n).is_absolute() else p.parent/n
        if not q.is_file(): q=ROOT/n
        h=h['sha256'] if isinstance(h,dict) else h
        assert sha(q)==h,('frozen artifact',q)
        artifacts[str(q.relative_to(ROOT))]=h;bank[str(q.resolve())]=h
    return d
def hash_map(p):
    d=read(p)
    for n,h in d.items():bank[str(full(n).resolve())]=h
    return d

base=ROOT/'research/parallel_codex/edwards_kirby_periodization/integration-relative-foundations'
rec=read(base/'root-acceptance.json');assert rec['status']=='ROOT_ACCEPTED'
assert sha(base/'verification.json')==rec['verification_sha256']
assert sha(base/'promotion.json')==rec['promotion_sha256']
frozen(base/'FINAL_PROMOTION_FREEZE.json')
hash_map(base/'hashes-after-default.json')
native=read(base/'fresh-native-cache-reuse.json')
for m,d in native.items():
    s=full(d['source']).resolve();q=full(d['object']).resolve()
    assert str(s) in bank,m
    expected[m]=dict(source=str(s),source_sha256=bank[str(s)],object=str(q),
        object_sha256=d['sha256'],provenance=['ROOT_ACCEPTED canonical750 native'])

specs=[
 ('finite2',ROOT/'research/parallel_codex/edwards_kirby_finite_deformation/independent-review',
  'evidence/actual-loader.json','evidence/real-headers.json','evidence/cache-reuse.json'),
 ('image5',ROOT/'research/parallel_codex/compact_isotopy_image/independent-review',
  'evidence/actual-loader.json','evidence/real-headers.json','evidence/cache-reuse.json'),
 ('source9',ROOT/'research/terminal_codex_wave_20261018/proper_flow_review/resume-005',
  'evidence/math-loader-provenance.json','evidence/source-resolution.json','evidence/cache-provenance.json')]
for label,b,loader_name,source_name,cache_name in specs:
    rec=read(b/'root-acceptance.json');assert rec['status']=='ROOT_ACCEPTED'
    ff=next((b/n for n in ['FINAL_REVIEW_FREEZE.json','FINAL_FREEZE.json']
        if (b/n).is_file() and sha(b/n)==rec['final_freeze_sha256']),None)
    vp=next((b/n for n in ['verification.json','evidence/verification.json']
        if (b/n).is_file() and sha(b/n)==rec['verification_sha256']),None)
    assert ff and vp,(label,'receipt match')
    assert sha(b/'REPORT.md')==rec['report_sha256']
    before_count=len(artifacts);frozen(ff);read(vp)
    control[str((b/'REPORT.md').relative_to(ROOT))]=sha(b/'REPORT.md')
    for n in ['evidence/hashes-before.json','evidence/hashes-after.json','evidence/hashes-final.json']:
        if (b/n).is_file():hash_map(b/n)
    loads=read(b/loader_name);sources=read(b/source_name);cache=read(b/cache_name)
    for m,d in loads.items():
        sd=sources[m];s=full(sd if isinstance(sd,str) else sd['source']).resolve()
        c=cache.get(m,{})
        h=c.get('source_sha256') or (sd.get('sha256') if isinstance(sd,dict) else None) or bank.get(str(s))
        assert h,('accepted source hash unavailable',label,m)
        q=full(d if isinstance(d,str) else d.get('resolved_path',d.get('physical_object',d.get('selected_path')))).resolve()
        oh=(d.get('sha256') if isinstance(d,dict) else None) or c.get('sha256') or bank.get(str(q))
        assert oh,('accepted object hash unavailable',label,m)
        if m in expected:
            assert expected[m]['source_sha256']==h and expected[m]['object_sha256']==oh,('accepted overlap mismatch',label,m)
        # Prefer nonauthor peer objects when the module is owned by this pack.
        # Equal accepted native/research objects may legitimately have different paths.
        if m not in expected or '/research/' in str(q):
            prior=expected.get(m,{}).get('provenance',[])
            expected[m]=dict(source=str(s),source_sha256=h,object=str(q),object_sha256=oh,
                provenance=[*prior,'ROOT_ACCEPTED '+label])
        else:expected[m]['provenance'].append('ROOT_ACCEPTED '+label)
    packs.append(dict(label=label,root_receipt=str((b/'root-acceptance.json').relative_to(ROOT)),
        root_receipt_sha256=sha(b/'root-acceptance.json'),verification_sha256=sha(vp),
        final_freeze_sha256=sha(ff),frozen_artifacts_checked=len(artifacts)-before_count))

target014=ROOT/'research/terminal_codex_wave_20261018/parametric_compactification/resume-014'
assert sha(target014/'FINAL_FREEZE.json')=='268559c28b3fcf7f639a199d62f8031f0b3779fe839e6211400b837271e734f9'
frozen(target014/'FINAL_FREEZE.json')
for p in [ROOT/'research/parallel_codex/edwards_kirby_local_ambient_extension/SOURCE_FREEZE.json',
          target014/'SOURCE_FREEZE.json']:
    read(p)
sf=json.loads((W/'SOURCE_FREEZE.json').read_text())
for m,d in sf['sources'].items():assert sha(ROOT/d['source'])==d['sha256'],m
sf['status']='INDEPENDENT_THREE_TARGET_SOURCE_LOCKED_ACCEPTED_PREREQUISITES_READY'
sf['prerequisite_root_receipts_pending']=False
(W/'SOURCE_FREEZE.json').write_text(json.dumps(sf,indent=2)+'\n')
lock=dict(status='ALL_REQUIRED_ACCEPTED_INPUTS_LOCKED',recorded_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),
    accepted_packs=packs,control_files=control,frozen_artifacts=artifacts,
    accepted_artifact_hashes=bank,approved_modules=expected,
    target014_author_freeze_sha256=sha(target014/'FINAL_FREEZE.json'),
    reviewer_authored_targets=[],prior_prerequisite_authorship=['CompactIsotopyImage','older expanded-derived-chart producer'],
    no_current_target_author_object_approved=True)
(W/'INPUT_LOCK.json').write_text(json.dumps(lock,indent=2)+'\n')
print('READY',len(expected),'approved module records;',len(artifacts),'frozen artifacts checked',flush=True)
