"""Exact read-only baseline and peer/root gates for the three-source promotion."""
from pathlib import Path
from datetime import datetime, timezone
import hashlib, json, re
ROOT = Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182')
W = ROOT / 'research/parallel_codex/edwards_kirby_periodization'
FORMAL = ROOT / 'stable435/formal'
NATIVE = FORMAL / '.lake/build/lib/lean'
PREV = W / 'integration-original-local'
INTENDED = W / 'integration-alexander-compact'
EV = Path(__file__).resolve().parent
TOOL = ROOT / 'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'
PREFIX = 'Poincare4D.Freedman.Smoothing.OpenImmersion.EdwardsKirby.'
NAMES = ['ParametricAlexander', 'OriginalLocalExtensionAlexander', 'CompactLocalHomeomorph']
SOURCES = {name: ROOT / 'research/terminal_codex_wave_20261018/periodic_lift' / (name + '.lean') for name in NAMES[:2]}
SOURCES['CompactLocalHomeomorph'] = ROOT / 'research/parallel_codex/nearby_immersion_factorization/CompactLocalHomeomorph.lean'
EXPECTED = {
 'ParametricAlexander': 'cd485f16bbe5bf5763e0cbd95dd5f1d8a4a5013c382af51cc0d884edd6484e03',
 'OriginalLocalExtensionAlexander': '32255affa09925c6ac6769491ad752cab4b1b74e5b99d74e972ba232faa786b7',
 'CompactLocalHomeomorph': '3c25a86d565dc1c51a6ca408ba2d29caab2a2348ceba0780a123fe1a68a39fa0'}
MAP = {name: PREFIX + name for name in NAMES[:2] + ['OriginalLocalExtension']}
MAP['CompactLocalHomeomorph'] = 'Poincare4D.Freedman.Smoothing.OpenImmersion.CompactLocalHomeomorph'
ROOT_MODULES = [MAP['OriginalLocalExtensionAlexander'], MAP['CompactLocalHomeomorph']]
GATES = {name: W / 'alexander-independent/verification.json' for name in NAMES[:2]}
GATES['CompactLocalHomeomorph'] = ROOT / 'research/parallel_codex/nearby_immersion_factorization/independent/verification.json'
ROOT_GATES = {name: W / 'alexander-root-acceptance.json' for name in NAMES[:2]}
ROOT_GATES['CompactLocalHomeomorph'] = ROOT / 'research/parallel_codex/nearby_immersion_factorization/root-acceptance.json'
PEER_HASHES = {name: 'ccbeb7144aaf1d4fb6fa215441fb59f8747f8ea0875cae35b5bd3c253998cbe5' for name in NAMES[:2]}
PEER_HASHES['CompactLocalHomeomorph'] = '796bd41a367692e238241235f0579d3f7a5d31ed315c724ba6e2bbbad9715c0b'
PAT = re.compile(r'^(\s*(?:(?:public|private|meta)\s+)*import\s+)([\w.]+)(\s*)$', re.M)
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
load = lambda p: json.loads(Path(p).read_text())
def save(name, value):
 (EV / name).write_text(json.dumps(value, indent=2, ensure_ascii=False) + '\n')
def utc():
 return datetime.now(timezone.utc).isoformat()
def source_inventory():
 return {str(p.relative_to(ROOT)): sha(p) for p in sorted((FORMAL / 'Poincare4D').rglob('*.lean'))}
def family(p):
 return sorted({p, *p.parent.glob(p.name + '.*'), *p.parent.glob(p.stem + '.ir*'), *p.parent.glob(p.stem + '.ilean')})
def old_accepted():
 acceptance = load(PREV / 'root-acceptance.json')
 assert acceptance['pass'] and acceptance['canonical_modules'] == 742 and acceptance['canonical_compiled_declarations'] == 17413
 assert sha(PREV / 'verification.json') == acceptance['verification_sha256'] == '8abf554a57e4840adc93ae74d7ce93c7b2b17ae1349716fb82a40540c25dfb0d'
 assert load(PREV / 'verification.json')['pass']
 frozen = load(PREV / 'FINAL_PROMOTION_FREEZE.json')
 assert all(sha(PREV / p) == h for p, h in frozen['files'].items())
 src = load(PREV / 'old737-canonical-source-hashes.json')
 for row in load(PREV / 'promotion.json')['sources']:
  assert row['destination'] not in src
  src[row['destination']] = row['rewritten_sha256']
 assert len(src) == 742 and source_inventory() == src
 objects = load(PREV / 'old737-native-object-hashes.json')
 objects.update({p:h for p,h in load(PREV / 'default-native-new-object-hashes.json').items() if Path(p).is_relative_to(NATIVE / 'Poincare4D')})
 current = {}
 for path in src:
  obj = NATIVE / Path(path).relative_to('stable435/formal').with_suffix('.olean')
  assert obj.is_file()
  for artifact in family(obj):
   if artifact.is_file():current[str(artifact.resolve())] = sha(artifact)
 assert current == objects, 'Accepted old742 native artifact families changed'
 census = load(PREV / 'default-native-census.json')
 assert len(census) == 17413
 return src, objects, census

def peer_record(name):
 p = GATES[name]
 assert sha(p) == PEER_HASHES[name], (name, 'Exact peer receipt hash')
 v = load(p)
 assert v['pass'] and v['hashes_unchanged'] and v['actual_loader_all_fresh_modules_verified']
 assert v['all_author_target_fallback_excluded'] and v['independent_mathematical_review']
 assert not v.get('author_verification', False) and not v.get('reviewer_authored_targets', [])
 item = v['sources'][name]
 assert item['sha256'] == EXPECTED[name] == sha(SOURCES[name])
 assert (ROOT / item['source']).resolve() == SOURCES[name].resolve()
 assert v['whole_sources_zero_diagnostics'] and v['source_warning_counts'][name] == 0
 assert set(v['axioms']) <= {'propext','Classical.choice','Quot.sound'}
 receipt_path = ROOT_GATES[name]
 receipt = load(receipt_path)
 assert receipt['pass'] and receipt['independent_verification_sha256'] == sha(p)
 if name == 'CompactLocalHomeomorph':assert receipt['source_sha256'] == EXPECTED[name]
 else:assert receipt['sources'][name] == item
 return dict(status='PASS', path=str(p.relative_to(ROOT)), sha256=sha(p), source_sha256=EXPECTED[name],
             root_acceptance=dict(path=str(receipt_path.relative_to(ROOT)),sha256=sha(receipt_path)),
             independent_target_mathematical_review=True, scope=v['scope'], compiled_standalone=v['compiled_counts'][name])

def rewritten(name):
 assert sha(SOURCES[name]) == EXPECTED[name]
 source = SOURCES[name].read_text()
 result = PAT.sub(lambda m:m[1]+MAP.get(m[2],m[2])+m[3],source)
 changes=[]
 assert len(source.splitlines(keepends=True)) == len(result.splitlines(keepends=True))
 for i,(a,b) in enumerate(zip(source.splitlines(keepends=True),result.splitlines(keepends=True)),1):
  if a != b:
   m=PAT.fullmatch(a)
   assert m and b == m[1]+MAP[m[2]]+m[3]
   changes.append(dict(line=i,before=a.rstrip('\n'),after=b.rstrip('\n')))
 imports=re.findall(r'^import ([\w.]+)$',result,re.M)
 assert not set(MAP).intersection(imports)
 return result,changes,imports

def progress(milestone,**extra):
 p=EV/'progress.json';d=load(p) if p.exists() else {}
 d.update(dict(task='import_only_alexander_compact_promotion',integration_agent='proper_joint_review',milestone=milestone,updated_utc=utc(),original_poincare_formalization_complete=False,**extra))
 p.write_text(json.dumps(d,indent=2)+'\n')
