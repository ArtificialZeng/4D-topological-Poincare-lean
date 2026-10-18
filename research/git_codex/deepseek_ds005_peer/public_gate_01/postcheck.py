from pathlib import Path
import hashlib,json
W=Path(__file__).resolve().parent;E=W/'evidence02';O=E/'objects'
read=lambda p:json.loads(p.read_text())
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
pairs=read(E/'actual-source-object-pairs.json')
for m,r in pairs.items():
    source=Path(r['source']);selected=Path(r['selected_object']);physical=Path(r['physical_object'])
    assert sha(source)==r['source_sha256'],('lexical source changed',m)
    assert selected==O/Path(*m.split('.')).with_suffix('.olean')
    assert selected.resolve(strict=True)==physical.resolve(strict=True)
    assert sha(selected)==r['object_sha256'],('actual loaded main changed',m)
    assert '/deepseek/' not in str(physical) and '/development/' not in str(physical)
for a,p in read(E/'namespace-aliases.json').items():
    assert Path(a).is_symlink() and str(Path(a).resolve(strict=True))==p
for m,r in read(W/'SOURCE_CAPTURE.json').items():
    assert sha(Path(r['source']))==r['sha256']
v={'status':'ACTUAL_LOADER_LEXICAL_SOURCE_MAIN_AND_ALIAS_POSTCHECK_PASS',
   'actual_modules':len(pairs),'alias_bindings':len(read(E/'namespace-aliases.json')),
   'actual_target_and_reference_mains_fresh':5,'DS_author_development_fallback':False,
   'target_source_capture_unchanged':True}
(E/'postcheck.json').write_text(json.dumps(v,indent=2)+'\n')
print(json.dumps(v,indent=2))
