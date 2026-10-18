from pathlib import Path
import json,hashlib
W=Path(__file__).resolve().parent;E=W/'evidence02';read=lambda p:json.loads(p.read_text());sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
old=read(E/'inherited-source-object-pairs.json');new=read(E/'fresh-source-object-pairs.json');actual=read(E/'actual-loader.json');aliases=read(E/'old-namespace-aliases.json')
for m,row in old.items():
 assert sha(row['source'])==row['source_sha256'],('old source lexical changed',m)
 assert str(Path(actual[m]).resolve(strict=True))==str(Path(row['physical_object']).resolve(strict=True)),m
 assert sha(actual[m])==row['sha256_before'],('old loader main changed',m)
for m,row in new.items():
 assert sha(row['source'])==row['source_sha256'],('fresh source lexical changed',m)
 assert actual[m]==row['selected_object'] and sha(actual[m])==row['object_sha256'],m
for a,p in aliases.items():assert Path(a).is_symlink() and Path(a).resolve(strict=True)==Path(p).resolve(strict=True)
assert all('deepseek' not in str(Path(p).resolve(strict=True)).lower() and '/development/' not in p for p in actual.values())
result={'lexical_sources_checked':len(old)+len(new),'old_physical_mains_checked':len(old),'fresh_physical_mains_checked':len(new),'actual_loader_entries':len(actual),'old_aliases_checked':len(aliases),'DeepSeek_or_development_actual_loader_fallback':False,'all_pass':True}
(E/'postcheck.json').write_text(json.dumps(result,indent=2)+'\n');print(result)
