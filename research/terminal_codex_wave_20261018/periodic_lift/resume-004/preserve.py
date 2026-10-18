from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import hashlib,json,sys
p=Path(__file__).resolve().parent.parent
r=p/'resume-004'
base=Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182')
def digest(path):
 h=hashlib.sha256()
 with path.open('rb') as f:
  for block in iter(lambda:f.read(1024*1024),b''): h.update(block)
 return str(path),h.hexdigest()
if len(sys.argv)>1 and sys.argv[1]=='check':
 before=json.loads((r/'preservation-before.json').read_text())
 with ThreadPoolExecutor(max_workers=6) as ex: after=dict(ex.map(digest,map(Path,before)))
 (r/'preservation-after.json').write_text(json.dumps(after,indent=2)+'\n')
 changed=[f for f,h in before.items() if after.get(f)!=h]
 report={'tracked_file_count':len(before),'hashes_unchanged':not changed,'changed_files':changed,'scope':'Imported frozen/native compiled objects and companions, selected exact sources, fixed project/config/toolchain files; prior worker sources and evidence separately tracked'}
 (r/'preservation-check.json').write_text(json.dumps(report,indent=2)+'\n')
 print(json.dumps(report,indent=2))
 assert not changed
else:
 loader=json.loads((base/'research/parallel_codex/edwards_kirby_periodization/original-local-evidence/actual-loader.json').read_text())
 files=set()
 for item in loader.values():
  f=Path(item['resolved_path']);files.add(f)
  files.update(g for g in f.parent.glob(f.name+'*') if g.is_file())
 for f in [p/'resume-003/objects/ParametricAlexander.olean',p/'resume-003/objects/OriginalLocalExtensionAlexander.olean']:
  files.add(f);files.update(g for g in f.parent.glob(f.name+'*') if g.is_file())
 for root in [base/'stable435/formal',base/'stable435/formal/.lake/packages/mathlib',base/'stable435/differential-geometry']:
  for n in ['lean-toolchain','lakefile.lean','lakefile.toml','lake-manifest.json']:
   f=root/n
   if f.is_file():files.add(f)
 for f in [base/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean',base/'research/parallel_codex/edwards_kirby_periodization/OriginalLocalExtension.lean',base/'research/parallel_codex/edwards_kirby_periodization/AlphaConjugatedFamily.lean',base/'research/parallel_codex/edwards_kirby_periodization/AlphaFour.lean',base/'stable435/differential-geometry/DifferentialGeometry/Topology/Homeomorph/Alexander.lean',base/'research/parallel_codex/edwards_kirby_periodization/next-global-consumer-review/REPORT.md']:
  files.add(f)
 with ThreadPoolExecutor(max_workers=6) as ex: snap=dict(ex.map(digest,sorted(files)))
 (r/'preservation-before.json').write_text(json.dumps(snap,indent=2)+'\n')
 print('Preservation snapshot:',len(snap),'source/config/native/frozen cache files')
