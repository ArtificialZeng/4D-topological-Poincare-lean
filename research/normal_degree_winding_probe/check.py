from pathlib import Path
import os,subprocess,json,hashlib,datetime,importlib.util,re
w=Path(__file__).resolve().parent;r=w.parents[1];p=r/'stable435/formal';t=r/'toolchains/lean-4.35.0-darwin_aarch64/bin';ev=w/'evidence';ev.mkdir(exist_ok=True)
e=os.environ.copy();e['PATH']=str(t)+':'+e['PATH'];source=w/'NormalizationProbe.lean';sha=lambda x:hashlib.sha256(x.read_bytes()).hexdigest()
spec=importlib.util.spec_from_file_location('parser',r/'research/build435stable/verify-current.py');parser=importlib.util.module_from_spec(spec);spec.loader.exec_module(parser)
search=[w,p,r/'stable435/differential-geometry']+sorted(x for x in (p/'.lake/packages').iterdir() if x.is_dir())+[t.parent/'src/lean',t.parent/'src/lean/lake']
seen=set();unresolved=set()
def visit(f):
 f=f.resolve()
 if f in seen:return
 seen.add(f)
 for line in parser.without_comments(f.read_text()).splitlines():
  line=line.strip()
  if not line or line in ['module','prelude']:continue
  m=re.fullmatch(r'(?:(?:public|meta)\s+)*import\s+(?:all\s+)?([\w.\s]+)',line)
  if not m:break
  for name in m[1].split():
   rel=Path(*name.split('.')).with_suffix('.lean');found=next((b/rel for b in search if (b/rel).is_file()),None)
   if found:visit(found)
   else:unresolved.add(name)
visit(source)
source_count=len(seen)
for directory in [p,r/'stable435/differential-geometry']+sorted(x for x in (p/'.lake/packages').iterdir() if x.is_dir()):
 for name in ['lakefile.toml','lakefile.lean','lake-manifest.json','lean-toolchain']:
  if (directory/name).is_file():seen.add((directory/name).resolve())
seen.update([Path(__file__).resolve(),(r/'research/build435stable/verify-current.py').resolve()]);tracked=sorted(seen);before={str(x.relative_to(r)):sha(x) for x in tracked}
(ev/'hashes-before.json').write_text(json.dumps(before,indent=2)+'\n')
cmd=[str(t/'lake'),'env','lean','--root='+str(w),str(source),'-o',str(w/'NormalizationProbe.olean')];q=subprocess.run(cmd,cwd=p,env=e,text=True,capture_output=True);log=q.stdout+q.stderr;(ev/'check.log').write_text(log);after={str(x.relative_to(r)):sha(x) for x in tracked}
(ev/'hashes-after.json').write_text(json.dumps(after,indent=2)+'\n')
axioms=sorted({x.strip() for block in re.findall(r'depends on axioms:\s*\[([^\]]*)\]',log) for x in block.split(',') if x.strip()});query_count=len(re.findall(r"^'[^']+' (?:depends on axioms:|does not depend on any axioms)",log,re.M));forbidden=re.findall(r'\b(?:sorry|admit|axiom|sorryAx|unsafe)\b',parser.without_comments(source.read_text()))
record={'scope':'Small normalization/interface probe, not a full degree/winding comparison.','command':cmd,'exit_code':q.returncode,'sources':{str(source.relative_to(r)):sha(source)},'actual_header_sources':source_count,'tracked_hashes':len(tracked),'hashes_unchanged':before==after,'axiom_queries':query_count,'axioms':axioms,'forbidden_tokens':forbidden,'unresolved_imports':sorted(unresolved),'warnings':log.count('warning:'),'pass':q.returncode==0 and before==after and query_count==2 and set(axioms)<={'propext','Classical.choice','Quot.sound'} and not forbidden and not unresolved and 'warning:' not in log,'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat()};(ev/'verification.json').write_text(json.dumps(record,indent=2)+'\n');print(log);print(json.dumps(record,indent=2));raise SystemExit(0 if record['pass'] else 1)
