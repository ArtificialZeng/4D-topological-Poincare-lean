#!/usr/bin/env python3
"""Fresh Mathlib-only source and four-public-axiom check; no upstream edits."""
from pathlib import Path
import hashlib,json,os,re,shutil,subprocess
ROOT=Path(__file__).resolve().parents[2]
WORK=Path(__file__).resolve().parent
EVIDENCE=WORK/'relative-smooth-germ-evidence'
OBJECTS=EVIDENCE/'objects'
EVIDENCE.mkdir(exist_ok=True)
if OBJECTS.exists(): shutil.rmtree(OBJECTS)
OBJECTS.mkdir()
SOURCE=WORK/'RelativeSmoothGerm.lean'
ENVIRONMENT=WORK/'environment.json'
FREEZE=WORK/'relative-smooth-germ-freeze.json'
manifest=json.loads(FREEZE.read_text())
env=os.environ.copy();env.update(json.loads(ENVIRONMENT.read_text()))
paths=[Path(p) for p in env['LEAN_PATH'].split(os.pathsep)]
assert all('differential-geometry' not in str(p) for p in paths)
assert all('Poincare' not in str(p) for p in paths)
env['LEAN_PATH']=str(OBJECTS)+os.pathsep+env['LEAN_PATH']
LEAN=ROOT/'toolchains/lean-4.35.0-darwin_aarch64/bin/lean'

def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()

def uncomment(s):
    out=[];i=0;depth=0;quote=False
    while i<len(s):
        if depth:
            if s.startswith('/-',i): depth+=1;i+=2
            elif s.startswith('-/',i): depth-=1;i+=2
            else:
                out.append('\n' if s[i]=='\n' else ' ');i+=1
        elif quote:
            if s[i]=='\\': out.extend('  ');i+=2
            elif s[i]=='"': quote=False;out.append(' ');i+=1
            else: out.append('\n' if s[i]=='\n' else ' ');i+=1
        elif s.startswith('/-',i): depth=1;out.extend('  ');i+=2
        elif s.startswith('--',i):
            j=s.find('\n',i)
            if j<0: break
            out.extend(' '*(j-i));i=j
        elif s[i]=='"': quote=True;out.append(' ');i+=1
        else: out.append(s[i]);i+=1
    return ''.join(out)

def imports(p):
    return [w for line in uncomment(p.read_text()).splitlines()
            if (m:=re.match(r'^\s*(?:(?:public|private|meta)\s+)*import\s+(.*)$',line))
            for w in m.group(1).split() if w!='all']

def resolve(name):
    rel=Path(*name.split('.'))
    for base in paths:
        obj=base/(str(rel)+'.olean')
        if obj.exists():
            marker='/.lake/build/lib/lean'
            if marker in str(base): src=Path(str(base).split(marker)[0])/(str(rel)+'.lean')
            elif '/lib/lean' in str(base):
                src=Path(str(base).split('/lib/lean')[0])/'src/lean'/(str(rel)+'.lean')
            else: src=base/(str(rel)+'.lean')
            if not src.exists() and name.startswith('Lake.'):
                src=Path(str(base).split('/lib/lean')[0])/'src/lean/lake'/(str(rel)+'.lean')
            if not src.exists(): raise RuntimeError(f'Missing source for {name}: {src}')
            return src.resolve(),obj.resolve()
    raise RuntimeError(f'Unresolved import {name}')

sources={SOURCE.resolve()};objects={};pending=['Init']+imports(SOURCE);seen=set()
while pending:
    n=pending.pop()
    if n in seen: continue
    seen.add(n);src,obj=resolve(n);sources.add(src);objects[n]=str(obj)
    pending.extend(imports(src))
tracked=sources|{ENVIRONMENT,FREEZE,Path(__file__).resolve(),ROOT/'toolchains/lean-4.35.0-darwin_aarch64/lean-toolchain'}
tracked={p for p in tracked if p.exists()}
before={str(p):sha(p) for p in sorted(tracked)}
(EVIDENCE/'source-hashes-before.json').write_text(json.dumps(before,indent=2)+'\n')
(EVIDENCE/'import-objects.json').write_text(json.dumps(objects,indent=2)+'\n')
assert sha(SOURCE)==manifest['sha256']
clean=uncomment(SOURCE.read_text())
public=re.findall(r'^theorem\s+([\w.]+)',clean,re.M)
assert public==manifest['public_declarations'],public
forbidden=re.findall(r'\b(?:sorry|admit|axiom)\b',clean)
assert not forbidden,forbidden
runs=[]
def run(args,logname):
    log=EVIDENCE/logname
    with log.open('w') as out:
        p=subprocess.run([str(LEAN),'--root='+str(WORK)]+args,cwd=ROOT/'stable435/formal',env=env,stdout=out,stderr=subprocess.STDOUT)
    runs.append({'args':args,'exit_code':p.returncode,'log':str(log),'log_bytes':log.stat().st_size})
    return p.returncode,log.read_text()
code,diag=run(['-o',str(OBJECTS/'RelativeSmoothGerm.olean'),str(SOURCE)],'whole-source.log')
query=EVIDENCE/'Axioms.lean'
query.write_text('import RelativeSmoothGerm\n'+''.join('#print axioms '+n+'\n' for n in public))
acode,axioms=run([str(query)],'all-public-axioms.log')
blocks=re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",axioms,re.S)
standard={'propext','Classical.choice','Quot.sound'}
axiom_ok=len(blocks)==len(public) and all(set(a.strip() for a in b.split(',') if a.strip())<=standard for _,b in blocks)
after={str(p):sha(p) for p in sorted(tracked)}
(EVIDENCE/'source-hashes-after.json').write_text(json.dumps(after,indent=2)+'\n')
record={'pass':code==acode==0 and diag=='' and axiom_ok and before==after,
        'scope':'Author fresh verification of RelativeSmoothGerm only; no independent peer claim.',
        'source_count':1,'public_count':len(public),'source_sha256':sha(SOURCE),
        'public_declarations':public,'axioms_standard_only':axiom_ok,'axiom_blocks':blocks,
        'header_source_count':len(sources),'tracked_hash_count':len(tracked),
        'source_hashes_fixed':before==after,'forbidden_tokens':forbidden,'unresolved_imports':[],
        'only_mathlib_and_packages_and_toolchain':True,'runs':runs}
(EVIDENCE/'verification.json').write_text(json.dumps(record,indent=2)+'\n')
print(json.dumps({k:record[k] for k in ['pass','source_count','public_count','header_source_count','tracked_hash_count','source_sha256']}))
raise SystemExit(0 if record['pass'] else 1)
