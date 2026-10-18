"""Import-only six-source follow-up; keep the accepted691 canonical sources intact."""
from pathlib import Path
from datetime import datetime,timezone
import ast,hashlib,json,re
EV=Path(__file__).resolve().parent;W=EV.parent;ROOT=W.parents[2];FORMAL=ROOT/'stable435/formal'
F=ROOT/'research/parallel_codex/formal_immersion_seed'
PRIOR=ROOT/'research/parallel_codex/casson_design_realization/arbitrary_finite/integration'
assert json.loads((PRIOR/'verification.json').read_text())['phase'].startswith('FINAL PASS')
assert json.loads((W/'relative-map-root-independent/verification.json').read_text())['pass']
assert json.loads((F/'reverse-independent/verification.json').read_text())['pass']
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
save=lambda n,v:(EV/n).write_text(json.dumps(v,indent=2)+'\n')
freeze=json.loads((W/'RELATIVE_MAP_SOURCE_FREEZE.json').read_text())
names=freeze['source_order'];assert len(names)==5
sources={m:W/(m+'.lean') for m in names};sources['FormalImmersionReverse']=F/'FormalImmersionReverse.lean'
for p,h in freeze['sources'].items():assert sha(ROOT/p)==h
rf=json.loads((F/'FormalImmersionReverse-source-freeze.json').read_text())
assert sha(sources['FormalImmersionReverse'])==rf['sha256']
old={str(p.relative_to(ROOT)):sha(p) for p in sorted((FORMAL/'Poincare4D').rglob('*.lean'))};assert len(old)==691
mapping={m:'Poincare4D.Freedman.Smoothing.Microbundle.'+m for m in names}
mapping['FormalImmersionReverse']='Poincare4D.Freedman.Smoothing.OpenImmersion.FormalImmersionReverse'
assert all(not (FORMAL/Path(*m.split('.')).with_suffix('.lean')).exists() for m in mapping.values())
# Reuse only the lexical comment/string scanner from the accepted promotion;
# do not execute its top-level promotion code.
tree=ast.parse((PRIOR/'promote.py').read_text());node=next(n for n in tree.body if isinstance(n,ast.FunctionDef) and n.name=='code_without_comments')
scope={};exec(compile(ast.Module(body=[node],type_ignores=[]),'<accepted-lexer>','exec'),scope)
for p in sources.values():
    code=scope['code_without_comments'](p.read_text())
    assert not re.search(r'\b(?:sorry|admit)\b',code)
    assert not re.search(r'^\s*(?:unsafe\s+)?axiom\b',code,re.M)
save('old-canonical-hashes.json',old)
save('research-input-hashes.json',{str(p.relative_to(ROOT)):sha(p) for p in sources.values()})
umbrella=FORMAL/'Poincare4D.lean';(EV/'umbrella-before.lean').write_bytes(umbrella.read_bytes())
inv={q:p for p,q in mapping.items()};promoted=[]
for m,p in sources.items():
    s=p.read_text()
    t=re.sub(r'^import ([A-Za-z0-9_.]+)$',lambda h:'import '+mapping[h[1]] if h[1] in mapping else h[0],s,flags=re.M)
    restored=re.sub(r'^import ([A-Za-z0-9_.]+)$',lambda h:'import '+inv[h[1]] if h[1] in inv else h[0],t,flags=re.M)
    assert restored==s
    q=FORMAL/Path(*mapping[m].split('.')).with_suffix('.lean');q.parent.mkdir(parents=True,exist_ok=True);q.write_text(t)
    promoted.append(dict(original_module=m,module=mapping[m],original=str(p.relative_to(ROOT)),original_sha256=sha(p),promoted=str(q.relative_to(ROOT)),promoted_sha256=sha(q),proof_body_unchanged=True))
lines=['import '+mapping['RelativeMapHomotopyLift']+'\n','import '+mapping['FormalImmersionReverse']+'\n']
assert all(l not in umbrella.read_text() for l in lines)
umbrella.write_text(umbrella.read_text()+''.join(lines))
assert all(sha(ROOT/p)==h for p,h in old.items())
save('promotion.json',dict(recorded_utc=datetime.now(timezone.utc).isoformat(),old_canonical_count=691,new_canonical_count=697,sources=promoted,umbrella_added_imports=[l.strip() for l in lines],umbrella_sha256=sha(umbrella),old_canonical_sources_unchanged=True,code_scan_no_sorry_admit_axiom=True,scope='Six accepted sources promoted with imports only;5 relative microbundle and1 formal reverse. No open-immersion realization or original theorem proof claimed.'))
print('PROMOTED6 old691 new697')
