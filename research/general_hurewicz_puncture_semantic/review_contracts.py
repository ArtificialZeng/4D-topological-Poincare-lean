from pathlib import Path
import json,re
ROOT=Path(__file__).resolve().parents[2];OUT=Path(__file__).parent;PORT=ROOT/'research/general_hurewicz_puncture/port';ORIG=ROOT/'research/frenzymath_audit/PoincareConjecture'
entries=json.loads((OUT/'public-declarations.json').read_text())
def header(s,start):
 tail='\n'.join(s.splitlines()[start-1:]);depth=0
 for i,c in enumerate(tail):
  if depth==0 and tail[i:i+2]==':=':return tail[:i].rstrip()
  if depth==0 and re.match(r'where\b',tail[i:]):return tail[:i].rstrip()
  if c in '({[':depth+=1
  if c in ')}]':depth-=1
 raise ValueError(tail[:80])
def norm(s):
 for a,b in [('Convexity.StdSimplex.coordinateSet','stdSimplex'),('Convexity.StdSimplex.coordinateMap','stdSimplex.map'),('Convexity.StdSimplex.continuous_coordinateMap','stdSimplex.continuous_map'),('Convexity.StdSimplex.coordinate_sum_eq_one','stdSimplex.sum_eq_one'),('Convexity.StdSimplex.coordinate_eq_one_of_unique','stdSimplex.eq_one_of_unique'),('legacyToSSetObjEquiv','toSSetObjEquiv')]:s=s.replace(a,b)
 return re.sub(r'\s+','',s)
blocks=[];comparisons=[]
for e in entries:
 p=ROOT/e['source'];h=header(p.read_text(),e['line']);blocks.append(e['name']+'\n'+e['source']+':'+str(e['line'])+'\n'+h)
 if p.is_relative_to(PORT):
  old=ORIG/p.relative_to(PORT)
  if old.exists():
   n=e['name'].split('.')[-1];m=re.search(r'^(?:@\[[^\n]*\]\s*)?(?:noncomputable\s+)?(?:def|theorem|abbrev|lemma|instance)\s+'+re.escape(n)+r'\b',old.read_text(),re.M)
   assert m,n;line=old.read_text()[:m.start()].count('\n')+1;oh=header(old.read_text(),line)
   comparisons.append({'name':e['name'],'source':e['source'],'original':str(old.relative_to(ROOT)),'normalized_coordinate_contract_equal':norm(h)==norm(oh),'port_header':h,'original_header':oh})
(OUT/'reviewed-public-contracts.txt').write_text('\n\n'.join(blocks)+'\n');(OUT/'migration-contract-comparison.json').write_text(json.dumps(comparisons,indent=2)+'\n')
print(len(comparisons),'original public contracts;',sum(x['normalized_coordinate_contract_equal'] for x in comparisons),'equal after explicit coordinate spelling transport')
for x in comparisons:
 if not x['normalized_coordinate_contract_equal']:print('DIFF',x['name'],'\nOLD',x['original_header'],'\nNEW',x['port_header'])
