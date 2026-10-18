from pathlib import Path
import json,re
D=Path(__file__).parent;ps=json.loads((D/'open_prs_metadata.json').read_text())
rules={
'bundle_homotopy_invariance':r'(?:(?:homotop\w*).{0,180}(?:bundl\w*|pull.?back))|(?:(?:bundl\w*|pull.?back).{0,180}(?:homotop\w*))',
'numerability_microbundle':r'\b(?:numerable|numerability|Dold|Milnor|Holm|Kister|microbundle\w*)\b',
'proper_homotopy':r'\bproper\s+homotop\w*|\bProperHomotop\w*',
'compact_support_homology':r'\b(?:compact\w*.{0,30}support.{0,80}(?:homolog|cohomolog))|\b(?:(?:homolog|cohomolog).{0,80}compact\w*.{0,30}support)|\bBorel.Moore\b',
'compact_injective_family':r'\banti.?lipschitz\w*|\blower.lipschitz\w*|\binjective.{0,60}perturb|\bcompact.{0,60}linear.{0,30}(?:bound|inj)|\buniform.{0,50}(?:operator|inject)',
'deep_geometric_names':r'\b(?:microbundle\w*|Schoenflies|Poincar[eé]\w*|cobordism\w*|Casson|Kirby calculus|Whitney disk|cell.like|shrinkab\w*|engulf\w*|h.cobordism|smoothing theory|topological manifold)\b'}
out={}
for k,r in rules.items():
 out[k]=[]
 for p in ps:
  t=p['title']+'\n'+re.sub(r'<!--.*?-->','',p.get('body')or'',flags=re.S)
  m=re.search(r,t,re.I|re.S)
  if m:out[k].append({'number':p['number'],'title':p['title'],'match':m.group(0)[:300]})
(D/'TARGETED_METADATA_SEARCH.json').write_text(json.dumps(out,ensure_ascii=False,indent=2))
label=[p for p in ps if any(x in p['labels']for x in ['t-topology','t-algebraic-topology','t-differential-geometry'])]
(D/'TOPOLOGY_LABEL_SCREEN.json').write_text(json.dumps(label,ensure_ascii=False,indent=2))
print(json.dumps({k:len(v)for k,v in out.items()}));print('label titles',len(label))
