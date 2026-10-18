import re,json,pathlib
D=pathlib.Path(__file__).parent;ps=json.loads((D/'open_prs_metadata.json').read_text())
rules={
 'core_topology':r'\b(microbundle\w*|smoothing|smoothability|schoenflies|poincar\w*|cobord\w*|kirby|casson|whitney|engulf\w*|cell-like|shrinkab\w*|h-cobord\w*|proper homotop\w*|simply connected at infinity)\b',
 'morse_flow':r'\b(morse|handlebody|handle attachment|isotop\w*|local flow\w*|global flow\w*|integral curve\w*|vector field\w*|invariant hypersurface|tangent.*boundary)\b',
 'manifold':r'\b(manifold\w*|diffeomorph\w*|immersion\w*|submersion\w*|transvers\w*|normal bundle\w*|tubular|riemannian|inverse function theorem)\b',
 'homotopy':r'\b(homotop\w*|homotopy equivalence|fundamental group\w*|contractib\w*|simply.connected|retract\w*|cofibration\w*)\b',
 'bundle':r'\b(fib[er]+ bundle\w*|vector bundle\w*|microbundle\w*|principal bundle\w*|local trivial\w*|trivializ\w*|pullback bundle\w*)\b',
 'quotient':r'\b(quotient (?:map|space|topolog)\w*|closed (?:equivalence )?relation|adjunction|pushout|gluing|coequalizer)\b',
 'ends_compact':r'\b(end compactification|ends of|space of ends|end space|end neighborhood|compact exhaustion|proper map\w*|proper homotop\w*|compactif\w*|locally finite)\b',
 'cw':r'\b(cw.complex\w*|relcwcomplex|CWComplex|simplicial complex\w*|cell complex\w*|cellular approx\w*|whitehead|dimension theor\w*|homology sphere)\b',
 'analysis_foundations':r'\b(sard|regular value\w*|smooth approxim\w*|partition of unity|compact immersion|injective linear|lower.lipschitz|antilipschitz|regular zero\w*|hausdorff dimension)\b',
}
out=[]
for p in ps:
 b=re.sub(r'<!--.*?-->','',p['body'] or '',flags=re.S)
 b=b.split('---')[0]
 t=p['title']+'\n'+b
 cats=[c for c,r in rules.items() if re.search(r,t,re.I)]
 if cats:
  q=dict(p,categories=cats,clean_body=b.strip());out.append(q)
(D/'candidates_metadata.json').write_text(json.dumps(out,ensure_ascii=False,indent=2))
with(D/'CANDIDATE_INDEX.md').open('w') as f:
 f.write('# Metadata screen of all open PRs\n\nAll 3,171 PR titles and bodies were screened; the following are candidates, not claimed usable results.\n\n')
 for c in rules:
  f.write('\n## '+c+'\n\n')
  for p in out:
   if c in p['categories']:f.write(f"- [{p['number']}]({p['html_url']}) {'DRAFT ' if p['draft'] else ''}{p['title']} | labels: {', '.join(p['labels'])}\n")
print('candidate count',len(out));print('category counts', {c:sum(c in p['categories']for p in out)for c in rules})
for p in out:
 print(p['number'],';'.join(p['categories']),p['title'])
