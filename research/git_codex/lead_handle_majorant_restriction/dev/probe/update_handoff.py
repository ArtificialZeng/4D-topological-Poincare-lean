from pathlib import Path
import hashlib,json,re
r=Path(__file__).resolve().parents[2]
receipts=[json.loads(p.read_text()) for p in sorted((r/'build').glob('*.json'))]
counts={}
for x in receipts:
 d=counts.setdefault(x['module'],{'official_failed':0,'official_passed':0})
 d['official_failed' if x['exit_code'] else 'official_passed']+=1
runs=[]
for p in sorted((r/'dev/probe/runs').glob('*/log.txt')):
 s=p.read_text(); m=re.search(r'exit=(-?\d+)',s)
 if m:runs.append({'run':p.parent.name,'exit':int(m[1])})
files=[{'path':str(p.relative_to(r)),'sha256':hashlib.sha256(p.read_bytes()).hexdigest()} for p in sorted(r.rglob('*')) if p.is_file() and p.name not in ['HANDOFF.md','ARTIFACTS.sha256'] and '__pycache__' not in p.parts]
(r/'ARTIFACTS.sha256').write_text(''.join(x['sha256']+'  '+x['path']+'\n' for x in files))
summary=(r/'dev/probe/STATUS.txt').read_text() if (r/'dev/probe/STATUS.txt').exists() else 'PARTIAL — Phase A statements officially compiled; Phase B in progress.'
s='**LEAD-CX-OB-MAJORANT — '+summary+'**\n\nOriginal theorem INCOMPLETE. No unconditional frozen-target proof is claimed.\n\nSole intended open theorem: `Poincare4D.HandleMajorantRestriction.OrdinaryManifoldMSP`, exact definition in `source/MajorantRestrictionPlan.lean`. It is the ordinary non-relative Freedman 7.3 and requires manifold deformation/pasting absent from the supplied compact shrinking stack. Estimate: at least 1,500–3,000 lines after deformation tools; no reliable upper bound including their construction.\n\nCompiled statement chain and proof plan: `PLAN.md`.\n\nOfficial counts:\n```json\n'+json.dumps(counts,indent=2)+'\n```\n\nProbe exits:\n```json\n'+json.dumps(runs,indent=2)+'\n```\n\n**Leaf lemmas for a weak prover:** none intentionally left as hypotheses; ordinary MSP is a deep manifold theorem, not a Mathlib-level leaf.\n\n**Hashes of every file:**\n\n`ARTIFACTS.sha256` lists every file except itself and this self-referential handoff. Their final hashes are supplied externally in the final execution log; no finite file can contain its own literal SHA256 digest.\n\n```text\n'+(r/'ARTIFACTS.sha256').read_text()+'```\n'
raw=(r/'source/MajorantRestrictionPlan.lean').read_text()
residual='def OrdinaryManifoldMSP : Prop :='+raw.split('def OrdinaryManifoldMSP : Prop :=',1)[1].split('/-- Topological',1)[0]
s+='\n**Exactly one open statement (Lean):**\n\n```lean\n'+residual.strip()+'\n```\n\nAll other planned interfaces have unconditional proofs. `majorantOpenRestriction_of_ordinaryMSP` is a conditional theorem with exactly that one premise; `ordinaryMSP_iff_frozen` confirms equivalence with the frozen target. Ordinary MSP itself remains unproved, and no `_holds : majorantOpenRestrictionTarget` exists. This is a PARTIAL result, not a discharged target.\n\n**Reason and remaining construction:** Freedman 1982 Theorem 7.3 (printed p.420) and its proof p.421 use Edwards–Kirby Theorem 5.1(1) to make the overlap correction G small and fixed on the band frontier. The supplied compact relative Bing criterion and compact-support localization do not supply this controlled manifold deformation. The residual still includes that deformation plus the alternating-exhaustion fusion proof; it has not been reduced formally to a primitive EK statement. No mathematical counterexample to the frozen target was found.\n\n**Failure diagnosis:** one topology probe failed on dependent subtype rewriting and implicit rewriting direction; two extension probes failed on complement-membership coercions and distance symmetry/nonnegativity. All were corrected before official builds. No strike limit was reached; no official build failed.\n'
(r/'HANDOFF.md').write_text(s)
