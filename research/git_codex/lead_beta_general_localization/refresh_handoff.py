from pathlib import Path
import hashlib,json
r=Path(__file__).resolve().parent
receipts=[json.loads(p.read_text())|{'receipt':str(p.relative_to(r))} for p in sorted((r/'build').glob('*.json'))]
lines=['# LEAD-CX-BETA-B10 handoff','','Lead: Claude. Original theorem INCOMPLETE. No external writes/network/Git mutations/subagents.','', '## Status', '', (r/'STATUS.txt').read_text().strip(),'', '## Official receipts', '']
lines += [f"- {x['receipt']}: exit {x['exit_code']}; source {x['source_sha256']}" for x in receipts] or ['None yet.']
lines += ['', '## Failed attempts per module', '']
mods={x['module'] for x in receipts};pc={}
for p in sorted((r/'dev/probe/runs').glob('*/log.txt')):
 name=p.parent.name.split('-',1)[1]
 if name=='Imp':continue
 name={'Target':'BetaLocalizationTarget','Cap':'BetaCappedLayer','Pasting':'BetaLayerLocalization','Adapter':'BetaGeneralAdapter','Audit':'AuditBetaLocalization','Scalar':'BetaScalarCover','Capping':'BetaCappingConstruction'}.get(name,name)
 txt=p.read_text(); bad='exit=0 killed=None' not in txt
 pc[name]=pc.get(name,0)+int(bad)
for m in sorted(mods|set(pc)):
 lines.append(f"- {m}: official {sum(x['module']==m and x['exit_code']!=0 for x in receipts)} failed; probes {pc.get(m,0)} failed.")
lines += ['', '## File hashes', '', 'SHA256SUMS inventories every current scoped file, including HANDOFF.md, except itself and the pre-existing read-only environment. It includes all probe sources/snapshots/logs and official sources/objects/receipts. No recursive self-hash is asserted.', '', '## Residual obligation', '', 'The general analytic localization uses cofinal capped-layer geometry with exact regular caps/seams, not a regular tail. Its actual Casson-handle producer remains OPEN; nullity and generic scalar walls alone do not certify tameness/capping. No actual BetaPresentation or unconditional recognition instance is produced.']
(r/'HANDOFF.md').write_text('\n'.join(lines)+'\n')
files=[p for p in r.rglob('*') if p.is_file() and 'environment' not in p.relative_to(r).parts and p.name!='SHA256SUMS']
(r/'SHA256SUMS').write_text(''.join(f'{hashlib.sha256(p.read_bytes()).hexdigest()}  {p.relative_to(r)}\n' for p in sorted(files)))
