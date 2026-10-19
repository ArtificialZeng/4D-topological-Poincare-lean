from pathlib import Path
import json,hashlib,os,subprocess,datetime
BASE=Path(__file__).resolve().parent
W=BASE/'reader_02'; W.mkdir(exist_ok=False)
C=BASE.parent.parent.parent
J=C/'research/git_codex/radial_family_joint_bank';D=J/'diagnostic_01';F=J/'fresh_gate_02'
L=Path('/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182')
def sha(p): return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def write(n,v): (W/n).write_text(json.dumps(v,indent=2,ensure_ascii=False)+'\n')
rejects=json.loads((D/'strict-rejections.json').read_text())
prefix=(D/'AllOwnedDiagnostic.input').read_text().split(' for root in #[')[0]
names=[r['name'] for r in rejects]; bases=[n.removesuffix('._unsafe_rec') for n in names]
# Names parsed as dotted Name components; numeric private-name component is numeric, as in Lean's toName.
def lean_name(s):
 n='Name.anonymous'
 for c in s.split('.'):
  n=f'(Name.num {n} {int(c)})' if c.isdigit() else f'(Name.str {n} {json.dumps(c)})'
 return n
arr=lambda xs: '#['+','.join(lean_name(s) for s in xs)+']'
reader=prefix+''' let focus : Array Name := #[`AmbientRadial, `GenericPuncturedRayFamily, `PunctureClosedMargin]
 let companions : Array Name := '''+arr(names)+'''
 let bases : Array Name := '''+arr(bases)+'''
 for n in companions ++ bases do
  let some ci := env.checked.get.find? n | throwError "Missing bound declaration {n}"
  let kind := match ci with
   | .defnInfo _ => "definition"
   | .opaqueInfo _ => "opaque"
   | .thmInfo _ => "theorem"
   | .axiomInfo _ => "axiom"
   | _ => "other"
  let axs ← collectAxioms n
  let recName := Lean.Compiler.mkUnsafeRecName n
  let details := Json.mkObj [
   ("name", toJson n.toString), ("kind", toJson kind),
   ("isUnsafe", toJson ci.isUnsafe), ("isPartial", toJson ci.isPartial),
   ("isAxiom", toJson ci.isAxiom),
   ("implemented_by", toJson ((Lean.Compiler.getImplementedBy? env n).map Name.toString)),
   ("axioms", toJson (axs.map Name.toString)),
   ("type", toJson (reprStr ci.type)), ("value", toJson ((ci.value? true).map reprStr)),
   ("type_constants", toJson (ci.type.getUsedConstants.map Name.toString)),
   ("value_constants", toJson (((ci.value? true).map Expr.getUsedConstants).getD #[] |>.map Name.toString)),
   ("compiler_companion", toJson recName.toString),
   ("compiler_companion_present", toJson ((env.checked.get.find? recName).isSome))]
  liftIO <| IO.println s!"DETAIL\\t{details.compress}"
 let mut roots : Array Name := #[]
 for idx in [:env.header.moduleNames.size] do
  let owner := env.header.moduleNames[idx]!
  if focus.contains owner then
   for ci in env.header.moduleData[idx]!.constants do
    roots := roots.push ci.name
    liftIO <| IO.println s!"FOCUSROOT\\t{owner}\\t{ci.name}"
 unless roots.size == 156 do throwError "Expected 156 owned roots, got {roots.size}"
 let mut todo := roots
 let mut visited : Std.HashSet Name := {}
 while !todo.isEmpty do
  let n := todo.back!
  todo := todo.pop
  if !visited.contains n then
   visited := visited.insert n
   if visited.size > 200000 then throwError "Dependency search bound exceeded"
   let some ci := env.checked.get.find? n | throwError "Missing transitive kernel constant {n}"
   liftIO <| IO.println s!"CLOSURENAME\\t{n}"
   if ci.isAxiom then
    liftIO <| IO.println s!"CLOSUREAXIOM\\t{n}"
    unless allowed.contains n do throwError "Nonstandard axiom in all-owned closure: {n}"
   if ci.isPartial || ci.isUnsafe || (Lean.Compiler.getImplementedBy? env n).isSome then
    liftIO <| IO.println s!"CLOSUREFLAG\\t{n}\\t{ci.isPartial}\\t{ci.isUnsafe}\\t{(Lean.Compiler.getImplementedBy? env n).isSome}"
   if companions.contains n then liftIO <| IO.println s!"COMPANIONHIT\\t{n}"
   if bases.contains n then liftIO <| IO.println s!"BASEHIT\\t{n}"
   todo := todo ++ ci.type.getUsedConstants
   if let some value := ci.value? true then todo := todo ++ value.getUsedConstants
   if let .inductInfo v := ci then todo := todo ++ v.ctors
 liftIO <| IO.println s!"CLOSURECOUNT\\t{roots.size}\\t{visited.size}"
'''
(W/'AllOwnedClosure.input').write_text(reader)
controls=json.loads((D/'hashes-before.json').read_text()); assert controls==json.loads((D/'hashes-after.json').read_text())
for f in ['verification.json','strict-rejections.json','actual-loader.json','actual-source-object-pairs.json','fresh-source-object-pairs.json','all-owned.json','all-owned-flags.json','AllOwnedDiagnostic.input']:
 controls[str(D/f)]=sha(D/f)
controls[str(F/'environment.json')]=sha(F/'environment.json')
controls[str(W/'AllOwnedClosure.input')]=sha(W/'AllOwnedClosure.input')
controls[str(Path(__file__).resolve())]=sha(__file__)
fresh=json.loads((D/'fresh-source-object-pairs.json').read_text())
for row in fresh.values():
 assert sha(row['source'])==row['source_sha256']==sha(row['original_source'])
 controls[row['original_source']]=row['source_sha256']
for f in [L/'stable435/formal/lake-manifest.json',L/'stable435/formal/.lake/packages/mathlib/lean-toolchain']:
 controls[str(f)]=sha(f)
write('hashes-before.json',{p:sha(p) for p in controls})
assert json.loads((W/'hashes-before.json').read_text())==controls,'prehash mismatch'
envmeta=json.loads((F/'environment.json').read_text());tool=envmeta['tool']
env=os.environ.copy();env['LEAN_PATH']=str(F/'objects')
command=[tool,'--stdin','-DmaxHeartbeats=20000000']
write('environment.json',{'command':command,'tool_sha256':sha(tool),'LEAN_PATH':env['LEAN_PATH'],'cwd':str(W),'mode':'native reader only; no -o; no proof-source rebuild','started':datetime.datetime.now(datetime.timezone.utc).isoformat()})
print('HASHES_PASS reader starting',len(controls),flush=True)
p=subprocess.run(command,input=reader,text=True,cwd=W,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
(W/'reader.log').write_text(p.stdout);write('reader-status.json',{'exit_code':p.returncode})
write('hashes-after.json',{q:sha(q) for q in controls})
assert json.loads((W/'hashes-before.json').read_text())==json.loads((W/'hashes-after.json').read_text()),'posthash changed'
print('READER_EXIT',p.returncode,'HASHES_FIXED',len(controls),flush=True)
if p.returncode: print(p.stdout[-7000:]); raise SystemExit(p.returncode)
lines=[x.split('\t') for x in p.stdout.splitlines()]
load={x[1]:x[2] for x in lines if x[0]=='LOAD'}
assert load==json.loads((D/'actual-loader.json').read_text()),'actual loader mismatch'
flags=[{'module':x[1],'name':x[2],'isAxiom':x[3]=='true','isUnsafe':x[4]=='true','isPartial':x[5]=='true','implemented_by':x[6]=='true'} for x in lines if x[0]=='FLAGS']
assert len(flags)==3823 and len({x['name'] for x in flags})==3823
rejected=[x for x in flags if x['isAxiom'] or x['isUnsafe'] or x['isPartial'] or x['implemented_by']]
assert {x['name'] for x in rejected}==set(names)
assert not any(x[0] in ['AXIOM_VIOLATION','DUPLICATE','COMPANIONHIT'] for x in lines)
details=[json.loads(x[1]) for x in lines if x[0]=='DETAIL']; assert len(details)==18
write('declaration-details.json',details);write('all-owned-flags.json',flags);write('strict-rejections-observed.json',rejected)
roots=[{'module':x[1],'name':x[2]} for x in lines if x[0]=='FOCUSROOT'];write('all-156-focus-roots.json',roots)
closure=[x[1] for x in lines if x[0]=='CLOSURENAME'];write('all-owned-156-kernel-closure.json',sorted(closure))
closures={'root_count':len(roots),'closure_count':len(closure),'bases_reached':[x[1] for x in lines if x[0]=='BASEHIT'],'companions_reached':[x[1] for x in lines if x[0]=='COMPANIONHIT'],'axioms':[x[1] for x in lines if x[0]=='CLOSUREAXIOM'],'flags':[x[1:] for x in lines if x[0]=='CLOSUREFLAG'],'missing_constants':0,'scope':'union of transitive type, value(true), and inductive constructor dependencies of ALL owned declarations in three new modules; not runtime-codegen dispatch'}
write('closure-summary.json',closures)
print(json.dumps(closures,indent=2));print('counts',len(flags),len(load))
