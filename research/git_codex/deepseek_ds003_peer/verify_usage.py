"""Supplementary nonempty infinite-family usage; not an additional author theorem."""
from pathlib import Path
import json,hashlib,os,subprocess,time,re
W=Path(__file__).resolve().parent;E=W/'evidence'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
env={k:v for k,v in os.environ.items() if k in {'PATH','HOME','USER','LOGNAME','TMPDIR','LANG','LC_ALL','TZ'}}
cfg=json.loads((E/'environment.json').read_text());env['LEAN_PATH']=cfg['LEAN_PATH'];env['PYTHONDONTWRITEBYTECODE']='1'
p=E/'infinite-usage-reader.txt'
p.write_text("""import DisjointCorridors
open Set
open scoped Topology
namespace DS003PeerUsage
-- A genuinely infinite nonempty family, one point for EVERY original natural index.
theorem natExample :
    ∃ U : ℕ → Set ℕ,
      (∀ n, IsOpen (U n)) ∧ (∀ n, ({n} : Set ℕ) ⊆ U n) ∧
      (∀ n, closure (U n) ⊆ Set.univ) ∧
      (∀ n m, n ≠ m → Disjoint (closure (U n)) (closure (U m))) ∧
      LocallyFinite U := by
  have hLF : LocallyFinite (fun n : ℕ => ({n} : Set ℕ)) := by
    intro x
    refine ⟨{x}, (isOpen_discrete _).mem_nhds (by simp), ?_⟩
    refine (Set.finite_singleton x).subset ?_
    rintro i ⟨y, hyi, hyx⟩
    exact Set.mem_singleton_iff.mpr
      ((Set.mem_singleton_iff.mp hyi).symm.trans (Set.mem_singleton_iff.mp hyx))
  exact DisjointCorridors.exists_locallyFinite_disjoint_open_thickenings
    (fun n : ℕ => {n}) (fun _ => Set.univ)
    (fun _ => isClosed_singleton) hLF
    (fun _ _ h => Set.disjoint_singleton.mpr h)
    (fun _ => isOpen_univ) (fun _ => Set.subset_univ _)
end DS003PeerUsage
#print axioms DS003PeerUsage.natExample
open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
 for (n,ci) in env.constants.toList do
  if (`DS003PeerUsage).isPrefixOf n then
   if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
    throwError "Unsafe fixture {n}"
   let axs ← collectAxioms n
   unless axs.all allowed.contains do throwError "Forbidden fixture axioms {n}"
   liftIO <| IO.println s!"FIXTURE\t{n}\t{axs.toList}"
 for m in env.header.moduleNames do
  liftIO <| IO.println s!"LOAD\t{m}\t{← findOLean m}"
""")
controls=json.loads((E/'hashes-after.json').read_text())
for q in [p,Path(__file__),E/'objects/DisjointCorridors.olean']:controls[str(q)]=sha(q)
assert all(sha(q)==h for q,h in controls.items())
(E/'usage-hashes-before.json').write_text(json.dumps(controls,indent=2)+'\n')
cmd=[cfg['tool'],'-DautoImplicit=false','-DmaxHeartbeats=8000000','--stdin']
t=time.monotonic();r=subprocess.run(cmd,cwd=W,env=env,input=p.read_text(),text=True,capture_output=True,timeout=120)
s=r.stdout+r.stderr;(E/'infinite-usage.log').write_text(s)
assert r.returncode==0 and not re.search('warning:|error:|sorryAx',s),s[-9000:]
actual=dict(l.split('\t')[1:] for l in s.splitlines() if l.startswith('LOAD\t'))
assert actual==json.loads((E/'actual-loader.json').read_text())
assert all(sha(q)==h for q,h in controls.items())
(E/'usage-hashes-after.json').write_text(json.dumps(controls,indent=2)+'\n')
v={'status':'SUPPLEMENTARY_NONEMPTY_INFINITE_USAGE_PASS','scope':'reviewer usage fixture, not DS003 author-owned census or ray/normal-tube construction','all_original_indices':'natural numbers','family':'S n = singleton n in discrete natural numbers','fixture_constants':[l for l in s.splitlines() if l.startswith('FIXTURE\t')],'exit_code':r.returncode,'seconds':time.monotonic()-t,'command':cmd,'reader_sha256':sha(p),'log_sha256':sha(E/'infinite-usage.log'),'actual_loader_identical':True,'hash_controls':len(controls),'hashes_unchanged':True}
(E/'usage-verification.json').write_text(json.dumps(v,indent=2)+'\n');print(json.dumps(v,indent=2))
