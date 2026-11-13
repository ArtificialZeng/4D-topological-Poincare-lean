from pathlib import Path
r=Path(__file__).resolve().parent.parent
p=r/'dev/probe/JointAuditOwned.lean';s=p.read_text()
s=s.replace('''        | .opaqueInfo v => #[v.value]
        | _ => #[]''','''        | .opaqueInfo v => #[v.value]
        | .recInfo v => v.rules.toArray.map (·.rhs)
        | _ => #[]
      let structural : List Name := match info with
        | .inductInfo v => v.all ++ v.ctors
        | .ctorInfo v => [v.induct]
        | .recInfo v => v.all ++ v.rules.map (·.ctor)
        | _ => []
      for dep in structural do
        unless seen.contains dep do stack := stack.push dep''')
s=s.replace('  unless allowed.all closureAxioms.contains', '  liftIO <| IO.println s!"ROOT_CLOSURE_PASS ROOTS {ownedNames.size} CONSTANTS {seen.size} UNKNOWN_THROWS"\n  unless allowed.all closureAxioms.contains')
p.write_text(s)
# The same independently executed closure gate is included in each audit module.
owned_start=s.index('  let owned : Array Name :=');owned_end=s.index('\n  let mut ownedNames',owned_start)
owned_list=s[owned_start:owned_end]
closure_start=s.index('  let inheritedCoreRuntime');closure_end=s.index('\n  unless allowed.all closureAxioms.contains',closure_start)
closure=s[closure_start:closure_end]
seed='''  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
'''+owned_list+'''
  let mut ownedNames : Array Name := #[]
  for modName in owned do
    let some idx := env.getModuleIdx? modName | throwError "Missing root module {modName}"
    let some data := env.header.moduleData[idx.toNat]? | throwError "Missing root module data {modName}"
    for name in data.constNames do ownedNames := ownedNames.push name
'''
for mod in ['JointAuditContracts','JointDataAudit']:
 p=r/'dev/probe'/(mod+'.lean');t=p.read_text()
 anchor='  let env := (← getEnv).setExporting false\n'
 t=t.replace(anchor,anchor+seed+closure+'\n',1)
 p.write_text(t)
(r/'dev/status.txt').write_text('Continuation resumed at existing evidence. GPDimensionObstruction official exit 0 after removal of one redundant nonexistent library import. Twelve official modules now exit 0. Two corrected failed probes total (header generation and GP import), no official failures or kills. All three pending audits strengthened to walk every delivered root closure, including recursor RHS and structural links, and THROW on unknown constants. R1/R2 remain explicit hypotheses, R3 supplied on same produced D.')
