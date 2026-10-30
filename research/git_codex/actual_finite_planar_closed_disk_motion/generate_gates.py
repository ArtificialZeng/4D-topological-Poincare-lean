from pathlib import Path
import json
p=Path(__file__).resolve().parent
ports=json.loads((p/'EXPLICIT_PROVIDERS.json').read_text())['local_build_order']
motion=['PlanarProtectedRooms','PlanarTranslationLocal','PlanarTranslationMotion','PlanarDisjointCenters','PlanarCenterFamilies','PlanarBallScaling','PlanarWholeDiskMotion','FinitePlanarClosedDiskMain']
for name,mods in [('PlanarReferenceAuditA',ports[:9]),('PlanarReferenceAuditB',ports[9:]),('PlanarMotionAudit',motion)]:
 s=''.join('import '+m+'\n' for m in mods)+'import Lean\n\nset_option autoImplicit false\nnamespace Poincare4D.ActualFinitePlanarClosedDiskMotionGate\ntheorem '+name+'_packet : True := trivial\nend Poincare4D.ActualFinitePlanarClosedDiskMotionGate\n\nopen Lean Elab Command in\nrun_cmd do\n'
 s+='  let env := (← getEnv).setExporting false\n  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]\n'
 s+='  let owned : Array Name := #['+','.join('`'+m for m in mods+[name])+']\n'
 s+='''  let mut count := 0
  let mut priv := 0
  let mut gen := 0
  let mut moduleCounts : Std.HashMap Name Nat := {}
  for (n,ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => `'''+name+'''
    if owned.contains m then
      let axs ← collectAxioms n
      unless axs.all allowed.contains do throwError "Nonstandard axioms {n}: {axs}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Unaccepted owned declaration {n}"
      count := count+1
      if isPrivateName n then priv := priv+1
      if n.isInternalDetail then gen := gen+1
      moduleCounts := moduleCounts.insert m (moduleCounts.getD m 0+1)
      liftIO <| IO.println s!"AUDIT {m} {n} {axs}"
  for m in owned do
    if moduleCounts.getD m 0 == 0 then throwError "Missing owned module {m}"
    liftIO <| IO.println s!"OWNED_MODULE {m} {moduleCounts.getD m 0}"
  liftIO <| IO.println s!"ALL {count} private {priv} generated {gen} STD3 {allowed}"
'''
 (p/'source'/(name+'.lean')).write_text(s)
