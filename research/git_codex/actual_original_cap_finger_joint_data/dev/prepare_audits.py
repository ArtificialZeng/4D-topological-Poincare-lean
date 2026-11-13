from pathlib import Path
r=Path(__file__).resolve().parent.parent;b=r.parent
s=(b/'actual_original_cap_finger_initial_state/source/InitialAuditOwned.lean').read_text()
s=s.replace('import InitialStateAssembly','import JointDataIteration\nimport ThickenedPreparationCore\nimport GPDimensionObstruction')
a=s.index('  let owned : Array Name :=');e=s.index('\n  let mut ownedNames',a)
s=s[:a]+'''  let owned : Array Name := #[`OriginalJointDataTarget,`ProtectedMidpointTarget,
    `ProtectedMidpointCore,`JointPreparationTarget,`JointCorrectionCore,
    `ThickenedPreparationTarget,`ThickenedPreparationCore,`JointMixedTarget,
    `JointDataCore,`JointDataIteration,`GPDimensionObstruction]'''+s[e:]
s=s.replace('SUPPLIERS 6 EXACT_TARGETS 4 RESIDUAL_PACKETS 3','EXACT_CONTRACTS 6 RESIDUAL_PACKETS 2')
(r/'dev/probe/JointAuditOwned.lean').write_text(s)
s='''import JointDataIteration
import ThickenedPreparationCore
import GPDimensionObstruction
import Lean

set_option autoImplicit false
set_option maxRecDepth 8192
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let ns := `Poincare4D.ActualOriginalCapFingerJointData
  let named := fun (s : String) => Name.str ns s
  let prep := named "originalPairPreparationTarget"
  let mixed := named "originalSelectedMixedPacket"
  let plain := #[(named "protectedMidpointTarget_holds",named "protectedMidpointTarget"),
    (named "selectedCorrectionTarget_holds",named "selectedCorrectionTarget"),
    (named "thickenedPreparationTarget_holds",named "thickenedPreparationTarget"),
    (named "twoPlaneTranslationObstruction_holds",named "twoPlaneTranslationObstruction")]
  for (proof,target) in plain do
    let some (.thmInfo pi) := env.find? proof | throwError "Missing proof {proof}"
    let some (.defnInfo ti) := env.find? target | throwError "Missing target {target}"
    unless pi.type == mkConst target (pi.levelParams.map Level.param) &&
        pi.levelParams.length == ti.levelParams.length do throwError "Changed exact type {proof}"
    liftIO <| IO.println s!"EXACT {proof} {target}"
  for (proof,target) in #[(named "originalJointDataTarget_holds",named "originalJointDataTarget"),
    (named "originalCapFingerIteration_unconditional",named "originalCapFingerIterationTarget")] do
    let some (.thmInfo pi) := env.find? proof | throwError "Missing conditional proof {proof}"
    match pi.type with
    | .forallE _ p (.forallE _ m body _) _ =>
      unless p == mkConst prep && m == mkApp (mkConst mixed) (mkBVar 0) && body == mkConst target do
        throwError "Changed named residuals/exact conclusion {proof}"
    | _ => throwError "Expected exactly two named hypotheses {proof}"
    liftIO <| IO.println s!"EXACT_CONDITIONAL {proof} {target} RESIDUALS_2"
  let midpoint := named "protectedMidpointTarget_holds"
  let correction := named "selectedCorrectionTarget_holds"
  let selected := named "selectedCorrection"
  let joint := named "originalJointDataTarget_holds"
  let iteration := named "originalCapFingerIteration_unconditional"
  let disk := `Poincare4D.ActualNativeWhitneyLowerTwistProtectedRoom.nativeWhitneyProtectedAnchoredPairDiskTarget_holds
  let corrector := `Poincare4D.ActualNativeWhitneyTwistCorrectPrescribed.nativeWhitneyTwistCorrectPrescribedTarget_holds
  let assembly := `Poincare4D.ActualOriginalCapFingerInitialState.initialStateAssemblyTarget_holds
  for (name,modName) in #[(disk,`NativeWhitneyLowerTwistProtectedRoomCore),
    (corrector,`NativeWhitneyTwistCorrectPrescribedMain),(assembly,`InitialStateAssembly)] do
    let some idx := env.getModuleIdxFor? name | throwError "Missing supplier {name}"
    unless env.header.modules[idx.toNat]!.module == modName do throwError "Changed origin {name}"
    liftIO <| IO.println s!"ORIGIN {name} {modName}"
  let rec occurrences (n : Name) (e : Expr) : Nat :=
    match e with
    | .const m _ => if n == m then 1 else 0
    | .app f a => occurrences n f + occurrences n a
    | .lam _ t b _ | .forallE _ t b _ => occurrences n t + occurrences n b
    | .letE _ t v b _ => occurrences n t + occurrences n v + occurrences n b
    | .mdata _ b | .proj _ _ b => occurrences n b
    | _ => 0
  for (reader,supplier) in #[(midpoint,disk),(correction,midpoint),(correction,corrector),
    (selected,correction),(joint,selected),(iteration,joint),(iteration,assembly)] do
    let mut todo := #[reader]
    let mut seen : Std.HashSet Name := {}
    let mut calls := 0
    while !todo.isEmpty do
      let n := todo.back!
      todo := todo.pop
      unless seen.contains n do
        seen := seen.insert n
        let some ci := env.find? n | throwError "Missing consumer {n}"
        let some value := ci.value? (allowOpaque := true) | throwError "Missing consumer value {n}"
        calls := calls + occurrences supplier value
        for dep in value.getUsedConstants do
          if reader.isPrefixOf dep && dep != reader then todo := todo.push dep
    unless calls == 1 do throwError "Expected single call {reader} {supplier}, got {calls}"
    liftIO <| IO.println s!"SINGLE_CALL {reader} {supplier} {calls} AUX {seen.size}"
  for raw in #[named "originalJointDataTarget",named "originalCapFingerIterationTarget"] do
    let some (.defnInfo ti) := env.find? raw | throwError "Missing raw {raw}"
    for packet in #[`Poincare4D.ActualOriginalCapFingerInitialState.initialMarkPacket,
        `Poincare4D.ActualOriginalCapFingerInitialState.initialMixedPacket,
        `Poincare4D.ActualOriginalCapFingerInitialState.initialExitPacket] do
      unless occurrences packet ti.value == 1 do throwError "Changed R1/R2/R3 in raw {raw} {packet}"
  let some (.defnInfo mi) := env.find? mixed | throwError "Missing R2 residual"
  unless occurrences `Poincare4D.ActualOriginalCapFingerInitialState.initialMixedPacket mi.value == 1 &&
      occurrences selected mi.value == 1 do throwError "R2 is not on the SAME selected correction"
  liftIO <| IO.println "JOINT_CONTRACTS_PASS EXACT_6 RESIDUALS_2 ORIGINS_3 SINGLE_CALLS_7 RAW_R1_R2_R3_UNCHANGED"
'''
(r/'dev/probe/JointAuditContracts.lean').write_text(s)
(r/'dev/probe/JointDataAudit.lean').write_text('''import JointAuditOwned
import JointAuditContracts
set_option autoImplicit false
open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  for modName in #[`JointAuditOwned,`JointAuditContracts] do
    let some idx := env.getModuleIdx? modName | throwError "Missing audit {modName}"
    let some data := env.header.moduleData[idx.toNat]? | throwError "Missing module data {modName}"
    unless data.constNames.isEmpty do throwError "Uncovered audit declarations {modName}"
  liftIO <| IO.println "JOINT_DATA_AUDIT_PASS: safe/std3; exact conditional contracts; SAME selected data; R3 supplied; R1/R2 remain. Original theorem INCOMPLETE."
''')
