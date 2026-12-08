import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_93_SelectedSepFrozenBridge4D

set_option maxHeartbeats 0

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let root : Name := `Poincare4DModern.Core.cdx24P2_selected_stage1_and_exact_sep
  let mut todo : Array Name := #[root]
  let mut seen : Std.HashSet Name := {}
  let mut axs : Array Name := #[]
  let mut unknown : Array Name := #[]
  let mut unsafeC : Array Name := #[]
  let mut visited := 0
  while !todo.isEmpty do
    let c := todo.back!
    todo := todo.pop
    if seen.contains c then continue
    seen := seen.insert c
    visited := visited + 1
    let some info := env.find? c | unknown := unknown.push c; continue
    if info.isUnsafe || info.isPartial then unsafeC := unsafeC.push c
    let mut next := info.type.getUsedConstants
    match info with
    | .axiomInfo _ => axs := axs.push c
    | .thmInfo v => next := next ++ v.value.getUsedConstants
    | .defnInfo v => next := next ++ v.value.getUsedConstants
    | .opaqueInfo v => next := next ++ v.value.getUsedConstants
    | .inductInfo v => next := next ++ v.ctors.toArray
    | _ => pure ()
    for x in next do
      unless seen.contains x do todo := todo.push x
  liftIO <| IO.println s!"WALK root={root} visited={visited}"
  liftIO <| IO.println s!"WALK axioms={axs.toList}"
  liftIO <| IO.println s!"WALK sorryAx_reached={seen.contains ``sorryAx} unknown={unknown.size} {unknown.toList.take 10} unsafe_or_partial={unsafeC.size} {unsafeC.toList.take 10}"
#check @Poincare4DModern.Core.cdx24P2_selected_stage1_and_exact_sep

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let root : Name := `Poincare4DModern.Core.cdx24P2_hP1A_v3_of_sub25
  let mut todo : Array Name := #[root]
  let mut seen : Std.HashSet Name := {}
  let mut axs : Array Name := #[]
  let mut unknown : Array Name := #[]
  let mut unsafeC : Array Name := #[]
  let mut visited := 0
  while !todo.isEmpty do
    let c := todo.back!
    todo := todo.pop
    if seen.contains c then continue
    seen := seen.insert c
    visited := visited + 1
    let some info := env.find? c | unknown := unknown.push c; continue
    if info.isUnsafe || info.isPartial then unsafeC := unsafeC.push c
    let mut next := info.type.getUsedConstants
    match info with
    | .axiomInfo _ => axs := axs.push c
    | .thmInfo v => next := next ++ v.value.getUsedConstants
    | .defnInfo v => next := next ++ v.value.getUsedConstants
    | .opaqueInfo v => next := next ++ v.value.getUsedConstants
    | .inductInfo v => next := next ++ v.ctors.toArray
    | _ => pure ()
    for x in next do
      unless seen.contains x do todo := todo.push x
  liftIO <| IO.println s!"WALK root={root} visited={visited}"
  liftIO <| IO.println s!"WALK axioms={axs.toList}"
  liftIO <| IO.println s!"WALK sorryAx_reached={seen.contains ``sorryAx} unknown={unknown.size} {unknown.toList.take 10} unsafe_or_partial={unsafeC.size} {unsafeC.toList.take 10}"
#check @Poincare4DModern.Core.cdx24P2_hP1A_v3_of_sub25

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let root : Name := `Poincare4DModern.Core.cdx24P2_hP1A_v3_of_v15_sub25
  let mut todo : Array Name := #[root]
  let mut seen : Std.HashSet Name := {}
  let mut axs : Array Name := #[]
  let mut unknown : Array Name := #[]
  let mut unsafeC : Array Name := #[]
  let mut visited := 0
  while !todo.isEmpty do
    let c := todo.back!
    todo := todo.pop
    if seen.contains c then continue
    seen := seen.insert c
    visited := visited + 1
    let some info := env.find? c | unknown := unknown.push c; continue
    if info.isUnsafe || info.isPartial then unsafeC := unsafeC.push c
    let mut next := info.type.getUsedConstants
    match info with
    | .axiomInfo _ => axs := axs.push c
    | .thmInfo v => next := next ++ v.value.getUsedConstants
    | .defnInfo v => next := next ++ v.value.getUsedConstants
    | .opaqueInfo v => next := next ++ v.value.getUsedConstants
    | .inductInfo v => next := next ++ v.ctors.toArray
    | _ => pure ()
    for x in next do
      unless seen.contains x do todo := todo.push x
  liftIO <| IO.println s!"WALK root={root} visited={visited}"
  liftIO <| IO.println s!"WALK axioms={axs.toList}"
  liftIO <| IO.println s!"WALK sorryAx_reached={seen.contains ``sorryAx} unknown={unknown.size} {unknown.toList.take 10} unsafe_or_partial={unsafeC.size} {unsafeC.toList.take 10}"
#check @Poincare4DModern.Core.cdx24P2_hP1A_v3_of_v15_sub25
