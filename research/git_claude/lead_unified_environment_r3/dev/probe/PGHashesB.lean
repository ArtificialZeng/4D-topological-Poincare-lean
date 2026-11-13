import PlacementGeometry
import Lean
open Lean Elab Command
run_cmd do
  let env := (← getEnv).setExporting false
  let some idx := env.getModuleIdx? `PlacementGeometry | throwError "no module"
  let md := env.header.moduleData[idx.toNat]!
  IO.println s!"IMPORTS {md.imports.map (·.module)}"
  let mut n := 0
  for ci in md.constants do
    n := n + 1
    let kind := match ci with
      | .axiomInfo _ => "axiom" | .defnInfo _ => "def" | .thmInfo _ => "thm" | .opaqueInfo _ => "opaque"
      | .quotInfo _ => "quot" | .inductInfo _ => "induct" | .ctorInfo _ => "ctor" | .recInfo _ => "rec"
    let v := match ci.value? (allowOpaque := true) with | some e => toString e.hash | none => "-"
    let extra := match ci with
      | .inductInfo i => s!"ctors={i.ctors} nparams={i.numParams} nidx={i.numIndices}"
      | .ctorInfo c => s!"nfields={c.numFields}"
      | _ => ""
    IO.println s!"C\t{ci.name}\t{kind}\t{ci.type.hash}\t{v}\t{ci.levelParams}\t{extra}"
  IO.println s!"COUNT {n}"
