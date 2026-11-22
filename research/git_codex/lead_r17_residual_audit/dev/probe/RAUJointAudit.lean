import RAURow5
import RAURow6
import RAURow7
import RAURow4
import RAURow12
import RAURow13
import Lean

open Lean

#eval show MetaM Unit from do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count := 0
  let mut bad : Array String := #[]
  for (n, info) in env.constants.map₁.toList do
    if n.toString.startsWith "Poincare4D.RAU." then
      count := count + 1
      let notSafe : Bool := match info with
        | .defnInfo v => match v.safety with | .safe => false | _ => true
        | _ => info.isUnsafe
      if notSafe then
        bad := bad.push s!"NOT_SAFE: {n}"
      if (n.toString.splitOn "_unsafe_rec").length > 1 then
        bad := bad.push s!"UNSAFE_REC: {n}"
      let axs ← collectAxioms n
      for ax in axs do
        if !allowed.contains ax then
          bad := bad.push s!"BAD_AXIOM {ax} in {n}"
      IO.println s!"OK {n} : axioms={axs.toList}"
  IO.println s!"TOTAL_RAU_DECLS={count} BAD_COUNT={bad.size}"
  if !bad.isEmpty then
    for b in bad do
      IO.println b
    throwError "Joint audit failed!"
