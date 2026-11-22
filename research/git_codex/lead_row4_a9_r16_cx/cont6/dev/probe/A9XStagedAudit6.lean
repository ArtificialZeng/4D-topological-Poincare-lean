import A9XOrientedAtlas6
import Lean

set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace Poincare4D.A9X
open Lean Elab Command
open DifferentialGeometry.LocalDegree

run_cmd do
  let env := (← getEnv).setExporting false
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let staged := `DifferentialGeometry.Topology.LocalDegree.ChartParity
  let some idx := env.header.moduleNames.idxOf? staged | throwError "Missing staged module {staged}"
  let roots := env.header.moduleData[idx]!.constNames
  if roots.isEmpty then throwError "Empty staged module {staged}"
  for n in roots do
    let some c := env.find? n | throwError "Missing staged binding {n}"
    if c.isAxiom || c.isUnsafe || c.isPartial || n.toString.endsWith "_unsafe_rec" ||
        (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Forbidden staged declaration {n}"
  let walk (roots : Array Name) (seen₀ axioms₀ : Std.HashSet Name) :
      CommandElabM (Std.HashSet Name × Std.HashSet Name) := do
    let mut seen := seen₀
    let mut axioms := axioms₀
    let mut pending := roots.toList
    while !pending.isEmpty do
      let n := pending.head!
      pending := pending.tail!
      unless seen.contains n do
        let some c := env.find? n | throwError "Missing constant {n}"
        seen := seen.insert n
        if n == `sorryAx then throwError "Placeholder in closure"
        pending := c.type.getUsedConstants.toList ++ pending
        if let some v := c.value? (allowOpaque := true) then
          pending := v.getUsedConstants.toList ++ pending
        match c with
        | .inductInfo v => pending := v.all ++ v.ctors ++ pending
        | .ctorInfo v => pending := v.induct :: pending
        | .recInfo v =>
          pending := v.all ++ pending
          for rule in v.rules do
            pending := rule.ctor :: (rule.rhs.getUsedConstants.toList ++ pending)
        | .axiomInfo _ =>
          unless allowed.contains n do throwError "Unexpected axiom {n}"
          axioms := axioms.insert n
        | _ => pure ()
    return (seen, axioms)
  let outputs := #[``orientedStageInteriorAtlas, ``orientedStageInteriorAtlas_cover]
  let (seen, ax) ← walk outputs {} {}
  for n in #[``chartOrientationParity_eq_of_isPreconnected, ``chartOrientationParity_add,
      ``embeddingOrientationParity_eq_of_isPreconnected, ``euclideanLocalDegree_eq_sign_det_fderiv] do
    unless seen.contains n do throwError "The atlas closure did not use {n}"
  let (all, axs) ← walk roots seen ax
  unless allowed.all axs.contains do throwError "Wrong total axioms {axs.toArray}"
  logInfo m!"A9X_STAGED_AUDIT6_PASS {roots.size} staged constants, {all.size} closure constants, axioms {axs.toArray}"

end Poincare4D.A9X
