import PunctureCenteredTube
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Homology.Homotopy
import DifferentialGeometry.Topology.Homology.Subdivision.Subdivision
import Lean
set_option maxRecDepth 10000
open Lean Elab Command in
run_cmd do
 let env := (← getEnv).setExporting false
 let bases : Array Name := #[`ChainComplex.mkHomAux, `ChainComplex.mkAux,
   `CochainComplex.mkHomAux, `CochainComplex.mkAux,
   `Homotopy.mkCoinductiveAux₁, `Homotopy.mkInductiveAux₁,
   `DifferentialGeometry.Topology.SingularPair.AffChain.barycentricSubdivision,
   `DifferentialGeometry.Topology.SingularPair.iteratedBarycentricSubdivisionMap,
   `DifferentialGeometry.Topology.SingularPair.AffChain.iteratedBarycentricSubdivision,
   `DifferentialGeometry.Topology.SingularPair.AffChain.subdivisionHomotopyMap]
 for base in bases do
  for n in #[base, Name.str base "_unsafe_rec"] do
   let some ci := env.checked.get.find? n | throwError "Missing {n}"
   let axs ← collectAxioms n
   let refs := ci.type.getUsedConstants ++ ((ci.value? true).map Expr.getUsedConstants).getD #[]
   liftIO <| IO.println s!"INFO\t{n}\t{ci.isAxiom}\t{ci.isUnsafe}\t{ci.isPartial}\t{Lean.Compiler.getImplementedBy? env n}\t{axs.toList}"
   liftIO <| IO.println s!"DIRECT\t{n}\t{refs.toList}"
 for root in #[`Poincare4D.PunctureCenteredTube.exists_centered_puncture_chart,
   `Poincare4D.PunctureCenteredTube.exists_original_point_omission,
   `Poincare4D.PunctureCenteredTube.exists_original_neighborhood_omission] do
  let axs ← collectAxioms root
  let mut seen : Std.HashSet Name := {}
  let mut todo := #[root]
  let mut missing : Array Name := #[]
  let mut flagged : Array Name := #[]
  while !todo.isEmpty do
   let n := todo.back!
   todo := todo.pop
   if seen.contains n then continue
   seen := seen.insert n
   let some ci := env.checked.get.find? n | missing := missing.push n; continue
   if ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
    flagged := flagged.push n
   todo := todo ++ ci.type.getUsedConstants
   if let some v := ci.value? true then todo := todo ++ v.getUsedConstants
   if let .inductInfo v := ci then todo := todo ++ v.ctors.toArray
  liftIO <| IO.println s!"ROOT\t{root}\t{seen.size}\t{axs.toList}\t{flagged.toList}\t{missing.toList}"
  let usedBases := bases.filter fun n => seen.contains n
  let usedPartial := (bases.map fun n => Name.str n "_unsafe_rec").filter fun n => seen.contains n
  liftIO <| IO.println s!"REBUILT_USAGE\t{root}\t{usedBases.toList}\t{usedPartial.toList}"
  for n in flagged do
   let some ci := env.checked.get.find? n | continue
   liftIO <| IO.println s!"TRANSITIVE_FLAG\t{n}\t{ci.isAxiom}\t{ci.isUnsafe}\t{ci.isPartial}\t{Lean.Compiler.getImplementedBy? env n}"
 for m in env.header.moduleNames do
  liftIO <| IO.println s!"LOAD\t{m}\t{← findOLean m}"
