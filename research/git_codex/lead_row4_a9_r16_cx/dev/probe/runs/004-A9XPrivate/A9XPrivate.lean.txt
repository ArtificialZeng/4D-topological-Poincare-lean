import GPLOriginalCapInwardCollar
import Lean
open Lean Elab Command
set_option pp.privateNames true in
#print Poincare4D.Thm51Rows34.capInwardCollarTrack
run_cmd do
  let env ← getEnv
  let names := env.constants.toList.filterMap fun (n, _) =>
    if "GPLOriginalCapInwardCollar".isInfixOf n.toString && (n.toString.endsWith "capOuterArg" ||
      n.toString.endsWith "capCollarPatch") then some n else none
  for n in names do
    logInfo m!"{n}"
    elabCommand (← `(#check $(mkIdent n)))
#check OpenPartialHomeomorph.ofIsOpenEmbedding
#check Topology.IsOpenEmbedding.toOpenPartialHomeomorph
#check Topology.IsEmbedding.isOpenEmbedding_iff
#check IsEmbedding.subtypeVal
#check Topology.IsEmbedding.prodMap
#check DifferentialGeometry.Topology.invariance_of_domain_isOpen_image_of_finrank_eq
