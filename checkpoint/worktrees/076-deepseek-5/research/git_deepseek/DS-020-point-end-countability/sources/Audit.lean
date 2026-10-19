/-
DS020 axiom and census audit for the owned OriginalPointEndData module.
Run against the same joint bank after compiling OriginalPointEndData.lean.
-/
import OriginalPointEndData
open Lean

/- Exhaustive environment census of every constant under the owned namespace,
including private or generated names, with transitive axiom dependencies,
unsafe and partial flags. -/
run_cmd do
  let env ← getEnv
  let ns : Name := `OriginalPointEndData
  let mut entries : List (Name × ConstantInfo) := []
  for (n, ci) in env.constants.toList do
    if n.components.take 1 == ns.components then
      entries := (n, ci) :: entries
  logInfo m!"CENSUS_COUNT {entries.length}"
  for (n, ci) in entries.reverse do
    let axs ← Lean.collectAxioms n
    let kind := match ci with
      | ConstantInfo.axiomInfo _ => "axiom"
      | ConstantInfo.defnInfo _ => "def"
      | ConstantInfo.thmInfo _ => "thm"
      | ConstantInfo.opaqueInfo _ => "opaque"
      | ConstantInfo.quotInfo _ => "quot"
      | ConstantInfo.inductInfo _ => "induct"
      | ConstantInfo.ctorInfo _ => "ctor"
      | ConstantInfo.recInfo _ => "rec"
    logInfo m!"OWNED {n} kind={kind} unsafe={ConstantInfo.isUnsafe ci} partial={ConstantInfo.isPartial ci} axioms={axs.toList}"

#print axioms OriginalPointEndData.isOpen_P
#print axioms OriginalPointEndData.exists_chart
#print axioms OriginalPointEndData.sigmaCompactSpace_P
#print axioms OriginalPointEndData.countable_of_locallyFinite_singletons
#print axioms OriginalPointEndData.isOpen_P_image_ball
#print axioms OriginalPointEndData.nonempty_P_image_ball
#print axioms OriginalPointEndData.isCompact_complement_P_image_ball
#print axioms OriginalPointEndData.finite_bad_centers
#print axioms OriginalPointEndData.controls
#print axioms OriginalPointEndData.exists_point_end_data
#print axioms OriginalPointEndData.emptyFamily
#print axioms OriginalPointEndData.empty_instantiation
#print axioms OriginalPointEndData.fin2_instantiation
