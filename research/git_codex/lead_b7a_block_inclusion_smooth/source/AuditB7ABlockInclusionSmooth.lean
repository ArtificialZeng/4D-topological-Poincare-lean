import B7ABlockInclusionSmooth
import Lean

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open scoped ContDiff Manifold
open Poincare4D Poincare4D.FiniteBranchingPlumbingTower

-- Check the frozen contract against the compiled proof and the original consumer.
#check (B7A.into_block_interior_smooth :
  ∀ (Q : LevelTree) (a : PortIndex Q 0) (m : ℕ)
    (G : PlacementContractR3.GeometricTower Q (m + 1))
    (S : PlacementContractR3.SmoothStage (B7A.tree Q a) m)
    (d : ℕ) (hd : d ≤ m) (v : Vertex (B7A.tree Q a) d)
    (i : Option (FiniteKinkPorts.Label ((B7A.tree Q a).kinkCount d v)))
    (p : GlobalSelfPlumbing.Ambient) (hp : p ∈ ThreeStageSmoothAtlas.blockSrc i),
    letI := S.charts
    letI := G.smoothStage.charts
    let x := PlacementContractR3.blockIn (B7A.tree Q a) m d hd v
      (ThreeStageSmoothAtlas.blockMap ((B7A.tree Q a).sign d v) i ⟨p, hp⟩).val
    ContMDiffAt (𝓡∂ 4) (𝓡∂ 4) ∞ (B7A.into Q a m) x ∧
      Function.Injective (mfderiv (𝓡∂ 4) (𝓡∂ 4) (B7A.into Q a m) x))
#check @B7A.SubTowerSmoothInput.smooth
#print axioms B7A.into_block_interior_smooth

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let mod := `B7ABlockInclusionSmooth
  let target := `Poincare4D.B7A.into_block_interior_smooth
  let some idx := env.header.moduleNames.idxOf? mod
    | throwError "Missing proof module {mod}"
  let owned := env.header.moduleData[idx]!.constNames
  unless owned.contains target do
    throwError "Missing owned theorem {target}"
  let some (.thmInfo _) := env.find? target
    | throwError "Expected a theorem at {target}"
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for n in owned do
    let some ci := env.find? n | throwError "Missing owned declaration {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
        (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Forbidden owned declaration {n}"
    let axioms ← collectAxioms n
    unless axioms.all allowed.contains do
      throwError "Forbidden transitive axioms for {n}: {axioms}"
    logInfo m!"{n}: {axioms}"
  logInfo m!"B7A_BLOCK_INCLUSION_AUDIT_PASS owned={owned.size}"
