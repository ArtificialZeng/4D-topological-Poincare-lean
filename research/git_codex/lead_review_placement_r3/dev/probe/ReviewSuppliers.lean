import PlacementSanityR3
import FiniteSpinesInstances
import Lean
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace PlacementR3ReviewSuppliers
open Poincare4D FiniteBranchingPlumbingTower GlobalSelfPlumbing

-- Unconditional instantiations of the EXISTING closed supplier, all signs/counts.
def calibration : PlacementContractR3.CorrectedCalibration := PlacementContractR3.correctedCalibration
example {n : ℕ} (s : Fin n → Bool) (count : Fin n → ℕ) :
    PlacementContractR3.EdgeFilled s count ≃ₜ CoreCassonTarget.StandardCompactHandle n :=
  calibration.edgeFill n s count
example {n : ℕ} (s : Fin n → Bool) (count : Fin n → ℕ) (a : FiniteKinkPorts.OuterTorus n) :
    calibration.edgeFill n s count
      (Quot.mk _ (Sum.inl (FiniteCorrectedOuterMark.correctedMark s a))) =
        PlacementContractR3.standardMark n a := calibration.edge_outer_eq n s count a
example {n : ℕ} (s : Fin n → Bool) :
    CassonDesignRealization.ArbitraryFinite.Filled s ≃ₜ CoreCassonTarget.StandardCompactHandle n :=
  calibration.fill n s

-- Literal full tubes need not coincide. Only the generators at normal ZERO do.
theorem generator_eq_old (T : LevelTree) (d : ℕ) (a : PortIndex T d) :
    PlacementContractR3.generatorCircle T d a = PlacementContract.generatorCircle T d a := by
  ext z
  change ExplicitFiniteGeneratorTubes.tube (T.sign d a.1) a.2
    (FiniteOuterCoordinates.torusCoordinates (childCount T d a)
      (ExplicitFiniteGeneratorTubes.radius (T.sign d a.1) a.2)
      (ExplicitFiniteGeneratorTubes.radius_pos (T.sign d a.1) a.2) (z,GlobalPlumbingCore.normalZero)) =
    FiniteKinkGeneratorTubes.tube (T.sign d a.1) a.2
    (FiniteOuterCoordinates.torusCoordinates (childCount T d a)
      (FiniteKinkGeneratorTubes.radius (T.sign d a.1) a.2)
      (FiniteKinkGeneratorTubes.radius_pos (T.sign d a.1) a.2) (z,GlobalPlumbingCore.normalZero))
  rw [FiniteOuterCoordinates.torusCoordinates_core,FiniteOuterCoordinates.torusCoordinates_core]
  change ExplicitFiniteGeneratorTubes.coreCircle (T.sign d a.1) a.2
      (FiniteOuterCoordinates.circleCoordinate (childCount T d a) z) =
    FiniteKinkGeneratorTubes.coreCircle (T.sign d a.1) a.2
      (FiniteOuterCoordinates.circleCoordinate (childCount T d a) z)
  rw [ExplicitFiniteGeneratorTubes.coreCircle_eq_original]

-- Requested R2 -> R3 finite-record instantiation; no SourcePlacement target.
def carriedSpines (T : LevelTree) (m : ℕ) : PlacementContractR3.Spines T m :=
  PlacementContractR3.spinesOfEdges T m (FiniteSpinesAssembly.finiteSpines T m).edge (by
    intro d a z
    rw [generator_eq_old]
    exact (FiniteSpinesAssembly.finiteSpines T m).edge_eq d a z)

theorem block_exact (T : LevelTree) (m : ℕ) (d : Fin (m+1)) (v : Vertex T d.val) :
    (carriedSpines T m).block d v = BlockSpineInstances.blockSpine (T.sign d.val v) := rfl

theorem connecting_exact (T : LevelTree) (m : ℕ) (d : Fin m) (a : PortIndex T d.val) :
    PlacementContractR3.connecting (carriedSpines T m) d a =
      PlacementContractR2.connecting (FiniteSpinesAssembly.finiteSpines T m) d a := rfl

theorem connecting_one (T : LevelTree) (m : ℕ) (d : Fin m) (a : PortIndex T d.val)
    (z : sphere (0 : ℂ) (FiniteKinkPorts.outerRadius (childCount T d.val a))) :
    PlacementContractR3.connecting (carriedSpines T m) d a (z,1) =
      PlacementContractR3.generatorCircle T d.val a z := by
  rw [connecting_exact,FiniteSpinesAssembly.connecting_one,generator_eq_old]

theorem connecting_zero (T : LevelTree) (m : ℕ) (d : Fin m) (a : PortIndex T d.val)
    (z : sphere (0 : ℂ) (FiniteKinkPorts.outerRadius (childCount T d.val a))) :
    PlacementContractR3.connecting (carriedSpines T m) d a (z,0) ∈
      PlacementContract.ActualCore (T.sign d.val a.1) := by
  rw [connecting_exact]
  exact FiniteSpinesAssembly.connecting_zero_mem_core T m d a z

-- The old lower-spine SET is in another ambient type; no literal cast is asserted.
example (T : LevelTree) (m : ℕ) (j : Fin (m+1)) : True := by
  fail_if_success
    have _h : Set (PlacementContractR3.Stage T m) :=
      PlacementContractR2.lowerSpine (FiniteSpinesAssembly.finiteSpines T m) j
  trivial
end PlacementR3ReviewSuppliers

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut pending : Array Name := #[`PlacementR3ReviewSuppliers.calibration, `PlacementR3ReviewSuppliers.generator_eq_old, `PlacementR3ReviewSuppliers.carriedSpines, `PlacementR3ReviewSuppliers.block_exact, `PlacementR3ReviewSuppliers.connecting_exact, `PlacementR3ReviewSuppliers.connecting_one, `PlacementR3ReviewSuppliers.connecting_zero, `Poincare4D.PlacementContractR3.correctedCalibrationTarget_holds, `Poincare4D.PlacementContractR3.acceptedOneOneCalibration]
  let modules : Array Name := #[]
  for m in modules do
    let mut found := false
    for i in [0:env.header.moduleNames.size] do
      if env.header.moduleNames[i]! == m then
        found := true
        let ns := env.header.moduleData[i]!.constNames
        if ns.isEmpty then throwError "Empty gate module {m}"
        pending := pending ++ ns
    unless found do throwError "Missing gate module {m}"
  if pending.isEmpty then throwError "Vacuous closure gate"
  let rootCount := pending.size
  let initialRoots := pending
  let mut seen : Std.HashSet Name := {}
  let mut ax : Std.HashSet Name := {}
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "UNKNOWN_CONSTANT_IN_CLOSURE {n}"
      if ci.isUnsafe || ci.isPartial then
        throwError "Unsafe/partial closure constant {n}"
      if initialRoots.contains n && (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Root has implementedBy {n}"
      if ci.isAxiom then
        unless allowed.contains n do throwError "Nonstandard closure axiom {n}"
        ax := ax.insert n
      pending := pending ++ ci.type.getUsedConstants
      if let some value := ci.value? (allowOpaque := true) then
        pending := pending ++ value.getUsedConstants
      match ci with
      | .inductInfo v => pending := pending ++ v.ctors.toArray
      | .recInfo v =>
        for r in v.rules do pending := pending ++ r.rhs.getUsedConstants
      | _ => pure ()
  liftIO <| IO.println s!"REVIEW_CLOSURE_UNKNOWN_CHECK_PASS roots={rootCount} constants={seen.size} axioms={ax.size}"
