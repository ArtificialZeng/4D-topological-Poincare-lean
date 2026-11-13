import Instances
import InstanceOnePair
import Lean

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
open Poincare4D Poincare4D.CompactTriadInterface
open Poincare4D.TriadContractR3 DifferentialGeometry.Topology
namespace IndependentTriadR3Review

def unitDisk (k : ℕ) [NeZero k] : Disk k :=
  ⟨EuclideanSpace.single 0 (1 : ℝ), by
    change ‖EuclideanSpace.single (0 : Fin k) (1 : ℝ) - 0‖ ≤ 1
    simp [EuclideanSpace.single, PiLp.norm_single]⟩
theorem unitDisk_norm (k : ℕ) [NeZero k] : ‖(unitDisk k).val‖ = 1 := by
  simp [unitDisk, EuclideanSpace.single, PiLp.norm_single]

def corner : Handle 3 := (unitDisk 3, unitDisk 2)
theorem corner_foot : corner ∈ Foot 3 := unitDisk_norm 3
theorem corner_free : corner ∈ FreeFace 3 := unitDisk_norm 2

variable {A B X : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace X]
  [ChartedSpace H X] {FX : Faces X} {D : Filtration (A := A) (B := B) FX}

omit [ChartedSpace H X] in
theorem corner_characteristic_old (j : Fin D.three) :
    D.threeLayer.cells (j,corner) ∈ D.threeLayer.old := by
  exact ⟨D.threeLayer.attach (j,⟨corner,corner_foot⟩),
    (D.threeLayer.seam (j,⟨corner,corner_foot⟩)).symm⟩

omit [ChartedSpace H X] in
theorem corner_characteristic_upper (j : Fin D.three) :
    D.threeLayer.cells (j,corner) ∈ FX.upper := by
  rw [D.threeLayer.upper_eq]
  exact Or.inr ⟨(j,corner),corner_free,rfl⟩

theorem corner_heights (R : Regular D) (j : Fin D.three) :
    R.height (R.middle (D.threeLayer.attach (j,⟨corner,corner_foot⟩))).val = R.cuts 1 ∧
    R.height (D.threeLayer.cells (j,corner)) = 1 := by
  exact ⟨(R.middle_upper _).mp (D.threeLayer.attach_upper _),
    R.upper _ (corner_characteristic_upper j)⟩

theorem corner_predecessor_ne (R : Regular D) (j : Fin D.three) :
    (R.middle (D.threeLayer.attach (j,⟨corner,corner_foot⟩))).val ≠
      D.threeLayer.cells (j,corner) :=
  predecessor_transport R j corner corner_foot corner_free

-- The extra equation below is deliberately NOT a field of Regular.
theorem old_identification_false (R : Regular D) (j : Fin D.three)
    (same : ∀ b, (R.middle b).val = D.threeLayer.inclusion b) : False := by
  apply corner_predecessor_ne R j
  exact (same _).trans (D.threeLayer.seam (j,⟨corner,corner_foot⟩)).symm

omit [ChartedSpace H X] in
theorem class_lift_unique (G : Homology D) (C E : Classes G) : C.map = E.map := by
  apply LinearMap.ext
  intro c
  apply C.faithful
  exact (C.square c).trans (E.square c).symm

variable {L U : Type} [TopologicalSpace L] [TopologicalSpace U]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) L]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U]

theorem boundary_is_same_composite (T : OneTriad A B X L U) :
    T.boundary = T.homology.twoBasis.symm.toLinearMap.comp
      ((integralAbsoluteToRelative 2 T.filtration.twoLayer.old).comp
        ((integralSingularHomologyMap 2 T.filtration.threeLayer.oldPull).comp
          ((integralRelativeConnecting 2 T.filtration.threeLayer.old).comp
            T.homology.threeBasis.toLinearMap))) := rfl

theorem export_is_canonical (T : OneTriad A B X L U) (E : CoefficientExport T) :
    E.map = T.boundary := E.canonical

theorem product_nonempty : Nonempty (OneTriad NoHandles.X NoHandles.X NoHandles.X
    Sphere4 Sphere4) := ProductInstance.noHandles_nonempty

theorem product_boundary_zero : ProductInstance.noHandles.boundary = 0 :=
  ProductInstance.noHandles_boundary_zero

theorem product_lower_nonempty : ProductInstance.noHandles.faces.lower.Nonempty :=
  ⟨(CompactTriadInterfaceR2.spherePointR2,0),rfl⟩

theorem product_upper_nonempty : ProductInstance.noHandles.faces.upper.Nonempty :=
  ⟨(CompactTriadInterfaceR2.spherePointR2,1),rfl⟩

theorem local_incidence_one : OnePair.orientedIncidence = 1 :=
  OnePair.orientedIncidence_one

end IndependentTriadR3Review

#check Lean.versionString
run_cmd Lean.Elab.Command.liftIO (IO.println s!"LEAN_VERSION {Lean.versionString}")

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let supplier : Array Name := #[`InstanceNoHandles, `InstanceOnePair, `TriadContractR3Target, `Instances]
  let permitted : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut roots : Array Name := #[]
  let mut counts : Std.HashMap Name Nat := {}
  for (n, ci) in env.constants.toList do
    let m := match env.getModuleIdxFor? n with
      | some i => env.header.moduleNames[i.toNat]!
      | none => env.mainModule
    if supplier.contains m || m == env.mainModule then
      if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
          (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Rejected owned constant {n}"
      let used ← collectAxioms n
      unless used.all permitted.contains do throwError "Rejected dependencies {n}: {used}"
      roots := roots.push n
      counts := counts.insert m (counts.getD m 0 + 1)
      liftIO <| IO.println s!"REVIEW_OWNED {m} {n} {used}"
  for (m, k) in #[(`InstanceNoHandles,97), (`InstanceOnePair,35),
      (`TriadContractR3Target,314), (`Instances,102)] do
    unless counts.getD m 0 == k do throwError "Owned count mismatch {m}: {counts.getD m 0}"
    liftIO <| IO.println s!"REVIEW_MODULE {m} {k}"
  let mut visited : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  let mut todo := roots.toList
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    let some ci := env.find? n | throwError "Unresolved constant {n}"
    unless visited.contains n do
      visited := visited.insert n
      todo := ci.type.getUsedConstants.toList ++ todo
      if let some value := ci.value? (allowOpaque := true) then
        todo := value.getUsedConstants.toList ++ todo
      match ci with
      | .inductInfo v => todo := v.all ++ v.ctors ++ todo
      | .ctorInfo v => todo := v.induct :: todo
      | .recInfo v =>
        todo := v.all ++ todo
        for r in v.rules do todo := r.ctor :: r.rhs.getUsedConstants.toList ++ todo
      | .axiomInfo _ =>
        unless permitted.contains n do throwError "Unapproved dependency {n}"
        axioms := axioms.insert n
      | _ => pure ()
  for n in #[`Poincare4D.TriadContractR3.incidence,
      `Poincare4D.TriadContractR3.OneTriad.boundary,
      `Poincare4D.TriadContractR3.OneTriad.threeTrace,
      `Poincare4D.TriadContractR3.OneTriad.handleToRelativeHomology] do
    if (env.getProjectionFnInfo? n).isSome then throwError "Mutable field {n}"
    match env.find? n with
    | some (.defnInfo _) => pure ()
    | _ => throwError "Missing definition {n}"
  liftIO <| IO.println s!"REVIEW_AUDIT PASS roots={roots.size} closure={visited.size} axioms={axioms.toArray}"
