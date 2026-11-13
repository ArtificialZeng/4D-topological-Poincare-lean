import SpineRestrictions

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.FiniteSpinesAssembly
open Set Metric Topology
open DifferentialGeometry.Topology
open FiniteBranchingPlumbingTower
open GlobalSelfPlumbing (Plane)
variable {n : ℕ}

/-- Every representative of the actual common generator model avoids the negative face. -/
 theorem actualMap_not_negative (s : Fin n → Bool) (x : FiniteKinkGeneratorTubes.CommonSpace s) :
    FiniteKinkGeneratorTubes.actualMap s x ∉ PlacementContract.negativeFace s := by
  induction x using Quot.ind with
  | mk x =>
    cases x with
    | inl x =>
      change FiniteKinkPlumbing.localsInclusion s x ∉ PlacementContract.negativeFace s
      exact BlockSpineConstruction.local_not_negative s x
    | inr x =>
      rcases x with ⟨k,p⟩
      change FiniteKinkPlumbing.outsideInclusion s (FiniteKinkGeneratorTubes.translatedOutside k p) ∉
        PlacementContract.negativeFace s
      rw [BlockSpineConstruction.negative_outside]
      change ‖FiniteKinkGeneratorTubes.translation k (p.1 : Plane)‖ ≠ FiniteKinkPorts.outerRadius n
      exact (FiniteKinkGeneratorTubes.translation_norm_lt_outer k p.1.2).ne

 theorem tube_not_negative (s : Fin n → Bool) (k : Fin n)
    (p : FiniteKinkGeneratorTubes.SolidTorus s k) :
    FiniteKinkGeneratorTubes.tube s k p ∉ PlacementContract.negativeFace s :=
  actualMap_not_negative s (FiniteKinkGeneratorTubes.coordinateLift s k p)

 theorem tube_mem_positive (s : Fin n → Bool) (k : Fin n)
    (p : FiniteKinkGeneratorTubes.SolidTorus s k) :
    FiniteKinkGeneratorTubes.tube s k p ∈ PlacementContract.positiveFace s :=
  subset_closure ⟨FiniteKinkGeneratorTubes.tube_mem_boundary s k p,tube_not_negative s k p⟩

/-- The entire actual protected tube, with its original pointwise map. -/
def positiveTube (s : Fin n → Bool) (k : Fin n) :
    C(FiniteKinkGeneratorTubes.SolidTorus s k,PlacementContract.PositiveBoundary s) :=
  ⟨fun p => ⟨FiniteKinkGeneratorTubes.tube s k p,tube_mem_positive s k p⟩,
    (FiniteKinkGeneratorTubes.tube s k).continuous.subtype_mk _⟩

/-- Any finite child count uses the original outer-circle parametrization. -/
def generatorEdgeFor (s : Fin n → Bool) (k : Fin n) (q : ℕ) :
    C(sphere (0 : ℂ) (FiniteKinkPorts.outerRadius q),PlacementContract.PositiveBoundary s) :=
  (positiveTube s k).comp
    ⟨fun z => FiniteOuterCoordinates.torusCoordinates q (FiniteKinkGeneratorTubes.radius s k)
      (FiniteKinkGeneratorTubes.radius_pos s k) (z,GlobalPlumbingCore.normalZero),by fun_prop⟩

@[simp] theorem generatorEdgeFor_val (s : Fin n → Bool) (k : Fin n) (q : ℕ)
    (z : sphere (0 : ℂ) (FiniteKinkPorts.outerRadius q)) :
    (generatorEdgeFor s k q z).val = FiniteKinkGeneratorTubes.tube s k
      (FiniteOuterCoordinates.torusCoordinates q (FiniteKinkGeneratorTubes.radius s k)
        (FiniteKinkGeneratorTubes.radius_pos s k) (z,GlobalPlumbingCore.normalZero)) := rfl

/-- The edge requested at an arbitrary node, retaining the exact generatorCircle map. -/
def generatorEdge (T : LevelTree) (d : ℕ) (a : PortIndex T d) :
    C(sphere (0 : ℂ) (FiniteKinkPorts.outerRadius (childCount T d a)),
      PlacementContract.PositiveBoundary (T.sign d a.1)) :=
  generatorEdgeFor (T.sign d a.1) a.2 (childCount T d a)

@[simp] theorem generatorEdge_val (T : LevelTree) (d : ℕ) (a : PortIndex T d)
    (z : sphere (0 : ℂ) (FiniteKinkPorts.outerRadius (childCount T d a))) :
    (generatorEdge T d a z).val = PlacementContract.generatorCircle T d a z := rfl

 theorem generatorPositiveTarget_holds : generatorPositiveTarget := by
  intro T d a z
  exact (generatorEdge T d a z).property

end Poincare4D.FiniteSpinesAssembly
