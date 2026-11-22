import R4DStatements
import R34Instances

/-!
# VAA Inhabited Inputs

Settles non-vacuity (`Nonempty`) for actual critical-path Row 3 / Row 4 inputs that ARE
genuinely inhabited (isolating the exact clauses responsible for emptiness):
1. `Thm51Rows34.R2.RootChartsCompatible S charts` (`R34Row4R2.lean:167`) is inhabited for every
   `SmoothStage Q m` (showing `RootChartsCompatible` itself is not contradictory; forcing
   boundary points of `distinguishedTorus` into `charts.regular` is);
2. `Row4Design.NormalCrossings F` (`R4DStatements.lean:59`) is inhabited for any injective
   `ImmersedSurface` (witnessed on `firstPlaneImmersion`);
3. `Thm51Rows34.InternalTower zeroTree m zeroTree n` (`R34Row4.lean:40`) is inhabited
   (`zeroInternal`);
4. `Row4Design.TerminalTower Q m` and `TerminalTower.Pin` (`R4DStatements.lean:403,408`) are
   inhabited for every pinned `GeometricTower Q m`.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Set Topology
open scoped ContinuousMap

namespace Poincare4D.VAA

open FiniteBranchingPlumbingTower (LevelTree rootVertex)
open PlacementContractR3 (Handle SmoothStage GeometricTower blockIn)
open Thm51Rows34 (InternalTower zeroTree zeroInternal)
open Thm51Rows34.R2 (BlockPin FourSpace OrientedCharts RootChartsCompatible
  IntersectionAmbient ImmersedSurface firstPlane firstPlaneImmersion)
open Row4Design (NormalCrossings TerminalTower toTerminal)

/-- The empty-regular-locus oriented chart system on any nonempty space. -/
def emptyOrientedCharts (E X : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace X] [Nonempty X] : OrientedCharts E X where
  regular := ∅
  open_regular := isOpen_empty
  chart _ :=
    { toFun := fun _ => 0
      invFun := fun _ => Classical.arbitrary X
      source := ∅
      target := ∅
      map_source' := fun _ h => h.elim
      map_target' := fun _ h => h.elim
      left_inv' := fun _ h => h.elim
      right_inv' := fun _ h => h.elim
      open_source := isOpen_empty
      open_target := isOpen_empty
      continuousOn_toFun := continuousOn_empty _
      continuousOn_invFun := continuousOn_empty _ }
  source_subset _ := Subset.refl _
  mem_source _ h := h.elim
  smooth_transition _ _ := by simp [contDiffOn_empty]
  positive_transition _ _ _ h := h.elim

/-- Every `Handle Q` is nonempty (it contains the image of the root core origin). -/
instance handle_nonempty (Q : LevelTree) : Nonempty (Handle Q) :=
  ⟨(blockIn Q 0 0 le_rfl (rootVertex Q)
      (FiniteKinkCore.coreDisk (Q.sign 0 (rootVertex Q))
        ⟨0, Metric.mem_closedBall_self (FiniteKinkPorts.outerRadius_pos _).le⟩)).val⟩

/-- **INHABITED #1:** `RootChartsCompatible S charts` is inhabited for every `SmoothStage Q m`. -/
theorem rootChartsCompatible_inhabited {Q : LevelTree} {m : ℕ} (S : SmoothStage Q m) :
    ∃ charts : OrientedCharts FourSpace (Handle Q), RootChartsCompatible S charts :=
  ⟨emptyOrientedCharts FourSpace (Handle Q), fun _ hx => hx.elim⟩

/-- Any injective `ImmersedSurface` has a zero-crossing `NormalCrossings` witness. -/
def normalCrossingsOfInjective {X A : Type*} [TopologicalSpace X] [TopologicalSpace A]
    {M : IntersectionAmbient X} {f : C(A, X)} (F : ImmersedSurface M f)
    (hinj : Function.Injective f) : NormalCrossings F where
  count := 0
  first := Fin.elim0
  second := Fin.elim0
  distinct i := i.elim0
  transverse i := i.elim0
  complete _a _b hab := ⟨fun heq => (hab (hinj heq)).elim, fun ⟨i, _⟩ => i.elim0⟩
  simple i := i.elim0

/-- **INHABITED #2:** `NormalCrossings firstPlaneImmersion` is inhabited. -/
theorem normalCrossings_inhabited : Nonempty (NormalCrossings firstPlaneImmersion) :=
  ⟨normalCrossingsOfInjective firstPlaneImmersion fun _ _ h => congrArg Prod.fst h⟩

/-- **INHABITED #3:** `InternalTower zeroTree m zeroTree n` is inhabited for all `m, n`. -/
theorem internalTower_zeroTree_inhabited (m n : ℕ) :
    Nonempty (InternalTower zeroTree m zeroTree n) :=
  ⟨zeroInternal m n⟩

/-- **INHABITED #4:** `TerminalTower Q m` with `TerminalTower.Pin` is inhabited for any pinned tower. -/
theorem terminalTower_inhabited {Q : LevelTree} {m : ℕ} (G : GeometricTower Q m) (pin : BlockPin G) :
    ∃ G' : TerminalTower Q m, G'.Pin :=
  ⟨toTerminal G, pin⟩

end Poincare4D.VAA
