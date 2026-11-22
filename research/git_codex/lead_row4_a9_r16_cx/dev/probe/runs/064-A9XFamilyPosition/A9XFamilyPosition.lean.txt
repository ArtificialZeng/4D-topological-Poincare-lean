import A9XBridge
import A9XFamilyIntersections

noncomputable section
set_option autoImplicit false
open Set Topology
namespace Poincare4D.A9X
open Thm51Rows34 Thm51Rows34.R2 Row4Design GPL.Global
open FiniteBranchingPlumbingTower (LevelTree PortIndex)

variable {Q : LevelTree}
  {R : Row3Output (SpinesR3Assembly.finiteSpines Q 2)} {E : Row3Geometry Q}
  (A : RoundedAtlas R E) (a : PortIndex Q 1)

/-- Inputs to the accepted global move, with the core family running on
its disjoint original parameter spaces. -/
structure NativeFamilyProblem where
  problem : Problem A.geometry (roundedImmersion R E A a) (familyImmersion E.core E.core_immersion)
  ε : ℝ
  positive : 0 < ε

/-- A single native perturbation gives finite incidences against every old
extended core at once. The parameter spaces of the cores are unchanged. -/
theorem foldFamilyCorePosition (P : NativeFamilyProblem A a) :
    ∃ J : Result P.problem P.ε,
      ((R.compression a.1 a.2).sphere).Homotopic (moved (J.lift 1) (foldRepaired R a)) ∧
      (∀ b, Nonempty (FiniteIntersections J.immersion (E.core_immersion b))) := by
  obtain ⟨J⟩ := globalDiskTransversality_holds (Complement Q) CylinderSphere
    (SheetFamily (PortIndex Q 1)) (coreAmbient E) A.geometry (foldRepaired R a) (familyMap E.core)
    (roundedImmersion R E A a) (familyImmersion E.core E.core_immersion) P.problem P.ε P.positive
  obtain ⟨hits⟩ := J.intersections
  exact ⟨J,⟨(foldFromOriginal R a).toHomotopy.trans (movedHomotopy J)⟩,
    fun b => ⟨restrictFamilyIntersections hits b⟩⟩

/-- The remaining coefficient calculation on a common native terminal map.
The same basing is used for the label of every intersection of this sphere. -/
structure FamilyCoefficientWitness where
  input : NativeFamilyProblem A a
  result : Result input.problem input.ε
  hits : FiniteIntersections result.immersion (familyImmersion E.core E.core_immersion)
  based : BasedSurface (moved (result.lift 1) (foldRepaired R a)) E.base
  pairing : ∀ b, groupRingPairing (restrictFamilyIntersections hits b) based (E.core_based b) =
    if a = b then (1 : MonoidAlgebra ℤ (FundamentalGroup (Complement Q) E.base)) else 0

def nativeFamilyProblemTarget : Prop :=
  ∀ (Q : LevelTree) (R : Row3Output (SpinesR3Assembly.finiteSpines Q 2)) (E : Row3Geometry Q)
    (A : RoundedAtlas R E) (a : PortIndex Q 1), Nonempty (NativeFamilyProblem A a)

def nativeFamilyCoefficientTarget : Prop :=
  ∀ (Q : LevelTree) (R : Row3Output (SpinesR3Assembly.finiteSpines Q 2)) (E : Row3Geometry Q),
    Nonempty (RoundedAtlas R E) →
      ∃ A : RoundedAtlas R E, ∀ a, Nonempty (FamilyCoefficientWitness A a)

theorem commonPairedPositionTarget_of_family (h : nativeFamilyCoefficientTarget) :
    commonPairedPositionTarget := by
  intro Q R E A a
  obtain ⟨A',hA'⟩ := h Q R E ⟨A⟩
  obtain ⟨J⟩ := hA' a
  have hr : J.result.immersion.source.regular = univ := by
    rw [J.result.same_source]
    exact A'.regular a
  exact ⟨{
    terminal := moved (J.result.lift 1) (foldRepaired R a)
    from_rounding := ⟨movedHomotopy J.result⟩
    immersion := J.result.immersion
    regular := hr
    based := J.based
    intersections := restrictFamilyIntersections J.hits
    coefficient := J.pairing }⟩

end Poincare4D.A9X
