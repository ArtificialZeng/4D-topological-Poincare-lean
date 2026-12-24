import Submission.P4D.Port436
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.UnitInterval

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
set_option autoImplicit false
open Function
open scoped ContinuousMap

namespace LashofCubeAdapter

abbrev Cube (k : ℕ) := Fin k → unitInterval

/-- Actual last-coordinate splitting, including k=0. -/
def cubeProductHomeomorph (k : ℕ) : Cube k × unitInterval ≃ₜ Cube (k+1) :=
  ((Homeomorph.refl (Cube k)).prodCongr
    (Homeomorph.funUnique (Fin 1) unitInterval).symm).trans (Fin.appendHomeomorph k 1)

@[simp] theorem cubeProductHomeomorph_zero (k : ℕ) :
    cubeProductHomeomorph k (0,0) = 0 := by
  change Fin.append (0 : Fin k → unitInterval) (fun _ : Fin 1 => 0) = 0
  funext i
  refine Fin.addCases ?_ ?_ i <;> intro j <;> simp

@[simp] theorem cubeProductHomeomorph_symm_zero (k : ℕ) :
    (cubeProductHomeomorph k).symm 0 = (0,0) := by
  apply (cubeProductHomeomorph k).injective
  simp only [Homeomorph.apply_symm_apply,cubeProductHomeomorph_zero]

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- An original product-parameter family becomes an actual full cube family. -/
def mergeParameters (k : ℕ) (f : C((Cube k × unitInterval) × Y,X)) :
    C(Cube (k+1) × Y,X) :=
  f.comp ⟨fun z => ((cubeProductHomeomorph k).symm z.1,z.2),
    ((cubeProductHomeomorph k).symm.continuous.comp continuous_fst).prodMk continuous_snd⟩

/-- The inverse operation needed by induction on parameter dimension. -/
def splitParameters (k : ℕ) (f : C(Cube (k+1) × Y,X)) :
    C((Cube k × unitInterval) × Y,X) :=
  f.comp ⟨fun z => (cubeProductHomeomorph k z.1,z.2),
    ((cubeProductHomeomorph k).continuous.comp continuous_fst).prodMk continuous_snd⟩

@[simp] theorem mergeParameters_apply (k : ℕ)
    (f : C((Cube k × unitInterval) × Y,X)) (p : Cube (k+1)) (y : Y) :
    mergeParameters k f (p,y) = f ((cubeProductHomeomorph k).symm p,y) := rfl

@[simp] theorem splitParameters_apply (k : ℕ)
    (f : C(Cube (k+1) × Y,X)) (p : Cube k × unitInterval) (y : Y) :
    splitParameters k f (p,y) = f (cubeProductHomeomorph k p,y) := rfl

@[simp] theorem mergeParameters_zero (k : ℕ)
    (f : C((Cube k × unitInterval) × Y,X)) (y : Y) :
    mergeParameters k f (0,y) = f ((0,0),y) := by simp

@[simp] theorem splitParameters_zero (k : ℕ)
    (f : C(Cube (k+1) × Y,X)) (y : Y) :
    splitParameters k f ((0,0),y) = f (0,y) := by simp

theorem mergeParameters_injective (k : ℕ)
    (f : C((Cube k × unitInterval) × Y,X))
    (hi : ∀ p, Injective (fun y => f (p,y))) :
    ∀ p, Injective (fun y => mergeParameters k f (p,y)) := by
  intro p x y h
  exact hi ((cubeProductHomeomorph k).symm p) h

theorem splitParameters_injective (k : ℕ)
    (f : C(Cube (k+1) × Y,X)) (hi : ∀ p, Injective (fun y => f (p,y))) :
    ∀ p, Injective (fun y => splitParameters k f (p,y)) := by
  intro p x y h
  exact hi (cubeProductHomeomorph k p) h

end LashofCubeAdapter
