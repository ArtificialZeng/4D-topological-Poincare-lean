import SmoothCoordinatesTarget

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Bundle Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualSmoothNormalTrivialization
open ManifoldRelativeImmersion ActualImmersionNormalFrame ActualNormalQuotientBundle
open ActualSmoothNormalQuotientBundle ActualSmoothNormalFrameApproximation

@[simp] theorem basisCoordinate_basis {V : Type*} [AddCommGroup V] [Module ℝ V]
    (b : Module.Basis (Fin 2) ℝ V) (i : Fin 2) :
    basisCoordinate b (b i)=Complex.basisOneI i := by
  simp [basisCoordinate]

@[simp] theorem basisCoordinate_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    (b : Module.Basis (Fin 2) ℝ V) : basisCoordinate b (b 0)=1 := by
  simp

@[simp] theorem basisCoordinate_one {V : Type*} [AddCommGroup V] [Module ℝ V]
    (b : Module.Basis (Fin 2) ℝ V) : basisCoordinate b (b 1)=Complex.I := by
  simp

theorem basisCoordinate_symm_eq {V : Type*} [AddCommGroup V] [Module ℝ V]
    (b : Module.Basis (Fin 2) ℝ V) (c : ℂ) :
    (basisCoordinate b).symm c=c.re • b 0+c.im • b 1 := by
  apply (basisCoordinate b).injective
  rw [LinearEquiv.apply_symm_apply,map_add,map_smul,map_smul,basisCoordinate_zero,basisCoordinate_one]
  apply Complex.ext <;> simp

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {d : ℂ→X} {Ω : Opens ℂ}

/-- Actual matrix of the smooth native quotient basis in one canonical local chart. -/
def frameMatrix (e : Trivialization ℂ (π ℂ (NormalFiber d (Ω : Set ℂ))))
    (b : ∀ z : Ω,Module.Basis (Fin 2) ℝ (DiskNormalQuotient d z)) (z : Ω) : ℂ→L[ℝ]ℂ :=
  Complex.reCLM.smulRight ((e ⟨z,b z 0⟩).2)+Complex.imCLM.smulRight ((e ⟨z,b z 1⟩).2)

def localBasisEquiv (e : Trivialization ℂ (π ℂ (NormalFiber d (Ω : Set ℂ)))) [e.IsLinear ℝ]
    (b : ∀ z : Ω,Module.Basis (Fin 2) ℝ (DiskNormalQuotient d z))
    (z : Ω) (hz : z∈e.baseSet) : ℂ≃L[ℝ]ℂ :=
  ((basisCoordinate (b z)).symm.trans (e.linearEquivAt ℝ z hz)).toContinuousLinearEquiv

theorem frameMatrix_apply (e : Trivialization ℂ (π ℂ (NormalFiber d (Ω : Set ℂ)))) [e.IsLinear ℝ]
    (b : ∀ z : Ω,Module.Basis (Fin 2) ℝ (DiskNormalQuotient d z))
    (z : Ω) (hz : z∈e.baseSet) (c : ℂ) :
    frameMatrix e b z c=(e ⟨z,(basisCoordinate (b z)).symm c⟩).2 := by
  rw [basisCoordinate_symm_eq]
  rw [←Trivialization.linearEquivAt_apply (R:=ℝ) e z hz]
  rw [map_add,map_smul,map_smul]
  rfl

theorem frameMatrix_eq (e : Trivialization ℂ (π ℂ (NormalFiber d (Ω : Set ℂ)))) [e.IsLinear ℝ]
    (b : ∀ z : Ω,Module.Basis (Fin 2) ℝ (DiskNormalQuotient d z))
    (z : Ω) (hz : z∈e.baseSet) :
    frameMatrix e b z=(localBasisEquiv e b z hz : ℂ→L[ℝ]ℂ) := by
  apply ContinuousLinearMap.ext
  intro c
  exact frameMatrix_apply e b z hz c

@[simp] theorem basisForward_inverse
    (b : ∀ z : Ω,Module.Basis (Fin 2) ℝ (DiskNormalQuotient d z))
    (p : ↥(Ω : Set ℂ) × ℂ) : basisForward b (basisInverse b p)=p := by
  simp [basisForward,basisInverse]

@[simp] theorem basisInverse_forward
    (b : ∀ z : Ω,Module.Basis (Fin 2) ℝ (DiskNormalQuotient d z))
    (p : NormalTotal d (Ω : Set ℂ)) : basisInverse b (basisForward b p)=p := by
  cases p
  simp [basisForward,basisInverse]

end Poincare4D.ActualSmoothNormalTrivialization
