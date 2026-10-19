import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Algebra.BigOperators.Finprod

/-! Actual complex/Euclidean coordinate transport for finite normal zero sets.
The same linear isometry is used on the domain and range, so the real derivative
is conjugated and its determinant is preserved. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ComplexNormalIndex
open Set Metric Topology

attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup NormedSpace.toModule
  AddCommGroup.toAddCommMonoid

abbrev E := EuclideanSpace ℝ (Fin 2)

def coordinates : ℂ ≃ₗᵢ[ℝ] E := Complex.orthonormalBasisOneI.repr

def zeroSet (r : ℝ) (f : ℂ → ℂ) : Set ℂ :=
  {z | z ∈ closedBall 0 r ∧ f z = 0}

def zeroSign (f : ℂ → ℂ) (z : ℂ) : ℤ :=
  (SignType.sign (fderiv ℝ f z).toLinearMap.det : ℤ)

def normalIndex (r : ℝ) (f : ℂ → ℂ) : ℤ :=
  ∑ᶠ p : zeroSet r f, zeroSign f p

def euclideanMap (f : ℂ → ℂ) (x : E) : E :=
  coordinates (f (coordinates.symm x))

def euclideanZeroSet (r : ℝ) (f : ℂ → ℂ) : Set E :=
  {x | x ∈ closedBall 0 r ∧ euclideanMap f x = 0}

theorem coordinates_mem_closedBall_iff (r : ℝ) (z : ℂ) :
    coordinates z ∈ closedBall 0 r ↔ z ∈ closedBall 0 r := by
  simp only [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map]

theorem coordinates_mem_sphere_iff (r : ℝ) (z : ℂ) :
    coordinates z ∈ sphere 0 r ↔ z ∈ sphere 0 r := by
  simp only [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]

theorem euclideanMap_coordinates (f : ℂ → ℂ) (z : ℂ) :
    euclideanMap f (coordinates z) = coordinates (f z) := by
  simp only [euclideanMap, LinearIsometryEquiv.symm_apply_apply]

theorem euclideanMap_eq_zero_iff (f : ℂ → ℂ) (x : E) :
    euclideanMap f x = 0 ↔ f (coordinates.symm x) = 0 := by
  exact coordinates.map_eq_zero_iff

def zeroSetEquiv (r : ℝ) (f : ℂ → ℂ) : zeroSet r f ≃ euclideanZeroSet r f where
  toFun p := ⟨coordinates p.val, by
    refine ⟨(coordinates_mem_closedBall_iff r p.val).mpr p.property.1, ?_⟩
    rw [euclideanMap_coordinates, p.property.2, map_zero]⟩
  invFun p := ⟨coordinates.symm p.val, by
    refine ⟨?_, (euclideanMap_eq_zero_iff f p.val).mp p.property.2⟩
    have h := (coordinates_mem_closedBall_iff r (coordinates.symm p.val))
    rw [LinearIsometryEquiv.apply_symm_apply] at h
    exact h.mp p.property.1⟩
  left_inv p := Subtype.ext (coordinates.symm_apply_apply p.val)
  right_inv p := Subtype.ext (coordinates.apply_symm_apply p.val)

theorem zeroSetEquiv_apply_val (r : ℝ) (f : ℂ → ℂ) (p : zeroSet r f) :
    (zeroSetEquiv r f p).val = coordinates p.val := rfl

theorem euclideanZeroSet_finite {r : ℝ} {f : ℂ → ℂ} (hf : (zeroSet r f).Finite) :
    (euclideanZeroSet r f).Finite := by
  let := hf.fintype
  let : Fintype (euclideanZeroSet r f) := Fintype.ofEquiv (zeroSet r f) (zeroSetEquiv r f)
  exact Set.toFinite _

theorem continuousOn_euclideanMap {r : ℝ} {f : ℂ → ℂ}
    (hf : ContinuousOn f (closedBall 0 r)) :
    ContinuousOn (euclideanMap f) (closedBall 0 r) := by
  apply coordinates.continuous.comp_continuousOn
  apply hf.comp coordinates.symm.continuous.continuousOn
  intro x hx
  simpa only [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map] using hx

theorem differentiableAt_euclideanMap {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) :
    DifferentiableAt ℝ (euclideanMap f) (coordinates z) := by
  apply coordinates.differentiableAt.comp
  have hf' : DifferentiableAt ℝ f (coordinates.symm (coordinates z)) := by
    simpa only [LinearIsometryEquiv.symm_apply_apply] using hf
  exact hf'.comp (coordinates z) coordinates.symm.differentiableAt

theorem fderiv_euclideanMap (f : ℂ → ℂ) (z : ℂ) :
    fderiv ℝ (euclideanMap f) (coordinates z) =
      coordinates.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((fderiv ℝ f z).comp coordinates.symm.toContinuousLinearEquiv.toContinuousLinearMap) := by
  change fderiv ℝ (coordinates.toContinuousLinearEquiv ∘ (f ∘ coordinates.symm.toContinuousLinearEquiv))
    (coordinates z) = _
  rw [ContinuousLinearEquiv.comp_fderiv, ContinuousLinearEquiv.comp_right_fderiv]
  have h : coordinates.symm.toContinuousLinearEquiv (coordinates z) = z :=
    coordinates.symm_apply_apply z
  rw [h]

theorem det_fderiv_euclideanMap (f : ℂ → ℂ) (z : ℂ) :
    (fderiv ℝ (euclideanMap f) (coordinates z)).toLinearMap.det =
      (fderiv ℝ f z).toLinearMap.det := by
  rw [fderiv_euclideanMap]
  change LinearMap.det ((coordinates.toLinearEquiv : ℂ →ₗ[ℝ] E) ∘ₗ
    (fderiv ℝ f z).toLinearMap ∘ₗ (coordinates.symm.toLinearEquiv : E →ₗ[ℝ] ℂ)) = _
  exact LinearMap.det_conj _ coordinates.toLinearEquiv

theorem zeroSign_euclideanMap (f : ℂ → ℂ) (z : ℂ) :
    (SignType.sign (fderiv ℝ (euclideanMap f) (coordinates z)).toLinearMap.det : ℤ) =
      zeroSign f z := by
  rw [det_fderiv_euclideanMap]
  rfl

theorem normalIndex_eq_euclidean_sum (r : ℝ) (f : ℂ → ℂ) :
    normalIndex r f =
      ∑ᶠ p : euclideanZeroSet r f,
        (SignType.sign (fderiv ℝ (euclideanMap f) p.val).toLinearMap.det : ℤ) := by
  unfold normalIndex
  calc
    _ = ∑ᶠ p : zeroSet r f,
        (SignType.sign (fderiv ℝ (euclideanMap f) (zeroSetEquiv r f p).val).toLinearMap.det : ℤ) := by
      apply finsum_congr
      intro p
      exact (zeroSign_euclideanMap f p.val).symm
    _ = _ := finsum_comp_equiv (zeroSetEquiv r f)
      (f := fun p : euclideanZeroSet r f =>
        (SignType.sign (fderiv ℝ (euclideanMap f) p.val).toLinearMap.det : ℤ))

end Poincare4D.ComplexNormalIndex
