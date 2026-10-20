/-
DS-089: paired derivative equivalence for transverse sphere intersections.

Given injective real-linear derivatives `A : E →L[ℝ] G`, `B : F →L[ℝ] G`
whose actual ranges are complementary, the difference map
`(x, y) ↦ A x - B y` is an actual continuous linear equivalence `E × F ≃L[ℝ] G`.
This is the finite-dimensional linear-algebra prerequisite for the inverse
function theorem consumer; no manifold, Whitney, determinant or rank input is
used, and no inverse equivalence is assumed.
-/
import Mathlib.Topology.Algebra.Module.FiniteDimension

noncomputable section

set_option autoImplicit false

open Function

namespace Poincare4D.TransverseSphereIntersections

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The actual difference map `(x, y) ↦ A x - B y` on the product source. -/
def pairedDerivative (A : E →L[ℝ] G) (B : F →L[ℝ] G) : E × F →L[ℝ] G :=
  A.comp (ContinuousLinearMap.fst ℝ E F) - B.comp (ContinuousLinearMap.snd ℝ E F)

@[simp]
theorem pairedDerivative_apply (A : E →L[ℝ] G) (B : F →L[ℝ] G) (p : E × F) :
    pairedDerivative A B p = A p.1 - B p.2 :=
  rfl

/-- The genuine bijective-difference lemma: injective derivatives with complementary
actual ranges make `(x, y) ↦ A x - B y` bijective. Injectivity uses only
`A.range ⊓ B.range = ⊥`; surjectivity uses only `A.range ⊔ B.range = ⊤`.
No desired inverse, determinant, rank or equivalence is assumed. -/
theorem pairedDerivative_bijective (A : E →L[ℝ] G) (B : F →L[ℝ] G)
    (hA : Injective A) (hB : Injective B) (hAB : IsCompl A.range B.range) :
    Bijective (pairedDerivative A B) := by
  constructor
  · intro p q hpq
    have hEq : A (p.1 - q.1) = B (p.2 - q.2) := by
      have h := hpq
      simp only [pairedDerivative_apply] at h
      have h' : A p.1 - A q.1 = B p.2 - B q.2 :=
        sub_eq_sub_iff_sub_eq_sub.mp h
      simpa only [map_sub] using h'
    have hmemA : A (p.1 - q.1) ∈ A.range := ⟨p.1 - q.1, rfl⟩
    have hmemB : A (p.1 - q.1) ∈ B.range := by
      rw [hEq]
      exact ⟨p.2 - q.2, rfl⟩
    have hzero : A (p.1 - q.1) = 0 :=
      Submodule.disjoint_def.mp hAB.disjoint _ hmemA hmemB
    have hzeroB : B (p.2 - q.2) = 0 := by
      rw [← hEq]
      exact hzero
    have hp : p.1 - q.1 = 0 := hA (by simpa using hzero)
    have hq : p.2 - q.2 = 0 := hB (by simpa using hzeroB)
    exact Prod.ext (sub_eq_zero.mp hp) (sub_eq_zero.mp hq)
  · intro w
    have hw : w ∈ A.range ⊔ B.range := by
      rw [hAB.sup_eq_top]
      exact Submodule.mem_top
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hw
    obtain ⟨x, rfl⟩ := ha
    obtain ⟨y, rfl⟩ := hb
    refine ⟨(x, -y), ?_⟩
    simpa [pairedDerivative_apply] using hab

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- The paired derivative as an actual continuous linear equivalence, built from the
actual transverse derivative data and the genuine bijective-difference lemma. This is
the object consumed by the finite-dimensional inverse function theorem. -/
noncomputable def pairedDerivativeEquiv [FiniteDimensional ℝ G] (A : E →L[ℝ] G)
    (B : F →L[ℝ] G)
    (hA : Injective A) (hB : Injective B) (hAB : IsCompl A.range B.range) :
    (E × F) ≃L[ℝ] G :=
  (LinearEquiv.ofBijective (pairedDerivative A B).toLinearMap
    (pairedDerivative_bijective A B hA hB hAB)).toContinuousLinearEquiv

/-- Exact application of the equivalence: on every `(x, y)` it is `A x - B y`. -/
@[simp]
theorem pairedDerivativeEquiv_apply [FiniteDimensional ℝ G] (A : E →L[ℝ] G)
    (B : F →L[ℝ] G)
    (hA : Injective A) (hB : Injective B) (hAB : IsCompl A.range B.range)
    (p : E × F) :
    pairedDerivativeEquiv A B hA hB hAB p = A p.1 - B p.2 :=
  rfl

end Poincare4D.TransverseSphereIntersections
