import NativeRegularTubeSmooth
import Mathlib.LinearAlgebra.Isomorphisms

noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualMorseSphereNormalFraming

variable {E T V : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [AddCommGroup T] [Module ℝ T] [TopologicalSpace T]
  [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]

/-- The actual tangential derivative supplied by the product's zero section. -/
def tangentPart (A : (E × T) ≃L[ℝ] V) : T →L[ℝ] V :=
  A.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ E T)

/-- Explicit normal directions of the genuine product derivative. -/
def normalPart (A : (E × T) ≃L[ℝ] V) : E →L[ℝ] V :=
  A.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ E T)

/-- Normal-coordinate projection, constructed from actual inverse derivative. -/
def normalProjection (A : (E × T) ≃L[ℝ] V) : V →L[ℝ] E :=
  (ContinuousLinearMap.fst ℝ E T).comp A.symm.toContinuousLinearMap

theorem tangentPart_injective (A : (E × T) ≃L[ℝ] V) : Injective (tangentPart A) := by
  intro x y h
  have he : ((0:E),x)=((0:E),y) := A.injective h
  exact congrArg Prod.snd he

@[simp] theorem normalProjection_normalPart (A : (E × T) ≃L[ℝ] V) (x : E) :
    normalProjection A (normalPart A x)=x := by
  change (A.symm (A (x,0))).1=x
  rw [A.symm_apply_apply]

@[simp] theorem normalProjection_tangentPart (A : (E × T) ≃L[ℝ] V) (x : T) :
    normalProjection A (tangentPart A x)=0 := by
  change (A.symm (A (0,x))).1=0
  rw [A.symm_apply_apply]

theorem normalProjection_surjective (A : (E × T) ≃L[ℝ] V) :
    Surjective (normalProjection A) :=
  fun x => ⟨normalPart A x,normalProjection_normalPart A x⟩

theorem normalProjection_ker (A : (E × T) ≃L[ℝ] V) :
    (normalProjection A).ker=(tangentPart A).range := by
  ext v
  constructor
  · intro h
    refine ⟨(A.symm v).2,?_⟩
    change A (0,(A.symm v).2)=v
    have hz : (A.symm v).1=0 := h
    rw [←hz]
    exact A.apply_symm_apply v
  · rintro ⟨t,rfl⟩
    exact normalProjection_tangentPart A t

/-- The TRUE tangent quotient, isomorphic to the normal coordinate vector
space. Constructed from the derivative; desired rank/framing is not input. -/
def normalQuotientEquiv (A : (E × T) ≃L[ℝ] V) :
    (V ⧸ (tangentPart A).range) ≃ₗ[ℝ] E :=
  (Submodule.quotEquivOfEq _ _ (normalProjection_ker A).symm).trans
    ((normalProjection A).toLinearMap.quotKerEquivOfSurjective (normalProjection_surjective A))

@[simp] theorem normalQuotientEquiv_mk (A : (E × T) ≃L[ℝ] V) (v : V) :
    normalQuotientEquiv A (Submodule.Quotient.mk v)=normalProjection A v := by
  rfl

@[simp] theorem normalQuotientEquiv_normalPart (A : (E × T) ≃L[ℝ] V) (x : E) :
    normalQuotientEquiv A (Submodule.Quotient.mk (normalPart A x))=x :=
  normalProjection_normalPart A x

end Poincare4D.ActualMorseSphereNormalFraming
