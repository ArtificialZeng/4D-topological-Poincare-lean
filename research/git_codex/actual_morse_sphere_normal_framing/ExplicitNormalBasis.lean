import NormalQuotientAlgebra

noncomputable section
set_option autoImplicit false
open Set Function Topology

namespace Poincare4D.ActualMorseSphereNormalFraming

abbrev NormalPlane := EuclideanSpace ℝ (Fin 2)
variable {T V : Type*} [AddCommGroup T] [Module ℝ T] [TopologicalSpace T]
  [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]

/-- Explicit two normal tangent vectors: dT(e_i,0), not abstract vectors
selected from a dimension argument. -/
def normalFrameVector (A : (NormalPlane × T) ≃L[ℝ] V) (i : Fin 2) : V :=
  normalPart A ((EuclideanSpace.basisFun (Fin 2) ℝ) i)

/-- Their classes form an actual normal-quotient basis. -/
def normalQuotientBasis (A : (NormalPlane × T) ≃L[ℝ] V) :
    Module.Basis (Fin 2) ℝ (V ⧸ (tangentPart A).range) :=
  (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.map (normalQuotientEquiv A).symm

theorem normalQuotientBasis_apply (A : (NormalPlane × T) ≃L[ℝ] V) (i : Fin 2) :
    normalQuotientBasis A i=Submodule.Quotient.mk (normalFrameVector A i) := by
  apply (normalQuotientEquiv A).injective
  simp [normalQuotientBasis,normalFrameVector]

theorem quotient_normal_vectors_linearIndependent (A : (NormalPlane × T) ≃L[ℝ] V) :
    LinearIndependent ℝ (fun i : Fin 2 =>
      (Submodule.Quotient.mk (normalFrameVector A i) : V ⧸ (tangentPart A).range)) := by
  simpa only [←normalQuotientBasis_apply A] using (normalQuotientBasis A).linearIndependent

theorem quotient_normal_vectors_span (A : (NormalPlane × T) ≃L[ℝ] V) :
    Submodule.span ℝ (range (fun i : Fin 2 =>
      (Submodule.Quotient.mk (normalFrameVector A i) : V ⧸ (tangentPart A).range)))=⊤ := by
  simpa only [←normalQuotientBasis_apply A] using (normalQuotientBasis A).span_eq

end Poincare4D.ActualMorseSphereNormalFraming
