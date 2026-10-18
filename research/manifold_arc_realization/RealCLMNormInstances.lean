import Mathlib.Analysis.Normed.Operator.NormedSpace

/-! Explicit real-linear specializations of existing Mathlib instances.
These merely expose the existing instances without a semilinear ring-hom
unification metavariable in deeply nested continuous-linear-map spaces. -/
noncomputable section
namespace Poincare4D.ManifoldArcRealization.Compatibility
instance (priority := 1100) realCLMNormedAddCommGroup
    {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] :
    NormedAddCommGroup (A →L[ℝ] B) := ContinuousLinearMap.toNormedAddCommGroup
instance (priority := 1100) realCLMSeminormedAddCommGroup
    {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] :
    SeminormedAddCommGroup (A →L[ℝ] B) :=
  (realCLMNormedAddCommGroup (A:=A) (B:=B)).toSeminormedAddCommGroup
instance (priority := 1100) realCLMNormedSpace
    {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] :
    NormedSpace ℝ (A →L[ℝ] B) := ContinuousLinearMap.toNormedSpace
instance (priority := 1100) realCLMModule
    {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] :
    Module ℝ (A →L[ℝ] B) := (realCLMNormedSpace (A:=A) (B:=B)).toModule
instance (priority := 1100) realCLMAddCommMonoid
    {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] :
    AddCommMonoid (A →L[ℝ] B) := (realCLMNormedAddCommGroup (A:=A) (B:=B)).toAddCommMonoid
instance (priority := 1100) realCLMAddCommGroup
    {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] :
    AddCommGroup (A →L[ℝ] B) := (realCLMNormedAddCommGroup (A:=A) (B:=B)).toAddCommGroup
instance (priority := 1100) realCLMTopologicalSpace
    {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] :
    TopologicalSpace (A →L[ℝ] B) :=
  (realCLMNormedAddCommGroup (A:=A) (B:=B)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
end Poincare4D.ManifoldArcRealization.Compatibility
