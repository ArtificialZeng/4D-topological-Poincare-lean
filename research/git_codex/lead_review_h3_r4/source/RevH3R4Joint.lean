import H3SanityR4
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap BigOperators
namespace Poincare4D.H3.RevH3R4Joint
open Poincare4D.H2R5 (BlueprintR21)
open Section10Skeleton H2R5Port H2R5PortBridge OriginalCountableMorseDecomposition
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {O : H1.H1Output R} {B : BlueprintR21 O}

-- This weakening is admitted by the formal joint record, as the author discloses.
def eraseComparison (Q : JointExportR4 B) : JointExportR4 B :=
  { Q with compare3 := 0, compare2 := 0, compare_d := by intro b; simp }

theorem erased_d (Q : JointExportR4 B) (b : Handle B.core →₀ ℤ) :
    (relativeComplexR4 U).d 3 2 ((eraseComparison Q).compare3 b) =
      (eraseComparison Q).compare2 ((eraseComparison Q).globalD b) :=
  (eraseComparison Q).compare_d b

example : IncidenceSupportR4 (fun i : ℕ => ({Sum.inl i} : Set (ℕ ⊕ ℕ)))
    (fun i => {Sum.inr i}) (fun i => i % 2 = 1) SanityR4.identityIncR4 :=
  SanityR4.identity_supportR4
example : SanityR4.identityIncR4 (Sum.inr 0) (Sum.inl 0) = 1 := SanityR4.even_identity_signR4
example : SanityR4.identityIncR4 (Sum.inl 1) (Sum.inr 1) = 1 := SanityR4.odd_identity_signR4
end Poincare4D.H3.RevH3R4Joint
#print axioms Poincare4D.H3.RevH3R4Joint.eraseComparison
#print axioms Poincare4D.H3.joint_evenR4
#print axioms Poincare4D.H3.SanityR4.identity_supportR4
