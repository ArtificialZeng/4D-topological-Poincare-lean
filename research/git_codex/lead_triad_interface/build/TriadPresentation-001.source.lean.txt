import TriadPresentationTarget

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.CompactTriadInterface
open DifferentialGeometry.Topology OriginalCountableMorseDecomposition
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]

/-- Retain the SAME filtration, homology maps, marked tubes and class lift. -/
def ActualRelativePresentation.toSpheres {U : Opens P} {R : OriginalRealization U}
    (A : ActualRelativePresentation R) : RevisedSphereRecord A.filtration A.homology :=
  ⟨A.middle, A.classes⟩

theorem triadSphereProjectionTarget_holds : triadSphereProjectionTarget := by
  intro P _ _ _ _ U R A
  exact ⟨A.toSpheres, rfl, rfl⟩

omit [T2Space P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
theorem relativeClassLift_unique {U : Opens P} {Z : CompactTriad U}
    {D : RelativeFiltration Z} {H : HandleHomology D} (L K : RelativeClassLift H) :
    L.classes = K.classes := by
  ext c
  apply L.faithful
  exact (L.square c).trans (K.square c).symm

omit [T2Space P] [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
theorem boundary_is_incidence {U : Opens P} {Z : CompactTriad U}
    {D : RelativeFiltration Z} {H : HandleHomology D} (S : RevisedSphereRecord D H) :
    S.boundary = incidence H := rfl

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
theorem ascending_isClosedEmbedding {U : Opens P} {Z : CompactTriad U}
    {D : RelativeFiltration Z} {H : HandleHomology D} (S : RevisedSphereRecord D H)
    (j : Fin D.two) : IsClosedEmbedding (S.ascending j) := by
  apply (S.ascending j).continuous.isClosedEmbedding
  intro s t h
  exact congrArg Prod.fst ((S.marks.ascending_emb j).injective h)

omit [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] in
theorem descending_isClosedEmbedding {U : Opens P} {Z : CompactTriad U}
    {D : RelativeFiltration Z} {H : HandleHomology D} (S : RevisedSphereRecord D H)
    (j : Fin D.three) : IsClosedEmbedding (S.descending j) := by
  apply (S.descending j).continuous.isClosedEmbedding
  intro s t h
  exact congrArg Prod.fst ((S.marks.descending_emb j).injective h)

end Poincare4D.CompactTriadInterface
#print axioms Poincare4D.CompactTriadInterface.triadSphereProjectionTarget_holds
#print axioms Poincare4D.CompactTriadInterface.relativeClassLift_unique
