import Instances
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.TriadContractR3
open DifferentialGeometry.Topology CompactTriadInterface
variable {A B X L U : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace X]
  [TopologicalSpace L] [TopologicalSpace U] [ChartedSpace H X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) L]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U]
example (T : OneTriad A B X L U) : (canonicalExport T).map = incidence T.homology := rfl
example (T : OneTriad A B X L U) (j : Fin T.filtration.three) :
    (T.threeTrace j).Nonempty := T.threeTrace_nonempty j
example {F : Faces X} {D : Filtration (A := A) (B := B) F}
    (R : Regular D) (j : Fin D.three) (q : Handle 3)
    (hf : q ∈ Foot 3) (hg : q ∈ FreeFace 3)
    (h : ∀ x, (R.middle x).val = D.threeLayer.inclusion x) : False := by
  apply predecessor_transport R j q hf hg
  exact (h _).trans (D.threeLayer.seam (j,⟨q,hf⟩)).symm
example : Nonempty (OneTriad NoHandles.X NoHandles.X NoHandles.X Sphere4 Sphere4) :=
  ProductInstance.noHandles_nonempty
end Poincare4D.TriadContractR3
