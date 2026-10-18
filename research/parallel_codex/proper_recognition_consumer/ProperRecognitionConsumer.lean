import ActualProperEquivalence
import Poincare4D.Endpoints

/-! The actual proper-equivalence construction now consumes the original
problem data. Freedman's Corollary 1.2 is the explicitly unproved recognition
input below; this file neither postulates it as an axiom nor proves it. -/
noncomputable section
set_option autoImplicit false
open Set Metric
open scoped ContinuousMap
namespace Poincare4D.ProperRecognitionConsumer
universe u

/-- Conditional original endpoint, with actual PHE supplied by proved code.
The remaining recognition input includes the deep smoothing/Casson/proper
h-cobordism content; it must still be proved before this solves the problem. -/
theorem poincare_4d_topological_of_proper_recognition
    (recognition : ∀ (P : Type u) [TopologicalSpace P] [T2Space P]
      [SecondCountableTopology P] [ChartedSpace Euclidean4 P]
      (F : C(P,Euclidean4)) (G : C(Euclidean4,P)),
      IsProperMap F → IsProperMap G →
      (∃ (H : (G.comp F).Homotopy (ContinuousMap.id P))
        (K : (F.comp G).Homotopy (ContinuousMap.id Euclidean4)),
        IsProperMap H ∧ IsProperMap K) → Nonempty (P ≃ₜ Euclidean4))
    {M : Type u} [TopologicalSpace M] [T2Space M] [ChartedSpace Euclidean4 M]
    (h : M ≃ₕ Sphere4) : Nonempty (M ≃ₜ Sphere4) := by
  let : CompactSpace M := compactSpace_of_homotopyEquiv_sphere4 h
  let : SecondCountableTopology M := secondCountableTopology_of_homotopyEquiv_sphere4 h
  let q : Sphere4 := ⟨EuclideanSpace.single 0 1,by simp⟩
  let p : M := h.symm q
  let : ChartedSpace Euclidean4 ({p}ᶜ : Set M) :=
    TopologicalSpace.Opens.instChartedSpace (s := ⟨{p}ᶜ,isOpen_compl_singleton⟩)
  obtain ⟨F,G,hF,hG,H,K,hH,hK⟩ :=
    ProperRecognition.exists_proper_homotopy_equivalence_puncture h p
  obtain ⟨e⟩ := recognition ({p}ᶜ : Set M) F G hF hG ⟨H,K,hH,hK⟩
  exact nonempty_homeomorph_sphere_of_euclidean_puncture p e

end Poincare4D.ProperRecognitionConsumer
