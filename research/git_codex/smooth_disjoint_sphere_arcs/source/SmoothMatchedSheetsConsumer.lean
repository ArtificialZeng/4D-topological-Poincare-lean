import SmoothMatchedSheets

noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped Manifold ContDiff unitInterval
namespace Poincare4D.SmoothDisjointSphereArcs
open CleanSphereArcs ActualWhitneyCircle
universe u v w
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))=2+1) := ⟨by simp⟩
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type v} [TopologicalSpace H] (J : ModelWithCorners ℝ E H)
    (V : Type w) [TopologicalSpace V] [ChartedSpace H V]
    [T2Space V] [IsManifold J ∞ V]

/-- Expanded original-input consumer: even the smooth-extension output is
expanded here, so no presumed smooth boundary success is an input. -/
theorem actualSmoothMatchedSheetsConsumer
    (f g : C(SphereTwo,V)) (hf : Injective f) (hg : Injective g)
    (hfs : ContMDiff (𝓡 2) J ∞ f) (hgs : ContMDiff (𝓡 2) J ∞ g)
    (hfr : ∀ x, Injective (mfderiv (𝓡 2) J f x))
    (hgr : ∀ x, Injective (mfderiv (𝓡 2) J g x))
    (hfinite : (range f ∩ range g).Finite)
    (mate : ↥(range f ∩ range g : Set V) → ↥(range f ∩ range g : Set V))
    (hm : Involutive mate) (hn : ∀ x, mate x≠x) :
    ∃ R : Set ↥(range f ∩ range g : Set V),
      (∀ x, (x∈R ∨ mate x∈R) ∧ ¬(x∈R ∧ mate x∈R)) ∧
      ∃ A : R → CleanArcPair V, ∃ α β : R → ℝ → V,
        (∀ i, ContMDiff 𝓘(ℝ,ℝ) J ∞ (α i)) ∧
        (∀ i, ContMDiff 𝓘(ℝ,ℝ) J ∞ (β i)) ∧
        (∀ i t, t∈Icc (0:ℝ) 1 → Injective (mfderiv 𝓘(ℝ,ℝ) J (α i) t)) ∧
        (∀ i t, t∈Icc (0:ℝ) 1 → Injective (mfderiv 𝓘(ℝ,ℝ) J (β i) t)) ∧
        (∀ i (t : unitInterval), (A i).left t=α i (t:ℝ)) ∧
        (∀ i (t : unitInterval), (A i).right t=β i (t:ℝ)) ∧
        (∀ i,
          (A i).left 0=i.val.val ∧ (A i).left 1=(mate i.val).val ∧
          (A i).right 0=i.val.val ∧ (A i).right 1=(mate i.val).val ∧
          (∀ t, (A i).left t∈range f) ∧ (∀ t, (A i).right t∈range g) ∧
          (∀ t, t≠0 → t≠1 → (A i).left t∉range f ∩ range g) ∧
          (∀ t, t≠0 → t≠1 → (A i).right t∉range f ∩ range g)) ∧
        Pairwise (fun i j => Disjoint
          (range (A i).left ∪ range (A i).right)
          (range (A j).left ∪ range (A j).right)) := by
  obtain ⟨R,horbit,A,hA,hdisj⟩ :=
    smoothOriginalSheetsTarget_holds J V f g hf hg hfs hgs hfr hgr hfinite mate hm hn
  exact ⟨R,horbit,(fun i => (A i).pair),(fun i => (A i).leftExtension),
    (fun i => (A i).rightExtension),(fun i => (A i).left_smooth),
    (fun i => (A i).right_smooth),(fun i => (A i).left_regular),
    (fun i => (A i).right_regular),(fun i => (A i).left_agrees),
    (fun i => (A i).right_agrees),hA,hdisj⟩

end Poincare4D.SmoothDisjointSphereArcs

#print axioms Poincare4D.SmoothDisjointSphereArcs.actualSmoothMatchedSheetsConsumer
