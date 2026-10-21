import SmoothSignedBoundaries

noncomputable section
set_option autoImplicit false
open Set Function Topology Metric
open scoped Manifold ContDiff unitInterval BigOperators
namespace Poincare4D.SmoothSignedWhitneyBoundaries
open CleanSphereArcs WhiskeredWhitney ActualWhitneyCircle SignedWhitneyFillings
universe u v w
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))=2+1) := ⟨by simp⟩
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type v} [TopologicalSpace H] (J : ModelWithCorners ℝ E H)
    (V : Type w) [TopologicalSpace V] [ChartedSpace H V] [T2Space V] [IsManifold J ∞ V]

/-- Raw expanded original-input consumer, with the smooth constituent
extensions, original source lifts, and exact disk boundary all exposed. -/
theorem actualSmoothSignedBoundaryConsumer
    (f g : C(SphereTwo,V)) (hf : Injective f) (hg : Injective g)
    (hfs : ContMDiff (𝓡 2) J ∞ f) (hgs : ContMDiff (𝓡 2) J ∞ g)
    (hfr : ∀ x, Injective (mfderiv (𝓡 2) J f x))
    (hgr : ∀ x, Injective (mfderiv (𝓡 2) J g x))
    (hfinite : (range f ∩ range g).Finite) (W : SheetWhiskers f g)
    (sign : ActualIntersection f g → ℤ) (hsign : ∀ x, sign x=1 ∨ sign x= -1)
    (hzero : let _ := hfinite.fintype
      ∑ x : ActualIntersection f g, Finsupp.single (actualIntersectionLabel W x) (sign x)=
        (0 : FundamentalGroup V W.base →₀ ℤ)) :
    ∃ mate : ActualIntersection f g ≃ ActualIntersection f g,
      Involutive mate ∧ (∀ x, mate x≠x) ∧
      (∀ x, actualIntersectionLabel W (mate x)=actualIntersectionLabel W x) ∧
      (∀ x, sign (mate x)= -sign x) ∧
      (∀ x, ∃! p : PositiveIndex sign, x=p.val ∨ x=mate p.val) ∧
      ∃ (A : PositiveIndex sign → CleanArcPair V)
        (α β : PositiveIndex sign → ℝ → V) (Γ Δ : PositiveIndex sign → ℝ → SphereTwo)
        (D : PositiveIndex sign → C(ClosedDisk,V)),
        (∀ p, ContMDiff 𝓘(ℝ,ℝ) J ∞ (α p)) ∧
        (∀ p, ContMDiff 𝓘(ℝ,ℝ) J ∞ (β p)) ∧
        (∀ p t, t∈Icc (0:ℝ) 1 → Injective (mfderiv 𝓘(ℝ,ℝ) J (α p) t)) ∧
        (∀ p t, t∈Icc (0:ℝ) 1 → Injective (mfderiv 𝓘(ℝ,ℝ) J (β p) t)) ∧
        (∀ p (t : unitInterval), (A p).left t=α p (t:ℝ)) ∧
        (∀ p (t : unitInterval), (A p).right t=β p (t:ℝ)) ∧
        (∀ p, ContMDiff 𝓘(ℝ,ℝ) (𝓡 2) ∞ (Γ p)) ∧
        (∀ p, ContMDiff 𝓘(ℝ,ℝ) (𝓡 2) ∞ (Δ p)) ∧
        (∀ p, α p=f ∘ Γ p) ∧ (∀ p, β p=g ∘ Δ p) ∧
        (∀ p,
          ((A p).left 0=p.val.val ∧ (A p).left 1=(mate p.val).val ∧
           (A p).right 0=p.val.val ∧ (A p).right 1=(mate p.val).val ∧
           (∀ t, (A p).left t∈range f) ∧ (∀ t, (A p).right t∈range g) ∧
           (∀ t, t≠0 → t≠1 → (A p).left t∉range f ∩ range g) ∧
           (∀ t, t≠0 → t≠1 → (A p).right t∉range f ∩ range g)) ∧
          IsClosedEmbedding (circleMap (A p)) ∧
          ∀ z : Circle, D p ⟨z.val,sphere_subset_closedBall z.property⟩=circleMap (A p) z) ∧
        Pairwise (fun p q => Disjoint (range (circleMap (A p))) (range (circleMap (A q)))) := by
  obtain ⟨mate,hi,hfixed,hlabel,hreverse,hrep,A,D,hfamily,hcircles⟩ :=
    smoothSignedBoundaryTarget_holds J V f g hf hg hfs hgs hfr hgr hfinite W sign hsign hzero
  exact ⟨mate,hi,hfixed,hlabel,hreverse,hrep,(fun p => (A p).smooth.pair),
    (fun p => (A p).smooth.leftExtension),(fun p => (A p).smooth.rightExtension),
    (fun p => (A p).leftSource),(fun p => (A p).rightSource),D,
    (fun p => (A p).smooth.left_smooth),(fun p => (A p).smooth.right_smooth),
    (fun p => (A p).smooth.left_regular),(fun p => (A p).smooth.right_regular),
    (fun p => (A p).smooth.left_agrees),(fun p => (A p).smooth.right_agrees),
    (fun p => (A p).left_source_smooth),(fun p => (A p).right_source_smooth),
    (fun p => (A p).left_factor),(fun p => (A p).right_factor),hfamily,hcircles⟩

end Poincare4D.SmoothSignedWhitneyBoundaries

#print axioms Poincare4D.SmoothSignedWhitneyBoundaries.actualSmoothSignedBoundaryConsumer
