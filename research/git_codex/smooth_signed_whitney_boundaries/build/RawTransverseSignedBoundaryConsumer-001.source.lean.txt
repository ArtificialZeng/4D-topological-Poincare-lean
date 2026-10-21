import TransverseSignedBoundaries

noncomputable section
set_option autoImplicit false
open Set Function Topology Metric
open scoped Manifold ContDiff unitInterval BigOperators
namespace Poincare4D.SmoothSignedWhitneyBoundaries
open CleanSphereArcs WhiskeredWhitney ActualWhitneyCircle SignedWhitneyFillings
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))=2+1) := ⟨by simp⟩
variable (X : Type) [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    [T2Space X] [IsManifold (𝓡∂ 4) ∞ X]

/-- Raw expanded original-input consumer, with the smooth constituent
extensions, original source lifts, and exact disk boundary all exposed. -/
theorem actualTransverseSmoothSignedBoundaryConsumer
    (f g : C(SphereTwo,X)) (hf : Injective f) (hg : Injective g)
    (hfs : ContMDiff (𝓡 2) (𝓡∂ 4) ∞ f) (hgs : ContMDiff (𝓡 2) (𝓡∂ 4) ∞ g)
    (hfr : ∀ x, Injective (mfderiv (𝓡 2) (𝓡∂ 4) f x))
    (hgr : ∀ x, Injective (mfderiv (𝓡 2) (𝓡∂ 4) g x))
    (htrans : ∀ a b (h : f a=g b), SphereMeetTransverseAt (𝓡∂ 4) f g a b h)
    (hfinite : (range f ∩ range g).Finite) (W : SheetWhiskers f g)
    (sign : ActualIntersection f g → ℤ) (hsign : ∀ x, sign x=1 ∨ sign x= -1)
    (hzero : let _ := hfinite.fintype
      ∑ x : ActualIntersection f g, Finsupp.single (actualIntersectionLabel W x) (sign x)=
        (0 : FundamentalGroup X W.base →₀ ℤ)) :
    ∃ mate : ActualIntersection f g ≃ ActualIntersection f g,
      Involutive mate ∧ (∀ x, mate x≠x) ∧
      (∀ x, actualIntersectionLabel W (mate x)=actualIntersectionLabel W x) ∧
      (∀ x, sign (mate x)= -sign x) ∧
      (∀ x, ∃! p : PositiveIndex sign, x=p.val ∨ x=mate p.val) ∧
      ∃ (A : PositiveIndex sign → CleanArcPair X)
        (α β : PositiveIndex sign → ℝ → X) (Γ Δ : PositiveIndex sign → ℝ → SphereTwo)
        (D : PositiveIndex sign → C(ClosedDisk,X)),
        (∀ p, ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ (α p)) ∧
        (∀ p, ContMDiff 𝓘(ℝ,ℝ) (𝓡∂ 4) ∞ (β p)) ∧
        (∀ p t, t∈Icc (0:ℝ) 1 → Injective (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) (α p) t)) ∧
        (∀ p t, t∈Icc (0:ℝ) 1 → Injective (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) (β p) t)) ∧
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
        Pairwise (fun p q => Disjoint (range (circleMap (A p))) (range (circleMap (A q)))) ∧
        (∀ p,
          (∃ (hα : α p 0=p.val.val) (hβ : β p 0=p.val.val),
            TransverseSphereIntersections.equalTangentFiber (𝓡∂ 4) hα
              (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) (α p) 0 (1:ℝ))≠0 ∧
            TransverseSphereIntersections.equalTangentFiber (𝓡∂ 4) hβ
              (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) (β p) 0 (1:ℝ))≠0 ∧
            LinearIndependent ℝ ![
              TransverseSphereIntersections.equalTangentFiber (𝓡∂ 4) hα
                (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) (α p) 0 (1:ℝ)),
              TransverseSphereIntersections.equalTangentFiber (𝓡∂ 4) hβ
                (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) (β p) 0 (1:ℝ))]) ∧
          (∃ (hα : α p 1=(mate p.val).val) (hβ : β p 1=(mate p.val).val),
            TransverseSphereIntersections.equalTangentFiber (𝓡∂ 4) hα
              (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) (α p) 1 (1:ℝ))≠0 ∧
            TransverseSphereIntersections.equalTangentFiber (𝓡∂ 4) hβ
              (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) (β p) 1 (1:ℝ))≠0 ∧
            LinearIndependent ℝ ![
              TransverseSphereIntersections.equalTangentFiber (𝓡∂ 4) hα
                (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) (α p) 1 (1:ℝ)),
              TransverseSphereIntersections.equalTangentFiber (𝓡∂ 4) hβ
                (mfderiv 𝓘(ℝ,ℝ) (𝓡∂ 4) (β p) 1 (1:ℝ))])) := by
  obtain ⟨mate,hi,hfixed,hlabel,hreverse,hrep,A,D,hfamily,hcircles,hcorners⟩ :=
    transverseSmoothSignedBoundaryTarget_holds X f g hf hg hfs hgs hfr hgr htrans hfinite W sign hsign hzero
  exact ⟨mate,hi,hfixed,hlabel,hreverse,hrep,(fun p => (A p).smooth.pair),
    (fun p => (A p).smooth.leftExtension),(fun p => (A p).smooth.rightExtension),
    (fun p => (A p).leftSource),(fun p => (A p).rightSource),D,
    (fun p => (A p).smooth.left_smooth),(fun p => (A p).smooth.right_smooth),
    (fun p => (A p).smooth.left_regular),(fun p => (A p).smooth.right_regular),
    (fun p => (A p).smooth.left_agrees),(fun p => (A p).smooth.right_agrees),
    (fun p => (A p).left_source_smooth),(fun p => (A p).right_source_smooth),
    (fun p => (A p).left_factor),(fun p => (A p).right_factor),hfamily,hcircles,hcorners⟩

end Poincare4D.SmoothSignedWhitneyBoundaries

#print axioms Poincare4D.SmoothSignedWhitneyBoundaries.actualTransverseSmoothSignedBoundaryConsumer
