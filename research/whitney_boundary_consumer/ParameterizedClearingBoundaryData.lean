import ClearedBoundaryTransfer
import HalfDiskClearingInputs

/-! Consume the concrete unit-disk to half-disk source map in the actual
clearing-to-Whitney construction. Neither boundary nor interior image
comparisons are assumed: both follow from the proved whole source map. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.WhitneyBoundaryConsumer
open Set Filter Metric Topology Function
open WhitneyBoundaryRealization CleanArcRealization
open CoreReembedding CoreReembedding.FiniteFamilyDiskClearing
open CoreReembedding.BoundaryWhitneyMove CoreReembedding.FiniteWhitneyCancellation
open scoped ContDiff Manifold
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup NormedSpace.toModule AddCommGroup.toAddCommMonoid

theorem exists_boundaryData_and_move_of_parameterized_clearing
    {ι N X : Type*} [Fintype ι]
    [TopologicalSpace N] [T2Space N] [ChartedSpace Plane N]
    [TopologicalSpace X] [T2Space X]
    (δ : ι → Plane → FourSpace) (E : ι → Set Plane) (q : ι → Plane) (i₀ : ι)
    (f k : C(N,FourSpace)) (hk : FamilyPosition k δ E q)
    (hclear : ∀ i,Disjoint (range k) (δ i '' ball (0 : Plane) 1))
    (hboundaryAgreement : BoundaryAgreement f k δ)
    (a : PartialDiffeomorph 𝓘(ℝ,Plane) 𝓘(ℝ,Plane) N Plane ∞)
    (g : C(X,FourSpace)) (b : OpenPartialHomeomorph X Plane)
    (σ χ T : Plane → FourSpace)
    (hσ : ContDiff ℝ ∞ σ) (hχ : ContDiff ℝ ∞ χ) (hT : ContDiff ℝ ∞ T)
    (hmclean : ∀ t∈Icc (-1 : ℝ) 1,LinearIndependent ℝ (boundaryColumns σ χ t))
    (hsclean : ∀ t∈Icc (-1 : ℝ) 1,
      LinearIndependent ℝ (boundaryColumns (σ ∘ UpperArc.radial) T t))
    (hpm : 0 < volumeCovector (boundaryColumns σ χ (-1)) (fderiv ℝ T (-1 : Plane) Complex.I))
    (hpp : 0 < volumeCovector (boundaryColumns σ χ 1) (fderiv ℝ T (1 : Plane) Complex.I))
    (hatarget : ∀ t∈Icc (-1 : ℝ) 1,(t : Plane)∈a.target)
    (haformula : ∀ u∈a.target,T u=f (a.symm u))
    (Ja : Set ℝ) (hJa : IsOpen Ja) (hIJa : Icc (-1 : ℝ) 1⊆Ja)
    (hashared : ∀ t∈Ja,T (t : Plane)=σ (UpperArc.circle t))
    (hafull : ∀ t∈Icc (-1 : ℝ) 1,∀ x : N,
      f x=σ (UpperArc.circle t) → x∈a.source ∧ a x=(t : Plane))
    (hdiam : ∀ t∈Ioo (-1 : ℝ) 1,σ (t : Plane)∉range f)
    (hbtarget : ∀ t∈Icc (-1 : ℝ) 1,(t : Plane)∈b.target)
    (hbformula : ∀ u∈b.target,χ u=g (b.symm u))
    (Jb : Set ℝ) (hJb : IsOpen Jb) (hIJb : Icc (-1 : ℝ) 1⊆Jb)
    (hbshared : ∀ t∈Jb,χ (t : Plane)=σ (t : Plane))
    (d : C(Plane,FourSpace)) (J : Set Plane) (hJ : IsOpen J)
    (hΓJ : halfBoundary⊆J) (hagree : EqOn d σ J)
    (hparam : δ i₀=(d ∘ HalfDiskParameter.phi)) :
    ∃ D : BoundaryData (range k) g,
      (∀ z : Base D.η,D.disk z=d z.val) ∧ range D.patch⊆b.source ∧
      ∃ C : Set X,IsCompact C ∧ C⊆range D.patch ∧ ∃ G : C(ℝ × X,FourSpace),
        (∀ t x,t≤0 → G (t,x)=g x) ∧
        (∀ t x,x∉C → G (t,x)=g x) ∧
        (∀ t x,1≤t → G (t,x)=G (1,x)) ∧
        ∀ x,G (1,x)∈range k ↔ x∉range D.patch ∧ g x∈range k := by
  obtain ⟨hboundaryImage,hinteriorImage⟩ :=
    HalfDiskParameter.boundary_and_interior_images d σ J hΓJ hagree
  apply exists_boundaryData_and_move_of_family_clearing δ E q i₀ f k hk hclear
    hboundaryAgreement a g b σ χ T hσ hχ hT hmclean hsclean hpm hpp
    hatarget haformula Ja hJa hIJa hashared hafull hdiam hbtarget hbformula
    Jb hJb hIJb hbshared d J hJ hΓJ hagree
  · simpa only [hparam] using hboundaryImage
  · simpa only [hparam] using hinteriorImage

end Poincare4D.WhitneyBoundaryConsumer
