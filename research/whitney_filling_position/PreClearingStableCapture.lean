import PreClearingBoundaryCapture
import StableInteriorCapture

/-! Actual boundary bands give a stable compact core before any clearing.
The open perturbation region and tolerance are constructed from the original
map; exact agreement is needed only outside this smaller interior region. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.WhitneyFillingPosition
open Set Filter Metric Topology Function
open WhitneyBoundaryConsumer WhitneyBoundaryConsumer.HalfDiskParameter
open WhitneyBoundaryRealization CleanArcRealization
open scoped ContDiff Manifold
attribute [local instance 1001] NormedAddCommGroup.toAddCommGroup NormedSpace.toModule AddCommGroup.toAddCommMonoid

theorem exists_preclearing_stable_capture
    {H N : Type*} [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]
    {I : ModelWithCorners ℝ Plane H}
    (f : N → FourSpace) (hf : IsClosedMap f)
    (a : PartialDiffeomorph I 𝓘(ℝ,Plane) N Plane ∞)
    {δ χ S : Plane → FourSpace}
    (hδ : ContDiff ℝ ∞ δ) (hχ : ContDiff ℝ ∞ χ) (hS : ContDiff ℝ ∞ S)
    (hmclean : ∀ t∈Icc (-1 : ℝ) 1,LinearIndependent ℝ (boundaryColumns δ χ t))
    (hsclean : ∀ t∈Icc (-1 : ℝ) 1,LinearIndependent ℝ (boundaryColumns (δ ∘ UpperArc.radial) S t))
    (hpm : 0 < volumeCovector (boundaryColumns δ χ (-1)) (fderiv ℝ S (-1 : Plane) Complex.I))
    (hpp : 0 < volumeCovector (boundaryColumns δ χ 1) (fderiv ℝ S (1 : Plane) Complex.I))
    (htarget : ∀ t∈Icc (-1 : ℝ) 1,(t : Plane)∈a.target)
    (hformula : ∀ u∈a.target,S u=f (a.symm u))
    (J : Set ℝ) (hJ : IsOpen J) (hIJ : Icc (-1 : ℝ) 1⊆J)
    (hshared : ∀ t∈J,S (t : Plane)=δ (UpperArc.circle t))
    (hfull : ∀ t∈Icc (-1 : ℝ) 1,∀ x : N,f x=δ (UpperArc.circle t) → x∈a.source ∧ a x=(t : Plane))
    (hdiam : ∀ t∈Ioo (-1 : ℝ) 1,δ (t : Plane)∉range f)
    (d : Plane → FourSpace) (Jd : Set Plane) (hJd : IsOpen Jd)
    (hΓJ : halfBoundary ⊆ Jd) (hagree : EqOn d δ Jd) (hd : Continuous d) :
    ∃ K W : Set Plane, ∃ η : ℝ,
      IsCompact K ∧ IsOpen W ∧ K ⊆ W ∧ W ⊆ openHalfDisk ∧ 0 < η ∧
      ∀ g : Plane → FourSpace,
        (∀ z ∈ openHalfDisk, dist (g z) (d z) < η) → EqOn g d Wᶜ →
        ∀ z ∈ openHalfDisk, g z ∈ range f → z ∈ K := by
  obtain ⟨_,K₀,_,_,_,hK₀,hK₀U,_,hcapture,_⟩ :=
    exists_preclearing_boundary_capture f hf a hδ hχ hS hmclean hsclean hpm hpp
      htarget hformula J hJ hIJ hshared hfull hdiam d Jd hJd hΓJ hagree
  have hclosed : IsClosed (range f) := by
    simpa only [image_univ] using hf univ isClosed_univ
  obtain ⟨K,W,η,hK,hW,_,hKW,hWU,hη,hstable⟩ :=
    CoreReembedding.StableInteriorCapture.exists_stable_interior_capture
      d hd (range f) hclosed hK₀ isOpen_openHalfDisk hK₀U hcapture
  exact ⟨K,W,η,hK,hW,hKW,hWU,hη,hstable⟩

end Poincare4D.WhitneyFillingPosition
