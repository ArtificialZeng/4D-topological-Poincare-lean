import SmoothPlanarNetwork

noncomputable section
set_option autoImplicit false
open Set Function Topology Metric
open scoped Manifold ContDiff
namespace Poincare4D.SmoothDisjointSphereArcs
open CleanSphereArcs
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))=2+1) := ⟨by simp⟩

/-- Smooth regular simultaneous extensions on the actual sphere. In fact the
entire real-line images are disjoint and their derivatives are injective. -/
theorem smooth_sphere_network {Idx : Type*} [Fintype Idx]
    (e : Idx ⊕ Idx → SphereTwo) (he : Injective e) :
    ∃ γ : Idx → ℝ → SphereTwo,
      (∀ i, ContMDiff 𝓘(ℝ,ℝ) (𝓡 2) ∞ (γ i)) ∧
      (∀ i t, Injective (mfderiv 𝓘(ℝ,ℝ) (𝓡 2) (γ i) t)) ∧
      (∀ i, Injective (γ i)) ∧
      (∀ i, γ i 0=e (Sum.inl i)) ∧ (∀ i, γ i 1=e (Sum.inr i)) ∧
      Pairwise (fun i j => Disjoint (range (γ i)) (range (γ j))) := by
  classical
  let _ : Infinite SphereTwo := sphereTwo_infinite
  obtain ⟨p,hp⟩ := (finite_range e).exists_notMem
  have hep : ∀ z, e z≠p := fun z hz => hp ⟨z,hz⟩
  let a : Idx ⊕ Idx → Plane := fun z => sphereChartForward p (e z)
  have ha : Injective a := by
    intro z w hzw
    apply he
    exact (sphereChart_inverse_forward p (e z) (hep z)).symm.trans
      ((congrArg (sphereChartInverse p) hzw).trans
        (sphereChart_inverse_forward p (e w) (hep w)))
  obtain ⟨δ,hδsm,hδreg,hδinj,hδ0,hδ1,hδdisj⟩ := smooth_planar_network a ha
  let γ : Idx → ℝ → SphereTwo := fun i => sphereChartInverse p ∘ δ i
  refine ⟨γ,?_,?_,?_,?_,?_,?_⟩
  · exact fun i => (sphereChartInverse_smooth p).comp (hδsm i)
  · intro i t
    change Injective (mfderiv 𝓘(ℝ,ℝ) (𝓡 2) (sphereChartInverse p ∘ δ i) t)
    rw [mfderiv_comp t
      ((sphereChartInverse_smooth p).contMDiffAt.mdifferentiableAt (by norm_num))
      ((hδsm i).contMDiffAt.mdifferentiableAt (by norm_num))]
    exact (sphereChartInverse_regular p (δ i t)).comp (hδreg i t)
  · exact fun i => (sphereChartInverse_injective p).comp (hδinj i)
  · intro i
    change sphereChartInverse p (δ i 0)=e (Sum.inl i)
    rw [hδ0]
    exact sphereChart_inverse_forward p _ (hep _)
  · intro i
    change sphereChartInverse p (δ i 1)=e (Sum.inr i)
    rw [hδ1]
    exact sphereChart_inverse_forward p _ (hep _)
  · intro i j hij
    apply disjoint_left.mpr
    rintro z ⟨s,hs⟩ ⟨t,ht⟩
    have hh := sphereChartInverse_injective p (hs.trans ht.symm)
    exact (disjoint_left.mp (hδdisj hij)) (mem_range_self s) ⟨t,hh.symm⟩

theorem smoothSphereNetworkTarget_holds : smoothSphereNetworkTarget := by
  intro Idx _ e he
  obtain ⟨γ,hsm,hreg,hinj,hzero,hone,hdisj⟩ := smooth_sphere_network e he
  refine ⟨γ,hsm,(fun i t _ => hreg i t),(fun i => (hinj i).injOn),hzero,hone,?_⟩
  intro i j hij
  apply (hdisj hij).mono
  · rintro x ⟨t,_,rfl⟩
    exact mem_range_self t
  · rintro x ⟨t,_,rfl⟩
    exact mem_range_self t

end Poincare4D.SmoothDisjointSphereArcs

#print axioms Poincare4D.SmoothDisjointSphereArcs.smoothSphereNetworkTarget_holds
