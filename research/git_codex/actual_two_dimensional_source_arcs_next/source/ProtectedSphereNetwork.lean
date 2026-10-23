import TwoDimensionalSourceArcsTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology Function
open scoped Manifold ContDiff
namespace Poincare4D.ActualTwoDimensionalSourceArcs
open CleanSphereArcs SmoothDisjointSphereArcs
open ActualFiniteProtectedSourceNeighborhoods
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩

/-- Add one genuine dummy pair and discard it after applying the existing
source-sphere network producer. No new point-moving construction is needed. -/
theorem sphere_network_avoiding_point {ι : Type} [Finite ι]
    (e : ι ⊕ ι → SphereTwo) (he : Injective e)
    (p : SphereTwo) (hp : p ∉ range e) :
    ∃ γ : ι → ℝ → SphereTwo,
      (∀ i, ContMDiff 𝓘(ℝ,ℝ) (𝓡 2) ∞ (γ i)) ∧
      (∀ i t, Injective (mfderiv 𝓘(ℝ,ℝ) (𝓡 2) (γ i) t)) ∧
      (∀ i, Injective (γ i)) ∧
      (∀ i, γ i 0 = e (Sum.inl i)) ∧
      (∀ i, γ i 1 = e (Sum.inr i)) ∧
      Pairwise (fun i j => Disjoint (range (γ i)) (range (γ j))) ∧
      (∀ i, p ∉ range (γ i)) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let _ : Infinite SphereTwo := sphereTwo_infinite
  obtain ⟨q,hq⟩ := ((finite_range e).insert p).exists_notMem
  have hpe : ∀ z, e z ≠ p := fun z hz => hp ⟨z,hz⟩
  have hqe : ∀ z, e z ≠ q := fun z hz => hq (Or.inr ⟨z,hz⟩)
  have hpq : p ≠ q := fun h => hq (Or.inl h.symm)
  let ee : Option ι ⊕ Option ι → SphereTwo :=
    Sum.elim (fun z => z.elim p (fun i => e (Sum.inl i)))
      (fun z => z.elim q (fun i => e (Sum.inr i)))
  have hee : Injective ee := by
    intro z w h
    rcases z with z | z <;> rcases w with w | w <;>
      cases z <;> cases w <;> simp_all [ee, he.eq_iff]
  obtain ⟨δ,hsm,hreg,hinj,hzero,hone,hdisj⟩ := smooth_sphere_network ee hee
  refine ⟨(fun i => δ (some i)),(fun i => hsm _),(fun i => hreg _),
    (fun i => hinj _),(fun i => hzero _),(fun i => hone _),?_,?_⟩
  · intro i j hij
    exact hdisj (fun h => hij (Option.some.inj h))
  · intro i hpi
    have hpδ : p ∈ range (δ none) := ⟨0,hzero (none : Option ι)⟩
    exact disjoint_left.mp (hdisj (show (some i : Option ι) ≠ none by simp)) hpi hpδ

/-- This is the exact source set used by the protected BoundaryData producer.
The affine clock is only used on its stated closed interval. -/
theorem sourceArc_eq_arc_of_clock {Y : Type} [TopologicalSpace Y]
    (b : OpenPartialHomeomorph Y ℂ) (γ : ℝ → Y)
    (hclock : ∀ t ∈ Icc (-1:ℝ) 1, b.symm (t:ℂ) = γ ((t+1)/2)) :
    sourceArc b = γ '' Icc (0:ℝ) 1 := by
  ext x
  constructor
  · rintro ⟨z,⟨t,ht,rfl⟩,rfl⟩
    refine ⟨(t+1)/2,⟨by linarith [ht.1],by linarith [ht.2]⟩,?_⟩
    exact (hclock t ht).symm
  · rintro ⟨t,ht,rfl⟩
    have hparam : 2*t-1 ∈ Icc (-1:ℝ) 1 := ⟨by linarith [ht.1],by linarith [ht.2]⟩
    refine ⟨((2*t-1 : ℝ):ℂ),⟨2*t-1,hparam,rfl⟩,?_⟩
    rw [hclock _ hparam]
    congr 1
    ring

end Poincare4D.ActualTwoDimensionalSourceArcs

#print axioms Poincare4D.ActualTwoDimensionalSourceArcs.sphere_network_avoiding_point
#print axioms Poincare4D.ActualTwoDimensionalSourceArcs.sourceArc_eq_arc_of_clock
