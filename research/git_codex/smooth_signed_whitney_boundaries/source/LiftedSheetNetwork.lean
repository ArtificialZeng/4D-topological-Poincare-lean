import SmoothSignedBoundaryTarget

noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped Manifold ContDiff unitInterval
namespace Poincare4D.SmoothSignedWhitneyBoundaries
open CleanSphereArcs ActualWhitneyCircle SmoothDisjointSphereArcs
universe u v w z
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))=2+1) := ⟨by simp⟩
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type v} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
    {V : Type w} [TopologicalSpace V] [ChartedSpace H V]

/-- The predecessor's sheet network with explicit source factorization.
The extra fields are needed for actual tangent-range membership at corners. -/
structure LiftedSheetNetwork (Idx : Type z) (f : C(SphereTwo,V)) (e : Idx ⊕ Idx → V) where
  network : SmoothSheetNetwork (J := J) Idx f e
  source : Idx → ℝ → SphereTwo
  source_smooth : ∀ i, ContMDiff 𝓘(ℝ,ℝ) (𝓡 2) ∞ (source i)
  factor : ∀ i, network.extension i=f ∘ source i

/-- Consume the already proved smooth sphere network; retain its source
curves rather than hiding the chain-rule factorization in an existential. -/
theorem exists_lifted_sheet_network {Idx : Type z} [Fintype Idx]
    (f : C(SphereTwo,V)) (hf : Injective f) (hfs : ContMDiff (𝓡 2) J ∞ f)
    (hfr : ∀ x, Injective (mfderiv (𝓡 2) J f x))
    (e : Idx ⊕ Idx → V) (he : Injective e) (hx : ∀ z, e z∈range f) :
    Nonempty (LiftedSheetNetwork (J := J) Idx f e) := by
  classical
  let a : Idx ⊕ Idx → SphereTwo := fun z => (hx z).choose
  have ha : ∀ z, f (a z)=e z := fun z => (hx z).choose_spec
  have hai : Injective a := by
    intro z w hzw
    exact he ((ha z).symm.trans ((congrArg f hzw).trans (ha w)))
  obtain ⟨δ,hδsm,hδreg,hδinj,hδ0,hδ1,hδdisj⟩ := smooth_sphere_network a hai
  have hreg : ∀ i t, Injective (mfderiv 𝓘(ℝ,ℝ) J (f ∘ δ i) t) := by
    intro i t
    rw [mfderiv_comp t (hfs.mdifferentiableAt (by simp))
      ((hδsm i).mdifferentiableAt (by simp))]
    exact (hfr (δ i t)).comp (hδreg i t)
  have hzero : ∀ i, f (δ i 0)=e (Sum.inl i) := by intro i; rw [hδ0,ha]
  have hone : ∀ i, f (δ i 1)=e (Sum.inr i) := by intro i; rw [hδ1,ha]
  have hdisj : Pairwise (fun i j => Disjoint (range (f ∘ δ i)) (range (f ∘ δ j))) := by
    intro i j hij
    apply disjoint_left.mpr
    rintro x ⟨s,hs⟩ ⟨t,ht⟩
    have hh := hf (hs.trans ht.symm)
    exact (disjoint_left.mp (hδdisj hij)) (mem_range_self s) ⟨t,hh.symm⟩
  let N : SmoothSheetNetwork (J := J) Idx f e :=
    ⟨(fun i => f ∘ δ i),(fun i => hfs.comp (hδsm i)),hreg,
      (fun i => hf.comp (hδinj i)),hzero,hone,(fun i t => ⟨δ i t,rfl⟩),hdisj⟩
  exact ⟨⟨N,δ,hδsm,fun _ => rfl⟩⟩

end Poincare4D.SmoothSignedWhitneyBoundaries
