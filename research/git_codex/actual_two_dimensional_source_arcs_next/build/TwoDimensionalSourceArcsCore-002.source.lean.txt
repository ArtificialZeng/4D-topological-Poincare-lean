import ProtectedSphereNetwork
import RestrictedNormalSourceDisk

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology Function
open scoped Manifold ContDiff
namespace Poincare4D.ActualTwoDimensionalSourceArcs
open CleanSphereArcs SmoothDisjointSphereArcs
open CoreReembedding.GeometricDualMeridian CoreReembedding.NormalCrossingMeridians
open ActualFiniteProtectedSourceNeighborhoods
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩

/-- The same original endpoint data produces the actual compact source arcs,
then the whole explicitly restricted original normal disk is protected. -/
theorem twoDimensionalSourceArcsTarget_holds : twoDimensionalSourceArcsTarget := by
  intro ι X _ _ e he p hp r a σ hσ hcenter dual c hpatch
  obtain ⟨γ,hsm,hreg,hinj,hzero,hone,hdisj,havoid⟩ := sphere_network_avoiding_point e he p hp
  have hcompact (i : ι) : IsCompact (γ i '' Icc (0:ℝ) 1) :=
    isCompact_Icc.image (hsm i).continuous
  let K : Set SphereTwo := ⋃ i, γ i '' Icc (0:ℝ) 1
  have hK : IsCompact K := isCompact_iUnion hcompact
  have hpK : p ∉ K := by
    intro hpK
    obtain ⟨i,hi⟩ := mem_iUnion.mp hpK
    obtain ⟨t,_,ht⟩ := hi
    exact havoid i ⟨t,ht⟩
  obtain ⟨a',hle,σ',hrestrict,hσ',hcenter',hpatch',hcompact',hclosed',hrange⟩ :=
    restrict_normal_disk_avoiding r a σ hσ p hcenter dual c hpatch K hK hpK
  have hprotected (i : ι) : Disjoint (γ i '' Icc (0:ℝ) 1) (range σ') := by
    apply disjoint_left.mpr
    intro x hx hσx
    exact hrange hσx (mem_iUnion.mpr ⟨i,hx⟩)
  refine ⟨γ,hsm,hreg,hinj,hzero,hone,hdisj,havoid,a',hle,σ',hrestrict,hσ',
    hcenter',hpatch',hcompact,hcompact',hclosed',hprotected,?_⟩
  intro b hclock
  have heq (i : ι) : sourceArc (b i) = γ i '' Icc (0:ℝ) 1 :=
    sourceArc_eq_arc_of_clock (b i) (γ i) (fun t ht => (hclock i t ht).2)
  refine ⟨heq,?_,?_⟩
  · intro i j hij
    rw [heq,heq]
    exact (hdisj hij).mono (image_subset_range _ _) (image_subset_range _ _)
  · intro i
    rw [heq]
    exact hprotected i

end Poincare4D.ActualTwoDimensionalSourceArcs

#print axioms Poincare4D.ActualTwoDimensionalSourceArcs.twoDimensionalSourceArcsTarget_holds
