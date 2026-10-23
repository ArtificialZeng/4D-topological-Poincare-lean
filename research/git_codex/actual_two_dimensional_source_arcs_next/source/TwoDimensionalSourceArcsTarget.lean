import SmoothSphereNetwork
import FiniteProtectedSourceMain
import GeometricDualMeridian
import NormalCrossingMeridians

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

/-- Genuine source-sphere arcs and an explicit restriction of the original
normal disk. The chart, moving map, center and literal coordinates stay fixed.
The old larger disk is not asserted to avoid the new arcs. -/
def twoDimensionalSourceArcsTarget : Prop :=
  ∀ {ι X : Type} [Finite ι] [TopologicalSpace X]
    (e : ι ⊕ ι → SphereTwo) (_he : Injective e)
    (p : SphereTwo) (_hp : p ∉ range e)
    (r : ℝ) (a : Radius r)
    (σ : C(Disk a.val, SphereTwo)) (_hσ : Injective σ)
    (_hcenter : σ (diskCenter a.property.1) = p)
    (dual : C(SphereTwo,X)) (c : OpenPartialHomeomorph (ℂ × ℂ) X)
    (_hpatch : ∀ w, dual (σ w) = c (0,(w : ℂ))),
    ∃ γ : ι → ℝ → SphereTwo,
      (∀ i, ContMDiff 𝓘(ℝ,ℝ) (𝓡 2) ∞ (γ i)) ∧
      (∀ i t, Injective (mfderiv 𝓘(ℝ,ℝ) (𝓡 2) (γ i) t)) ∧
      (∀ i, Injective (γ i)) ∧
      (∀ i, γ i 0 = e (Sum.inl i)) ∧
      (∀ i, γ i 1 = e (Sum.inr i)) ∧
      Pairwise (fun i j => Disjoint (range (γ i)) (range (γ j))) ∧
      (∀ i, p ∉ range (γ i)) ∧
    ∃ a' : Radius r, ∃ hle : a'.val ≤ a.val,
    ∃ σ' : C(Disk a'.val, SphereTwo),
      (∀ w, σ' w = σ ⟨w.val, closedBall_subset_closedBall hle w.property⟩) ∧
      Injective σ' ∧ σ' (diskCenter a'.property.1) = p ∧
      (∀ w, dual (σ' w) = c (0,(w : ℂ))) ∧
      (∀ i, IsCompact (γ i '' Icc (0:ℝ) 1)) ∧
      IsCompact (range σ') ∧ IsClosed (range σ') ∧
      (∀ i, Disjoint (γ i '' Icc (0:ℝ) 1) (range σ')) ∧
      ∀ b : ι → OpenPartialHomeomorph SphereTwo ℂ,
        (∀ i t, t ∈ Icc (-1:ℝ) 1 →
          (t:ℂ) ∈ (b i).target ∧ (b i).symm (t:ℂ) = γ i ((t+1)/2)) →
        (∀ i, sourceArc (b i) = γ i '' Icc (0:ℝ) 1) ∧
        Pairwise (fun i j => Disjoint (sourceArc (b i)) (sourceArc (b j))) ∧
        (∀ i, Disjoint (sourceArc (b i)) (range σ'))

end Poincare4D.ActualTwoDimensionalSourceArcs
