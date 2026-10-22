import FinitePatchFamilyFinal
import FinitePatchPrefixEquations

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.FiniteNativePatchFamily
open ManifoldRelativeImmersion CoreReembedding.WhitneyGeneralPosition

/-- Expanded raw consumer: the original exact fold and all prefix constraints. -/
theorem original_finite_native_patch_family
(n : ℕ) (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (hd : ContMDiff IPlane JFour ∞ d)
    (e : Fin n → PartialDiffeomorph JFour ICoord X Ambient ∞)
    (ρ : Fin n → ℂ → ℝ) (hρ : ∀i,ContDiff ℝ ∞ (ρ i))
    (K : Fin n → Set ℂ) (hK : ∀i,IsCompact (K i))
    (hsupp : ∀i,tsupport (ρ i) ⊆ K i)
    (hbound : ∀i x,‖ρ i x‖ ≤ 1)
    (hchart : ∀i,MapsTo d (K i) (e i).source) :
    (∀x,masterFamily e ρ d 0 x=d x) ∧
    (∀v x,x∉⋃i,tsupport (ρ i) → masterFamily e ρ d v x=d x) ∧
    ∃V : Set (Parameters n),IsOpen V ∧ (0:Parameters n)∈V ∧
      (∀k : Fin (n+1),ContMDiffOn (JointModel n) JFour ∞
        (uncurry (prefixFamily e ρ d k.val)) (V ×ˢ univ)) ∧
      (∀v∈V,∀k : Fin (n+1),∀j,MapsTo (prefixFamily e ρ d k.val v) (K j) (e j).source) ∧
      (∀v∈V,∀i : Fin n,∀x,prefixFamily e ρ d i.val v x∈(e i).source →
        e i (prefixFamily e ρ d i.val v x)-ρ i x • v i∈(e i).target) := by
  exact finiteNativePatchFamilyTarget_holds n X d hd e ρ hρ K hK hsupp hbound hchart

end Poincare4D.FiniteNativePatchFamily
