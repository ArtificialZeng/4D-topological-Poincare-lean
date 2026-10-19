import EuclideanInteriorLevelAtlas
import DifferentialGeometry.Topology.Manifold.ProductBoundaryExtension
import DifferentialGeometry.Topology.Manifold.IntervalReflection
import Mathlib.Geometry.Manifold.Instances.Icc

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualRegularMiddleLevelBoundary
open ProperCobordism NativeComparisonTransport

/-- Fixed actual endpoint collar width, below the other native endpoint. -/
def nativeHalfStrip {S : Type} : Set (S × unitInterval) := {q | (q.2 : ℝ) < 1/2}

/-- The clipping map is only used as a total representative; all claimed
agreement is on the literal original nonnegative half collar. -/
def clippedProductFunction {S : Type} (f : S × unitInterval → ℝ) : S × ℝ → ℝ :=
  fun z => f (z.1,projIcc (0 : ℝ) 1 zero_le_one z.2)

variable {S : Type} [TopologicalSpace S] [ChartedSpace Euclidean4 S]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ S]

/-- A true C∞ extension of an actual native half-collar function, obtained
from the proved product-boundary extension theorem. No extension certificate
or collar-constant formula is assumed. -/
theorem exists_native_product_boundary_extension
    (f : S × unitInterval → ℝ)
    (hf : ContMDiffOn ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) ∞ f nativeHalfStrip)
    (p : S) :
    ∃ V : Set (S × ℝ), IsOpen V ∧ (p,0) ∈ V ∧
      V ⊆ {z : S × ℝ | z.2 < 1/2} ∧
      ∃ G : S × ℝ → ℝ, ContMDiffOn ((𝓘(ℝ,Euclidean4)).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ G V ∧
        EqOn G (clippedProductFunction f) (V ∩ (univ ×ˢ Ici (0 : ℝ))) := by
  let A : Set (S × ℝ) := {z | z.2 < 1/2}
  let D : Set (S × ℝ) := A ∩ (univ ×ˢ Ici (0 : ℝ))
  have hD (z : S × ℝ) (hz : z ∈ D) : z.2 ∈ Icc (0 : ℝ) 1 := by
    exact ⟨hz.2.2,by have h : z.2 < 1/2 := hz.1; linarith⟩
  have hproj : ContMDiffOn ((𝓘(ℝ,Euclidean4)).prod 𝓘(ℝ,ℝ))
      ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) ∞
      (fun z : S × ℝ => (z.1,projIcc (0 : ℝ) 1 zero_le_one z.2)) D := by
    apply contMDiffOn_fst.prodMk
    exact (contMDiffOn_projIcc (x := (0 : ℝ)) (y := 1) (n := ∞)).comp
      contMDiffOn_snd (fun z hz => hD z hz)
  have hfc : ContMDiffOn ((𝓘(ℝ,Euclidean4)).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞
      (clippedProductFunction f) D := by
    apply hf.comp hproj
    intro z hz
    change (projIcc (0 : ℝ) 1 zero_le_one z.2 : ℝ) < 1/2
    rw [projIcc_of_mem zero_le_one (hD z hz)]
    exact hz.1
  exact DifferentialGeometry.Topology.exists_contMDiffOn_extension_across_product_boundary
    (isOpen_lt continuous_snd continuous_const) (show (p,(0 : ℝ)) ∈ A by norm_num [A]) hfc

end Poincare4D.ActualRegularMiddleLevelBoundary
