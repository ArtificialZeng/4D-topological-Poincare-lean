import DepthPreservingSliceCoordinates

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualRegularMiddleLevelBoundary
open ProperCobordism NativeComparisonTransport DifferentialGeometry.Topology.Morse

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Actual bottom boundary regularity supplies a produced smooth ambient
extension AND rank-two transversality for value and physical inward depth. -/
theorem exists_actual_regular_bottom_boundary_extension
    (U : Opens P) (g : CappedCylinder (U : Set P) → ℝ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g) (c : ℝ) (p : P)
    (hc : g (bottom (U : Set P) p) = c)
    (hr : ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4)
      (fun x : P => g (bottom (U : Set P) x)) p) :
    ∃ V : Set (P × ℝ), IsOpen V ∧ (p,0) ∈ V ∧
      V ⊆ {z : P × ℝ | z.2 < 1/2} ∧
      ∃ G : P × ℝ → ℝ,
        ContMDiffOn ((𝓘(ℝ,Euclidean4)).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ G V ∧
        G (p,0) = c ∧
        Surjective (mfderiv ((𝓘(ℝ,Euclidean4)).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ × ℝ)
          (fun z : P × ℝ => (G z-c,z.2)) (p,0)) ∧
        (∀ w : CappedCylinder (U : Set P), (w.val.1,(w.val.2 : ℝ)) ∈ V →
          G (w.val.1,(w.val.2 : ℝ)) = g w) := by
  obtain ⟨V,hV,hp,hsub,G,hG,heq⟩ := exists_actual_bottom_boundary_extension U g hg p
  have hzero (x : P) (hx : (x,0) ∈ V) : G (x,0) = g (bottom (U : Set P) x) :=
    heq (bottom (U : Set P) x) hx
  have hr' : ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4)
      (fun x : P => g (bottom (U : Set P) x)-c) p := by
    exact noncritical_sub_const _ p c hr
  refine ⟨V,hV,hp,hsub,G,hG,(hzero p hp).trans hc,?_,heq⟩
  apply extension_value_depth_surjective V hV p hp (fun z => G z-c)
    (hG.sub contMDiffOn_const) (fun x => g (bottom (U : Set P) x)-c) _ hr'
  intro x hx
  rw [hzero x hx]

/-- Top mirror uses literal inward depth 1-height and the actual original
U endpoint restriction, preserving its arbitrary smooth normal variation. -/
theorem exists_actual_regular_top_boundary_extension
    (U : Opens P) (g : CappedCylinder (U : Set P) → ℝ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g) (c : ℝ) (p : U)
    (hc : g (top (U : Set P) p) = c)
    (hr : ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4)
      (fun x : U => g (top (U : Set P) x)) p) :
    ∃ V : Set (U × ℝ), IsOpen V ∧ (p,0) ∈ V ∧
      V ⊆ {z : U × ℝ | z.2 < 1/2} ∧
      ∃ G : U × ℝ → ℝ,
        ContMDiffOn ((𝓘(ℝ,Euclidean4)).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞ G V ∧
        G (p,0) = c ∧
        Surjective (mfderiv ((𝓘(ℝ,Euclidean4)).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ × ℝ)
          (fun z : U × ℝ => (G z-c,z.2)) (p,0)) ∧
        (∀ q : U × unitInterval, (q.1,1-(q.2 : ℝ)) ∈ V →
          G (q.1,1-(q.2 : ℝ)) = g (topProductEmbedding U q)) := by
  obtain ⟨V,hV,hp,hsub,G,hG,heq⟩ := exists_actual_top_boundary_extension U g hg p
  have hzero (x : U) (hx : (x,0) ∈ V) : G (x,0) = g (top (U : Set P) x) := by
    simpa [topProductEmbedding,top] using heq (x,1) (by simpa using hx)
  have hr' : ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4)
      (fun x : U => g (top (U : Set P) x)-c) p := by
    exact noncritical_sub_const _ p c hr
  refine ⟨V,hV,hp,hsub,G,hG,(hzero p hp).trans hc,?_,heq⟩
  apply extension_value_depth_surjective V hV p hp (fun z => G z-c)
    (hG.sub contMDiffOn_const) (fun x => g (top (U : Set P) x)-c) _ hr'
  intro x hx
  rw [hzero x hx]

end Poincare4D.ActualRegularMiddleLevelBoundary
