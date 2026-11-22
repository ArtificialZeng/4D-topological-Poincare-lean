import R11FReturnedInterior

noncomputable section

namespace Poincare4D.R11F

open Set Topology TopologicalSpace
open scoped Manifold ContDiff
open OriginalCountableMorseDecomposition
open DifferentialGeometry.Topology (invariance_of_domain_isOpen_image_of_finrank_eq)
open ManifoldRelativeImmersion (JFour)

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]

/-- A point hit by a genuine open Euclidean chart cannot be on the
boundary of the chosen four-level. -/
theorem interior_of_open_standard_chart (e : OpenPartialHomeomorph Standard X)
    {x : X} (hx : x ∈ e.target) : JFour.IsInteriorPoint x := by
  let d := extChartAt JFour x
  let V := e.source ∩ e ⁻¹' d.source
  let f := d ∘ e
  have hd : IsOpen d.source := by
    change IsOpen (extChartAt JFour x).source
    rw [extChartAt_source]
    exact (chartAt (EuclideanHalfSpace 4) x).open_source
  have hV : IsOpen V := e.continuousOn.isOpen_inter_preimage e.open_source hd
  have hf : ContinuousOn f V :=
    (continuousOn_extChartAt (I := JFour) x).comp (e.continuousOn.mono inter_subset_left) (fun _ hz => hz.2)
  have hi : InjOn f V := by
    intro a ha b hb h
    exact e.injOn ha.1 hb.1 (d.injOn ha.2 hb.2 h)
  have hdim : Module.finrank ℝ Standard = Module.finrank ℝ Euclidean4 := by simp
  have ho : IsOpen (f '' V) := invariance_of_domain_isOpen_image_of_finrank_eq hdim hV hf hi
  have hsub : f '' V ⊆ d.target := by
    rintro y ⟨z,hz,heq⟩
    rw [← heq]
    exact d.map_source hz.2
  have he : e (e.symm x) = x := e.right_inv hx
  have hm : d x ∈ f '' V := by
    refine ⟨e.symm x,⟨e.map_target hx,?_⟩,?_⟩
    · change e (e.symm x) ∈ d.source
      rw [he]
      exact mem_extChartAt_source x
    · exact congrArg d he
  exact ModelWithCorners.isInteriorPoint_iff.mpr (mem_interior.mpr ⟨f '' V,hsub,ho,hm⟩)

end Poincare4D.R11F
