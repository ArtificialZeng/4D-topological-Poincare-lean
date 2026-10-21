import NativeNormalCharts
import DifferentialGeometry.Topology.InvarianceOfDomainManifold

/-! A whole Euclidean open partial chart lies in the manifold interior.
Finite-dimensional invariance of domain is used with the actual corner model;
no interiority, differentiability or Boundaryless hypothesis is assumed. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.NativeRelativeCriticalSwap.NormalChartInterior
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts

section General
variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H M : Type*} [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]

/-- Every point of an open partial Euclidean chart target is an interior
point of the actual corner model of the same finite dimension. -/
theorem isInteriorPoint_of_mem_openPartialHomeomorph_target
    (I : ModelWithCorners ℝ E H) (hdim : Module.finrank ℝ F=Module.finrank ℝ E)
    (e : OpenPartialHomeomorph F M) {x : M} (hx : x∈e.target) :
    I.IsInteriorPoint x := by
  let c : OpenPartialHomeomorph M H := chartAt H x
  let S : Set F := e.source ∩ e ⁻¹' c.source
  let f : F→E := fun y => I (c (e y))
  have hS : IsOpen S := e.symm.isOpen_inter_preimage_symm c.open_source
  have hf : ContinuousOn f S := I.continuous.comp_continuousOn
    (c.continuousOn.comp (e.continuousOn.mono inter_subset_left) (fun _ hy => hy.2))
  have hinj : InjOn f S := by
    intro y hy z hz heq
    exact e.injOn hy.1 hz.1 (c.injOn hy.2 hz.2 (I.injective heq))
  have hopen : IsOpen (f '' S) :=
    invariance_of_domain_isOpen_image_of_finrank_eq hdim hS hf hinj
  have hpoint : I (c x)∈f '' S := by
    refine ⟨e.symm x,⟨e.map_target hx,?_⟩,?_⟩
    · change e (e.symm x)∈c.source
      rw [e.right_inv hx]
      exact mem_chart_source H x
    · change I (c (e (e.symm x)))=I (c x)
      rw [e.right_inv hx]
  have hsub : f '' S⊆range I := by
    rintro z ⟨y,hy,rfl⟩
    exact ⟨c (e y),rfl⟩
  change I (c x)∈interior (range I)
  apply interior_mono hsub
  rwa [hopen.interior_eq]
end General

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}

/-- A completely arbitrary open partial chart from real five-space has its
whole target in the actual native interior of the capped cylinder. -/
theorem native_isInteriorPoint_of_mem_openPartialHomeomorph_target
    (e : OpenPartialHomeomorph (Fin 5→ℝ) (CappedCylinder (U:Set P)))
    {x : CappedCylinder (U:Set P)} (hx : x∈e.target) : nativeModel.IsInteriorPoint x := by
  exact isInteriorPoint_of_mem_openPartialHomeomorph_target nativeModel
    fiveCoordinates.symm.toLinearEquiv.finrank_eq e hx

/-- Whole-target interiority for any actual Morse normal chart. -/
theorem morseNormalChart_target_interior {p : CappedCylinder (U:Set P)}
    (d : MorseNormalChart fiveModel g p) {x : CappedCylinder (U:Set P)}
    (hx : x∈d.χ.target) : nativeModel.IsInteriorPoint x :=
  native_isInteriorPoint_of_mem_openPartialHomeomorph_target d.χ hx

/-- In particular the whole actual Rprime model ball is in the native
interior, even when its numerical radius was hidden by a strip producer. -/
theorem morseNormalChart_ball_interior {p : CappedCylinder (U:Set P)}
    (d : MorseNormalChart fiveModel g p) {x : CappedCylinder (U:Set P)}
    (hx : x∈d.χ '' Metric.ball 0 d.R') : nativeModel.IsInteriorPoint x := by
  rcases hx with ⟨y,hy,rfl⟩
  exact morseNormalChart_target_interior d (d.χ.map_source (d.hball hy))

end Poincare4D.NativeRelativeCriticalSwap.NormalChartInterior
