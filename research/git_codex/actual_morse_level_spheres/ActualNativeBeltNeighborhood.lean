import ActualNativeLevelSpheres
import ActualBeltProductNeighborhood

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualMorseLevelSpheres
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse DifferentialGeometry.Topology.Handle
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment ProperMorseHandleCharts ProperJointHandles ProperCobordism

variable {P : Type*} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {f₀ : P→ℝ} {f₁ : U→ℝ}
  {a b : ℝ} {N : Set (CappedCylinder (U:Set P))}
variable (F : JointFamily U g f₀ f₁ a b N)
variable (p : {x : CappedCylinder (U:Set P) | g x∈Icc a b ∧
  IsCriticalPointAt ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) g x})

/-- Every point of the ACTUAL product tube is in the original native interior;
the whole W retains its genuine manifold-with-boundary structure. -/
theorem jointBeltTube_native_interior (w : BeltTubeDomain (F.interior.D p)) :
    ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)).IsInteriorPoint (beltTubeMap (F.interior.D p) w).val :=
  F.interior.interior p _ ((F.interior.D p).χ.map_source (beltModelPoint_mem_source _ w))

/-- The tube has the old belt energy, so the same original band is retained
without assuming that the entire ambient chart target lies in that band. -/
theorem jointBeltTube_original_band (w : BeltTubeDomain (F.interior.D p)) :
    a<g (beltTubeMap (F.interior.D p) w).val ∧
      g (beltTubeMap (F.interior.D p) w).val<b := by
  have hold := jointBeltSphere_original_band F p w.2
  have hnew := (beltTubeMap (F.interior.D p) w).property
  have hzero := (beltSphereAt (F.interior.D p) w.2).property
  change a<g (beltTubeMap (F.interior.D p) w).val ∧
    g (beltTubeMap (F.interior.D p) w).val<b
  rw [hnew]
  simpa only [jointBeltSphereAt,hzero] using hold

/-- The actual normal-coordinate fiber has rank two at an index-two point. -/
theorem joint_indexTwo_normal_rank (hindex : F.interior.k p=2) :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin (F.interior.k p)))=2 := by
  simp [hindex]

end Poincare4D.ActualMorseLevelSpheres
