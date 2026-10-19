import SmoothNormalProductDomain

noncomputable section
set_option autoImplicit false
open Set Metric Function Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualSmoothMorseNormalProducts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment ActualMorseLevelSpheres

variable {H X : Type} [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
  {I : ModelWithCorners ℝ (MorseModel 5) H} {f : X→ℝ} {c : ℝ}

theorem two_le_five : 2≤5 := by decide
theorem three_le_five : 3≤5 := by decide

/-- The same original belt product map is genuinely smooth from E2×S2. -/
theorem beltTube_ambient_contMDiff (D : MorseChart 5 2 two_le_five c I f) :
    ContMDiff NormalProductModel I ∞ (fun w : NormalSphereProduct (handleRadius D) => (beltTubeMap D w).val) := by
  intro w
  have hinput := (normalSphereProduct_val_smooth (handleRadius D)).contMDiffAt (x:=w)
  have h := (beltTube_ambient_smooth D w).comp w hinput
  simpa only [Function.comp_def,beltTubeMap,beltModelPoint] using h

/-- The same original attaching product map is genuinely smooth from E2×S2. -/
theorem attachingTube_ambient_contMDiff (D : MorseChart 5 3 three_le_five c I f) :
    ContMDiff NormalProductModel I ∞ (fun w : NormalSphereProduct (handleRadius D) => (attachingTubeMap D w).val) := by
  intro w
  have hinput := (normalSphereProduct_val_smooth (handleRadius D)).contMDiffAt (x:=w)
  have h := (attachingTube_ambient_smooth D w).comp w hinput
  simpa only [Function.comp_def,attachingTubeMap,attachingModelPoint] using h

/-- The old closed-handle belt S2 is smooth; its literal points are unchanged. -/
theorem beltSphere_ambient_contMDiff (D : MorseChart 5 2 two_le_five c I f) :
    ContMDiff 𝓘(ℝ,E2) I ∞ (fun v : CellBoundary 3 => (beltSphereAt D v).val) := by
  let z : NormalBall (handleRadius D) := ⟨0,by simpa using beltNormalRadius_pos D⟩
  have hinput : ContMDiff 𝓘(ℝ,E2) NormalProductModel ∞
      (fun v : CellBoundary 3 => (z,v)) := contMDiff_const.prodMk contMDiff_id
  have h := (beltTube_ambient_contMDiff D).comp hinput
  have heq : (fun v : CellBoundary 3 => (beltTubeMap D (z,v)).val)=
      (fun v : CellBoundary 3 => (beltSphereAt D v).val) := by
    funext v
    exact congrArg Subtype.val (beltTube_zero_section D v)
  change ContMDiff 𝓘(ℝ,E2) I ∞ (fun v : CellBoundary 3 => (beltTubeMap D (z,v)).val) at h
  rw [heq] at h
  exact h

/-- The old closed-handle attaching S2 is smooth with its true old points. -/
theorem attachingSphere_ambient_contMDiff (D : MorseChart 5 3 three_le_five c I f) :
    ContMDiff 𝓘(ℝ,E2) I ∞ (fun v : CellBoundary 3 => (attachingSphereAt D v).val) := by
  let z : NormalBall (handleRadius D) := ⟨0,by simpa using beltNormalRadius_pos D⟩
  have hinput : ContMDiff 𝓘(ℝ,E2) NormalProductModel ∞
      (fun v : CellBoundary 3 => (z,v)) := contMDiff_const.prodMk contMDiff_id
  have h := (attachingTube_ambient_contMDiff D).comp hinput
  have heq : (fun v : CellBoundary 3 => (attachingTubeMap D (z,v)).val)=
      (fun v : CellBoundary 3 => (attachingSphereAt D v).val) := by
    funext v
    exact congrArg Subtype.val (attachingTube_zero_section D v)
  change ContMDiff 𝓘(ℝ,E2) I ∞ (fun v : CellBoundary 3 => (attachingTubeMap D (z,v)).val) at h
  rw [heq] at h
  exact h

end Poincare4D.ActualSmoothMorseNormalProducts
