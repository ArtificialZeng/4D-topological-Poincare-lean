import OriginalBoundaryAdjunction
import OriginalAdjunctionEndRestrictions

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualAllStrataPairPasting
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle
open Poincare4D.ProperCobordism Poincare4D.ProperJointHandles
open Poincare4D.AllStrataCommonCut Poincare4D.ActualJointRoundingContract
open Poincare4D.HCCommonEndCutContract

variable {P : Type} [TopologicalSpace P] [ChartedSpace Poincare4D.Euclidean4 P]
  [IsManifold 𝓘(ℝ,Poincare4D.Euclidean4) ∞ P] [T2Space P]
attribute [local instance] Poincare4D.CappedBoundary.cappedChartedSpace
  Poincare4D.CappedBoundary.isManifold_capped TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {g : CappedCylinder (U : Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {u v c η ρ : ℝ}
  {N : Set (CappedCylinder (U : Set P))}
  {F : JointFamily U g f₀ f₁ u v N}
variable (T : CutFamily F c η) (A : JointRoundings F c ρ)

#check CutFamily.interior_cell_avoids_ends
#check CutFamily.bottom_cell_not_top
#check CutFamily.top_cell_not_bottom
#check CutFamily.bottom_cell_mem_bottom_iff
#check CutFamily.top_cell_mem_top_iff
#check CutFamily.lowerSet
#check adjunctionHomeomorphUnionImage_lower
#check adjunctionHomeomorphUnionImage_cell
#check Homeomorph.subtype
#check Homeomorph.setCongr
#check isClosed_le
#check Continuous.subtype_mk
#check isEmbedding_originalTop
#check (fun (x : P) (hx : x ∈ U) => (top (U:Set P)) ⟨x,hx⟩)
#check (fun (y : U) => (top (U:Set P)) y)
#check Set.range
#check (fun (q : (p : TopAt (f₁:=f₁) (u:=u) (v:=v) c) × StandardHandle (F.top.k p.val) (4 - F.top.k p.val)) =>
  (⟨.inr (.inr q.1), (q.2, 0)⟩ : T.cells))

end Poincare4D.ActualAllStrataPairPasting
