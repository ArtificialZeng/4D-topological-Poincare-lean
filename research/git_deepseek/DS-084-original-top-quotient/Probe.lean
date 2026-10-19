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
variable (T : CutFamily F c η)

#print TopAt
#print TopFamily
#check CutFamily.unionHomeomorph_top_trace
#check F.top.finite
#check F.top.finite.fintype
#check F.top.k
#check (fun (p : TopAt (f₁:=f₁) (u:=u) (v:=v) c) => p.val)
#check (fun (q : T.cells) => q.1)
#check (fun (q : T.cells) => q.2)
#check onFace
#check (fun (p : TopAt (f₁:=f₁) (u:=u) (v:=v) c) => F.top.k p)
#check (fun (p : TopAt (f₁:=f₁) (u:=u) (v:=v) c) => p.1)

end Poincare4D.ActualAllStrataPairPasting
