import CellularReadNormalizationTarget
import ActualReadMaps
import ActualMarkedSourceCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualOriginalCellularReadNormalization

open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism ProperJointHandles AllStrataCommonCut ActualJointRoundingContract
open ProperMorseHandleCharts ProperMorseHandleAttachment NativeComparisonTransport
open OriginalSmoothSphereTubes ActualOriginalTwoHandleCollapse
open ActualOriginalUpperSelectedRead ActualOriginalSelectedCellCollapse
open ActualOriginalCommonDeepPair ActualOriginalTwoCoreRelativeRead
attribute [local instance] CappedBoundary.cappedChartedSpace
  TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  {U : Opens P} {g : CappedCylinder (U:Set P) → ℝ}
  {f₀ : P → ℝ} {f₁ : U → ℝ} {u v c ρ d : ℝ}
  {N : Set (CappedCylinder (U:Set P))}

/-- The already proved physical source-core read has the same normalized
closed-disk formula, including the ENTIRE boundary. No radial/localizer proof
or identification of differently scaled physical carriers is needed. -/
private theorem sourceCoreRead_normalized [T2Space P]
    (D : MorseChart 5 2 (by decide) d fiveModel g) (hg : Continuous g)
    (q : ClosedCell 2) : sourceCoreRead D hg q=closedDiskRead q := by
  by_cases hq : ‖q.val‖<1
  · let z : OpenCore := ⟨q.val,by
      simpa only [Metric.mem_ball,dist_zero_right] using hq⟩
    have hz : closedCore z=q := Subtype.ext rfl
    have hh := sourceCoreRead_interior D hg z
    simpa only [hz,closedDiskRead,dite_eq_left hq] using hh
  · rw [closedDiskRead,dite_eq_right hq]
    exact (sourceCoreRead_infty_iff D hg q).mpr
      (le_antisymm q.property (le_of_not_gt hq))

/-- Actual SAME selected source core, followed by the actual entire-upper
read, equals the existing source read of its ORIGINAL Morse chart. This only
compares their normalized source functions; it does not identify physical
rescaled cells with the old chart's carrier. -/
private theorem sameCoreRead_function [T2Space P]
    (F : JointFamily U g f₀ f₁ u v N) (A : JointRoundings F c ρ)
    (a : A.cut.adjunction ≃ₜ upperCarrier F A) (C : ReadGeometry F A a)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2) :
    (actualUpperSelectedRead A.cut a p h₂ C.smooth.continuous).comp
        (actualMarkedSourceCore F A a C.smooth.continuous p h₂).map =
      sourceCoreRead (indexTwoChart (F.interior.D p.val) h₂) C.smooth.continuous := by
  ext q
  change actualUpperSelectedRead A.cut a p h₂ C.smooth.continuous
    ((actualMarkedSourceCore F A a C.smooth.continuous p h₂).map q)=_
  rw [(actualMarkedSourceCore F A a C.smooth.continuous p h₂).point_formula q,
    actualUpperSelectedRead_closed_cell]
  exact (sourceCoreRead_normalized
    (indexTwoChart (F.interior.D p.val) h₂) C.smooth.continuous q).symm

/-- Congruence for the actual induced pair map, retaining its dependent
boundary proof rather than rewriting only the continuous function. -/
private theorem relativeRead_congr {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y]
    (n : ℕ) (S : Set X) (T : Set Y) (f h : C(X,Y))
    (hf : MapsTo f S T) (hh : MapsTo h S T) (e : f=h) :
    integralRelativeHomologyMap n f hf=integralRelativeHomologyMap n h hh := by
  cases e
  rfl

/-- The genuine composite of the two actual pair maps is bijective. Its
isomorphism is inherited from the proved source-core read for the SAME original
Morse chart after equality of the full continuous source functions. No chosen
homology equivalence, coefficient, basis, sign or unit is an input. -/
theorem actualSameCoreRead_bijective [T2Space P]
    (F : JointFamily U g f₀ f₁ u v N) (A : JointRoundings F c ρ)
    (a : A.cut.adjunction ≃ₜ upperCarrier F A) (C : ReadGeometry F A a)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2) :
    Bijective ((integralRelativeHomologyMap 2
      (actualUpperSelectedRead A.cut a p h₂ C.smooth.continuous)
      (actualReadMapsTo F A a C p h₂)).comp
      (integralRelativeHomologyMap 2
        (actualMarkedSourceCore F A a C.smooth.continuous p h₂).map
        (actualMarkedSourceCore F A a C.smooth.continuous p h₂).boundary_maps)) := by
  rw [←integralRelativeHomologyMap_comp]
  have heq := relativeRead_congr 2 sourceBoundary targetPoint
    ((actualUpperSelectedRead A.cut a p h₂ C.smooth.continuous).comp
      (actualMarkedSourceCore F A a C.smooth.continuous p h₂).map)
    (sourceCoreRead (indexTwoChart (F.interior.D p.val) h₂) C.smooth.continuous)
    ((actualReadMapsTo F A a C p h₂).comp
      (actualMarkedSourceCore F A a C.smooth.continuous p h₂).boundary_maps)
    (sourceCoreRead_boundary_maps
      (indexTwoChart (F.interior.D p.val) h₂) C.smooth.continuous)
    (sameCoreRead_function F A a C p h₂)
  rw [heq]
  exact sourceCoreRelativeRead_bijective
    (indexTwoChart (F.interior.D p.val) h₂) C.smooth.continuous

#print axioms actualSameCoreRead_bijective

end Poincare4D.ActualOriginalCellularReadNormalization
