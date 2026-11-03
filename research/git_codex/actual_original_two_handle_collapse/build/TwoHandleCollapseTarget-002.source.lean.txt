import OriginalHandleBoundaryMain
import OpenProductCollapseCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOriginalTwoHandleCollapse
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment DifferentialGeometry.Topology.Handle
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperCobordism ProperMorseHandleCharts ProperMorseHandleAttachment
open ActualOriginalNormalTubeCollapse ActualWhitneyMeetingEndpointSignComparison
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped

abbrev OpenCore := Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1
def closedCore (u : OpenCore) : ClosedCell 2 :=
  ⟨u.val,by simpa only [Metric.mem_closedBall,dist_zero_right] using
    (show ‖u.val‖<1 from by simpa only [Metric.mem_ball,dist_zero_right] using u.property).le⟩
def interiorHandle (w : OpenCore × ClosedCell 3) : StandardHandle 2 (5-2) :=
  (closedCore w.1,w.2)

section Chart
variable {H X : Type} [TopologicalSpace H] [TopologicalSpace X] [T2Space X]
  [ChartedSpace H X] {I : ModelWithCorners ℝ (MorseModel 5) H} {g : X → ℝ} {c : ℝ}

/-- SAME original lower sublevel together with the entire SAME closed2handle. -/
def carrier (D : MorseChart 5 2 (by decide) c I g) : Set X :=
  {x | g x≤c-handleHeight D ∨ x∈range (closedHandle D)}
def carrierLower (D : MorseChart 5 2 (by decide) c I g) : Set (carrier D) :=
  {x | g x.val≤c-handleHeight D}
def carrierOpen (D : MorseChart 5 2 (by decide) c I g) (hg : Continuous g) : Opens (carrier D) :=
  ⟨{x | c-handleHeight D<g x.val},isOpen_lt continuous_const (hg.comp continuous_subtype_val)⟩
def handlePoint (D : MorseChart 5 2 (by decide) c I g) (p : StandardHandle 2 (5-2)) : carrier D :=
  ⟨closedHandle D p,Or.inr ⟨p,rfl⟩⟩

/-- A real read on the physical carrier, obtained from its actual open product. -/
def carrierCollapse (D : MorseChart 5 2 (by decide) c I g) (hg : Continuous g)
    (e : OpenCore × ClosedCell 3 ≃ₜ carrierOpen D hg) : carrier D → OnePoint OpenCore :=
  openProductCollapse (carrierOpen D hg) e

/-- Literal whole geometry, continuity across the entire attaching face, all
lower collapsed, full actual cocore fibres. No successful read or homology basis
is an original input. It does not identify the carrier with a full upper slab. -/
def chartCollapseProperty (D : MorseChart 5 2 (by decide) c I g) (hg : Continuous g) : Prop :=
  ∃ e : OpenCore × ClosedCell 3 ≃ₜ carrierOpen D hg,
    (∀ w,(e w).val=handlePoint D (interiorHandle w)) ∧
    Continuous (carrierCollapse D hg e) ∧
    (∀ x,carrierCollapse D hg e x=OnePoint.infty ↔ x∈carrierLower D) ∧
    (∀ w,carrierCollapse D hg e (handlePoint D (interiorHandle w))=(w.1 : OnePoint OpenCore)) ∧
    (∀ u : OpenCore,carrierCollapse D hg e ⁻¹' {(u : OnePoint OpenCore)}=
      range (fun v : ClosedCell 3=>handlePoint D (closedCore u,v)))
end Chart

def actualChartCollapseTarget : Prop :=
  ∀ (H X : Type) [TopologicalSpace H] [TopologicalSpace X] [T2Space X]
    [ChartedSpace H X] (I : ModelWithCorners ℝ (MorseModel 5) H)
    (g : X → ℝ) (c : ℝ) (D : MorseChart 5 2 (by decide) c I g) (hg : Continuous g),
    chartCollapseProperty D hg

def originalTwoHandleCollapseTarget : Prop :=
  ∀ (P : Type) [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    (U : Opens P) (g : CappedCylinder (U:Set P)→ℝ)
    (hg : ContMDiff ((𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)) 𝓘(ℝ,ℝ) ∞ g)
    (c : ℝ) (D : MorseChart 5 2 (by decide) c fiveModel g),
    chartCollapseProperty D hg.continuous

end Poincare4D.ActualOriginalTwoHandleCollapse
#print axioms Poincare4D.ActualOriginalTwoHandleCollapse.actualChartCollapseTarget
#print axioms Poincare4D.ActualOriginalTwoHandleCollapse.originalTwoHandleCollapseTarget
