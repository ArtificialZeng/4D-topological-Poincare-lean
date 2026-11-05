import SelectedCellCollapseTarget
import SourceReadLocalizer
import LocalReadIsomorphism
import SphereCanonicalTransport

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Classical
namespace Poincare4D.ActualAllStrataLocalTwoPair
open DifferentialGeometry.Topology
open ActualOriginalTwoHandleCollapse ActualOriginalNormalTubeCollapse
open ActualOriginalSelectedCellCollapse ActualOriginalTwoCoreRelativeRead
open ActualSphereHomologyOutwardComparison

def normalizedDiskInteriorOpen : Opens (ClosedCell 2) := ⟨sourceInterior,sourceInterior_isOpen⟩

def normalizedDiskInteriorProduct : OpenCore × PUnit ≃ₜ normalizedDiskInteriorOpen :=
  (Homeomorph.prodUnique OpenCore PUnit).trans openCoreSourceHomeomorph

/-- The generic genuine open-product collapse has EXACTLY the fixed original
closedDiskRead formula, with no selected original Morse point or chart. -/
theorem normalizedDiskCollapse_value (q : ClosedCell 2) :
    openProductCollapse normalizedDiskInteriorOpen normalizedDiskInteriorProduct q=closedDiskRead q := by
  by_cases h : ‖q.val‖<1
  · let z : OpenCore := ⟨q.val,by simpa only [OpenCore,Metric.mem_ball,dist_zero_right] using h⟩
    have hv : (normalizedDiskInteriorProduct (z,PUnit.unit)).val=q := Subtype.ext rfl
    have hh := openProductCollapse_apply normalizedDiskInteriorOpen normalizedDiskInteriorProduct (z,PUnit.unit)
    rw [hv] at hh
    simpa only [closedDiskRead,dite_eq_left h] using hh
  · have hn : q∉normalizedDiskInteriorOpen := h
    rw [openProductCollapse,dite_eq_right hn,closedDiskRead,dite_eq_right h]

/-- Actual continuity of the FIXED original normalized function, from its
true full open-interior homeomorphism and compact one-point factor. -/
theorem continuous_closedDiskRead : Continuous closedDiskRead := by
  have he : closedDiskRead = openProductCollapse normalizedDiskInteriorOpen normalizedDiskInteriorProduct :=
    funext fun q => (normalizedDiskCollapse_value q).symm
  rw [he]
  exact openProductCollapse_continuous normalizedDiskInteriorOpen normalizedDiskInteriorProduct

def closedDiskReadMap : C(ClosedCell 2,OnePoint OpenCore) := ⟨closedDiskRead,continuous_closedDiskRead⟩

theorem closedDiskReadMap_boundary_maps : MapsTo closedDiskReadMap sourceBoundary targetPoint := by
  intro q hq
  change closedDiskRead q=OnePoint.infty
  have hn : ¬‖q.val‖<1 := by rw [show ‖q.val‖=1 from hq]; exact lt_irrefl 1
  rw [closedDiskRead,dite_eq_right hn]

theorem closedDiskReadMap_puncture_maps : MapsTo closedDiskReadMap sourcePuncturedDisk targetPunctured := by
  intro q hq hz
  change closedDiskRead q=(readOrigin : OnePoint OpenCore) at hz
  by_cases h : ‖q.val‖<1
  · rw [closedDiskRead,dite_eq_left h] at hz
    have hv := congrArg Subtype.val (OnePoint.coe_injective hz)
    exact hq hv
  · rw [closedDiskRead,dite_eq_right h] at hz
    exact (OnePoint.coe_ne_infty readOrigin).symm hz

/-- SAME complete finite chart, now independent of any original Morse D. -/
theorem closedDiskReadMap_comp_interior :
    closedDiskReadMap.comp sourceInteriorInclusion=targetFiniteInclusion := by
  ext z
  have hz : ‖z.val‖<1 := by simpa only [OpenCore,Metric.mem_ball,dist_zero_right] using z.property
  change closedDiskRead (closedCore z)=(z : OnePoint OpenCore)
  rw [closedDiskRead]
  have hc : ‖(closedCore z).val‖<1 := hz
  rw [dite_eq_left hc]
  rfl

/-- The actual pair map of the fixed continuous closedDiskRead. -/
def closedDiskRelativeRead : integralRelativeHomology 2 sourceBoundary →ₗ[ℤ]
    integralRelativeHomology 2 targetPoint :=
  integralRelativeHomologyMap 2 closedDiskReadMap closedDiskReadMap_boundary_maps

/-- Fixed target from the genuine original sphere homeomorphism and SAME
canonical ordinary sphere class, not chosen from a wanted read coefficient. -/
def targetGenerator : integralRelativeHomology 2 targetPoint :=
  integralAbsoluteToRelative 2 targetPoint
    (integralSingularHomologyMap 2
      (⟨targetSphereHomeomorph.symm,targetSphereHomeomorph.symm.continuous⟩ :
        C(CleanSphereArcs.SphereTwo,OnePoint OpenCore)) integralCanonicalSphereClass)

#print axioms continuous_closedDiskRead
#print axioms closedDiskReadMap_boundary_maps
#print axioms closedDiskRelativeRead
#print axioms targetGenerator
end Poincare4D.ActualAllStrataLocalTwoPair
