import ActualOpenHandleChart

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOriginalTwoHandleCollapse
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open DifferentialGeometry.Topology.Handle ProperMorseHandleAttachment
open ActualOriginalNormalTubeCollapse

variable {H X : Type} [TopologicalSpace H] [TopologicalSpace X] [T2Space X]
  [ChartedSpace H X] {I : ModelWithCorners ℝ (MorseModel 5) H} {g : X → ℝ} {c : ℝ}

/-- Actual physical read; continuity at the whole attaching face is supplied
by compactness of the ENTIRE cocore3disk and the original carrier's Hausdorff topology. -/
def actualCarrierCollapse (D : MorseChart 5 2 (by decide) c I g) (hg : Continuous g) :
    C(carrier D,OnePoint OpenCore) :=
  ⟨carrierCollapse D hg (actualOpenHandleChart D hg),
    openProductCollapse_continuous (carrierOpen D hg) (actualOpenHandleChart D hg)⟩

theorem actualCarrierCollapse_infty_iff (D : MorseChart 5 2 (by decide) c I g)
    (hg : Continuous g) (x : carrier D) :
    actualCarrierCollapse D hg x=OnePoint.infty ↔ x∈carrierLower D := by
  change openProductCollapse (carrierOpen D hg) (actualOpenHandleChart D hg) x=OnePoint.infty ↔ _
  rw [openProductCollapse_infty_iff]
  change (¬c-handleHeight D<g x.val) ↔ g x.val≤c-handleHeight D
  exact not_lt

theorem actualCarrierCollapse_apply (D : MorseChart 5 2 (by decide) c I g)
    (hg : Continuous g) (w : OpenCore × ClosedCell 3) :
    actualCarrierCollapse D hg (handlePoint D (interiorHandle w))=(w.1 : OnePoint OpenCore) := by
  change openProductCollapse (carrierOpen D hg) (actualOpenHandleChart D hg)
    ((actualOpenHandleChart D hg w).val)=_
  exact openProductCollapse_apply _ _ _

/-- Complete physical fibres, not only a local formula or one selected point. -/
theorem actualCarrierCollapse_fibre (D : MorseChart 5 2 (by decide) c I g)
    (hg : Continuous g) (u : OpenCore) :
    actualCarrierCollapse D hg ⁻¹' {(u : OnePoint OpenCore)}=
      range (fun v : ClosedCell 3=>handlePoint D (closedCore u,v)) := by
  have hh := openProductCollapse_preimage_finite (carrierOpen D hg) (actualOpenHandleChart D hg) {u}
  rw [Set.image_singleton] at hh
  change openProductCollapse (carrierOpen D hg) (actualOpenHandleChart D hg) ⁻¹' {_}=_
  rw [hh]
  ext x
  constructor
  · rintro ⟨w,⟨hw,_⟩,hwx⟩
    have hw' : w.1=u := hw
    refine ⟨w.2,?_⟩
    change (actualOpenHandleChart D hg w).val=x at hwx
    rw [actualOpenHandleChart_value] at hwx
    simpa only [interiorHandle,hw'] using hwx
  · rintro ⟨v,rfl⟩
    exact ⟨(u,v),⟨rfl,mem_univ _⟩,rfl⟩

theorem chartCollapseProperty_holds (D : MorseChart 5 2 (by decide) c I g)
    (hg : Continuous g) : chartCollapseProperty D hg := by
  refine ⟨actualOpenHandleChart D hg,actualOpenHandleChart_value D hg,
    (actualCarrierCollapse D hg).continuous,?_,?_,?_⟩
  · exact actualCarrierCollapse_infty_iff D hg
  · exact actualCarrierCollapse_apply D hg
  · exact actualCarrierCollapse_fibre D hg

end Poincare4D.ActualOriginalTwoHandleCollapse
