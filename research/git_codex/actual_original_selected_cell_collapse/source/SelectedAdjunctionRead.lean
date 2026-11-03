import SelectedDiscardedTrace
import SelectedPhysicalChart

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOriginalSelectedCellCollapse
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle
open ProperCobordism ProperJointHandles AllStrataCommonCut
open ActualOriginalTwoHandleCollapse ActualOriginalNormalTubeCollapse
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P] [T2Space P]
  {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ}
  {f₀ : P→ℝ} {f₁ : U→ℝ} {u v c ε : ℝ} {N : Set (CappedCylinder (U:Set P))}
  {F : JointFamily U g f₀ f₁ u v N}

def selectedAdjunctionOpen (T : CutFamily F c ε)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (hg : Continuous g) : Opens T.adjunction :=
  ⟨(T.unionHomeomorph hg) ⁻¹' (selectedPhysicalOpen T p hg : Set (fullPhysicalCarrier T)),
    (selectedPhysicalOpen T p hg).isOpen.preimage (T.unionHomeomorph hg).continuous⟩

def physicalAdjunctionOpenHomeomorph (T : CutFamily F c ε)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (hg : Continuous g) :
    selectedPhysicalOpen T p hg ≃ₜ selectedAdjunctionOpen T p hg :=
  (T.unionHomeomorph hg).symm.subtype (fun y=>by
    change y∈selectedPhysicalOpen T p hg ↔
      (T.unionHomeomorph hg) ((T.unionHomeomorph hg).symm y)∈selectedPhysicalOpen T p hg
    rw [(T.unionHomeomorph hg).apply_symm_apply])

def actualSelectedAdjunctionChart (T : CutFamily F c ε)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2)
    (hg : Continuous g) : OpenCore × ClosedCell 3 ≃ₜ selectedAdjunctionOpen T p hg :=
  (actualSelectedPhysicalChart T p h₂ hg).trans (physicalAdjunctionOpenHomeomorph T p hg)

theorem selectedAdjunctionOpen_set (T : CutFamily F c ε)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (hg : Continuous g) :
    (selectedAdjunctionOpen T p hg : Set T.adjunction)=(discardedStrata T p)ᶜ := by
  ext z
  change ((T.unionHomeomorph hg z).val∉discardedPhysical T p) ↔ z∉discardedStrata T p
  exact not_congr (unionHomeomorph_discarded_iff T p hg z)

theorem actualSelectedAdjunctionChart_value (T : CutFamily F c ε)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2)
    (hg : Continuous g) (w : OpenCore × ClosedCell 3) :
    (actualSelectedAdjunctionChart T p h₂ hg w).val=selectedPoint T p h₂ (interiorHandle w) := by
  apply (T.unionHomeomorph hg).injective
  have hv : (actualSelectedAdjunctionChart T p h₂ hg w).val=
      (T.unionHomeomorph hg).symm (actualSelectedPhysicalChart T p h₂ hg w).val := rfl
  rw [hv,(T.unionHomeomorph hg).apply_symm_apply]
  apply Subtype.ext
  exact actualSelectedPhysicalChart_value T p h₂ hg w

/-- Genuine continuous read on the ENTIRE original sigma adjunction. -/
def selectedAdjunctionRead (T : CutFamily F c ε)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2)
    (hg : Continuous g) : C(T.adjunction,OnePoint OpenCore) := by
  have : T2Space T.adjunction := (T.unionHomeomorph hg).isEmbedding.t2Space
  exact ⟨openProductCollapse (selectedAdjunctionOpen T p hg) (actualSelectedAdjunctionChart T p h₂ hg),
    openProductCollapse_continuous _ _⟩

theorem selectedAdjunctionRead_infty_iff (T : CutFamily F c ε)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2)
    (hg : Continuous g) (z : T.adjunction) :
    selectedAdjunctionRead T p h₂ hg z=OnePoint.infty ↔ z∈discardedStrata T p := by
  change openProductCollapse (selectedAdjunctionOpen T p hg) (actualSelectedAdjunctionChart T p h₂ hg) z=_ ↔ _
  rw [openProductCollapse_infty_iff]
  change (¬ (T.unionHomeomorph hg z).val∉discardedPhysical T p) ↔ z∈discardedStrata T p
  rw [not_not]
  exact unionHomeomorph_discarded_iff T p hg z

theorem selectedAdjunctionRead_interior (T : CutFamily F c ε)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2)
    (hg : Continuous g) (w : OpenCore × ClosedCell 3) :
    selectedAdjunctionRead T p h₂ hg (selectedPoint T p h₂ (interiorHandle w))=(w.1 : OnePoint OpenCore) := by
  rw [←actualSelectedAdjunctionChart_value T p h₂ hg w]
  exact openProductCollapse_apply _ _ _

theorem selectedAdjunctionRead_closed_cell (T : CutFamily F c ε)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2)
    (hg : Continuous g) (a : ClosedCell 2) (b : ClosedCell 3) :
    selectedAdjunctionRead T p h₂ hg (selectedPoint T p h₂ (a,b))=closedDiskRead a := by
  by_cases ha : ‖a.val‖<1
  · let z : OpenCore := ⟨a.val,by simpa only [OpenCore,Metric.mem_ball,dist_zero_right] using ha⟩
    have hz : closedCore z=a := Subtype.ext rfl
    have hh := selectedAdjunctionRead_interior T p h₂ hg (z,b)
    simpa only [interiorHandle,hz,closedDiskRead,dite_eq_left ha] using hh
  · rw [closedDiskRead,dite_eq_right ha]
    apply (selectedAdjunctionRead_infty_iff T p h₂ hg _).mpr
    apply (unionHomeomorph_discarded_iff T p hg _).mp
    change selectedPhysical T p h₂ (a,b)∈discardedPhysical T p
    exact Or.inl ((selectedPhysical_lower_iff T p h₂ (a,b)).mpr
      (le_antisymm a.property (le_of_not_gt ha)))

theorem selectedAdjunctionRead_fibre (T : CutFamily F c ε)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2)
    (hg : Continuous g) (a : OpenCore) :
    selectedAdjunctionRead T p h₂ hg ⁻¹' {(a : OnePoint OpenCore)}=
      range (fun b : ClosedCell 3=>selectedPoint T p h₂ (closedCore a,b)) := by
  have hh := openProductCollapse_preimage_finite (selectedAdjunctionOpen T p hg)
    (actualSelectedAdjunctionChart T p h₂ hg) {a}
  rw [Set.image_singleton] at hh
  change openProductCollapse _ _ ⁻¹' {_}=_
  rw [hh]
  ext x
  constructor
  · rintro ⟨w,⟨hw,_⟩,hwx⟩
    have hw' : w.1=a := hw
    refine ⟨w.2,?_⟩
    change (actualSelectedAdjunctionChart T p h₂ hg w).val=x at hwx
    rw [actualSelectedAdjunctionChart_value] at hwx
    simpa only [interiorHandle,hw'] using hwx
  · rintro ⟨b,rfl⟩
    exact ⟨(a,b),⟨rfl,mem_univ _⟩,actualSelectedAdjunctionChart_value T p h₂ hg (a,b)⟩

theorem selectedCellCollapseProperty_holds (T : CutFamily F c ε)
    (p : InteriorAt (g:=g) (u:=u) (v:=v) c) (h₂ : F.interior.k p.val=2)
    (hg : Continuous g) : selectedCellCollapseProperty T p h₂ :=
  ⟨selectedAdjunctionOpen T p hg,actualSelectedAdjunctionChart T p h₂ hg,
    selectedAdjunctionOpen_set T p hg,actualSelectedAdjunctionChart_value T p h₂ hg,
    selectedAdjunctionRead T p h₂ hg,selectedAdjunctionRead_infty_iff T p h₂ hg,
    selectedAdjunctionRead_closed_cell T p h₂ hg,selectedAdjunctionRead_fibre T p h₂ hg⟩

end Poincare4D.ActualOriginalSelectedCellCollapse
#print axioms Poincare4D.ActualOriginalSelectedCellCollapse.selectedCellCollapseProperty_holds
