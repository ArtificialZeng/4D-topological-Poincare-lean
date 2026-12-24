import Submission.P4D.Port436
import Submission.P4D.Poincare4D.Freedman.Proper.ActualCapControl
import Submission.P4D.Poincare4D.Freedman.Proper.ProperHomotopyControl

noncomputable section

/-! Transfer the explicit repaired standard radial geometry into the REAL
capped subspace. Inputs are the already proved puncture maps with exact cap
control, never the desired proper end inclusions. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ProperCobordism
open Set Metric Topology
open scoped ContinuousMap
universe u
variable {X : Type u} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]

/-- Proper bottom inverse and both whole-cylinder inverse homotopies,
constructed by the repaired standard radial map and exact cap lifts. -/
theorem capped_bottom_transfer {U : Set X} (hU : IsOpen U)
    (F : C(X,Poincare4D.Euclidean4)) (G : C(Poincare4D.Euclidean4,X))
    (H : (G.comp F).Homotopy (ContinuousMap.id X))
    (hF : IsProperMap F) (hG : IsProperMap G) (hH : IsProperMap H)
    (hFU : ∀ x, x ∈ U ↔ F x ∈ UnitCap Poincare4D.Euclidean4)
    (hGU : ∀ y, y ∈ UnitCap Poincare4D.Euclidean4 ↔ G y ∈ U)
    (hHU : ∀ s x, x ∈ U ↔ H (s,x) ∈ U) :
    ∃ (r : C(CappedCylinder U,X))
      (L : (r.comp (bottom U)).Homotopy (ContinuousMap.id X))
      (R : ((bottom U).comp r).Homotopy (ContinuousMap.id (CappedCylinder U))),
      IsProperMap (bottom U) ∧ IsProperMap r ∧ IsProperMap L ∧ IsProperMap R := by
  let : LocallyCompactSpace (CappedCylinder U) := (isOpen_capped hU).locallyCompactSpace
  let FW := capLift F hFU
  let GW := capLift G hGU
  have hFW : IsProperMap FW := proper_capLift isOpen_ball F hFU hF
  have hGW : IsProperMap GW := proper_capLift hU G hGU hG
  let HW := cappedInverseHomotopy F G hFU hGU H hHU
  have hHW : IsProperMap HW := proper_capFamily hU H.toContinuousMap hHU hH
  let r : C(CappedCylinder U,X) := G.comp (capBottomInverse.comp FW)
  have hr : IsProperMap r := hG.comp (proper_capBottomInverse.comp hFW)
  have heL : r.comp (bottom U) = G.comp F := by
    apply ContinuousMap.ext
    intro x
    change G (capBottomInverse (bottom (UnitCap Poincare4D.Euclidean4) (F x))) = G (F x)
    rw [capBottomInverse_bottom]
  let L := H.cast heL.symm rfl
  obtain ⟨_,_,_,S,hS⟩ := standard_bottom_proper_equivalence (E := Poincare4D.Euclidean4)
  let Q := ((ContinuousMap.Homotopy.refl GW).comp S).compContinuousMap FW
  have hQ : IsProperMap Q := proper_homotopy_whisker S hS FW hFW GW hGW
  have heQ₀ : GW.comp ((ContinuousMap.id (StandardCap Poincare4D.Euclidean4)).comp FW) =
      GW.comp FW := by apply ContinuousMap.ext;intro w;rfl
  have heQ₁ : GW.comp (((bottom (UnitCap Poincare4D.Euclidean4)).comp capBottomInverse).comp FW) =
      (bottom U).comp r := by apply ContinuousMap.ext;intro w;rfl
  let Q' := Q.cast heQ₀ heQ₁
  let R₀ := HW.symm.trans Q'
  have hR₀ : IsProperMap R₀ := proper_homotopy_trans HW.symm Q'
    (proper_homotopy_symm HW hHW) hQ
  have hi : IsProperMap (bottom U) := by
    apply isProperMap_of_comp_of_t2 (bottom U).continuous
      (continuous_fst.comp continuous_subtype_val)
    exact (isProperMap_id : IsProperMap (id : X → X))
  exact ⟨r,L,R₀.symm,hi,hr,hH,proper_homotopy_symm R₀ hR₀⟩

/-- Actual cap homeomorphism from the explicitly inverse chart-tail maps. -/
def capRestrictionEquiv {U : Set X}
    (F : C(X,Poincare4D.Euclidean4)) (G : C(Poincare4D.Euclidean4,X))
    (hFU : ∀ x, x ∈ U ↔ F x ∈ UnitCap Poincare4D.Euclidean4)
    (hGU : ∀ y, y ∈ UnitCap Poincare4D.Euclidean4 ↔ G y ∈ U)
    (hGF : ∀ x ∈ U, G (F x) = x)
    (hFG : ∀ y ∈ UnitCap Poincare4D.Euclidean4, F (G y) = y) : U ≃ₜ UnitCap Poincare4D.Euclidean4 where
  toFun x := ⟨F x, (hFU x).mp x.property⟩
  invFun y := ⟨G y, (hGU y).mp y.property⟩
  left_inv x := Subtype.ext (hGF x x.property)
  right_inv y := Subtype.ext (hFG y y.property)
  continuous_toFun := (F.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (G.continuous.comp continuous_subtype_val).subtype_mk _

/-- Proper top inverse and both whole-cylinder inverse homotopies. The
actual cap is carried by the chart-tail inverse, not by a projection. -/
theorem capped_top_transfer {U : Set X} (hU : IsOpen U)
    (F : C(X,Poincare4D.Euclidean4)) (G : C(Poincare4D.Euclidean4,X))
    (H : (G.comp F).Homotopy (ContinuousMap.id X))
    (hF : IsProperMap F) (hG : IsProperMap G) (hH : IsProperMap H)
    (hFU : ∀ x, x ∈ U ↔ F x ∈ UnitCap Poincare4D.Euclidean4)
    (hGU : ∀ y, y ∈ UnitCap Poincare4D.Euclidean4 ↔ G y ∈ U)
    (hHU : ∀ s x, x ∈ U ↔ H (s,x) ∈ U)
    (hGF : ∀ x ∈ U, G (F x) = x)
    (hFG : ∀ y ∈ UnitCap Poincare4D.Euclidean4, F (G y) = y) :
    ∃ (r : C(CappedCylinder U,U))
      (L : (r.comp (top U)).Homotopy (ContinuousMap.id U))
      (R : ((top U).comp r).Homotopy (ContinuousMap.id (CappedCylinder U))),
      IsProperMap (top U) ∧ IsProperMap r ∧ IsProperMap L ∧ IsProperMap R := by
  let : LocallyCompactSpace (CappedCylinder U) := (isOpen_capped hU).locallyCompactSpace
  let FW := capLift F hFU
  let GW := capLift G hGU
  have hFW : IsProperMap FW := proper_capLift isOpen_ball F hFU hF
  have hGW : IsProperMap GW := proper_capLift hU G hGU hG
  let HW := cappedInverseHomotopy F G hFU hGU H hHU
  have hHW : IsProperMap HW := proper_capFamily hU H.toContinuousMap hHU hH
  let eU := capRestrictionEquiv F G hFU hGU hGF hFG
  let r : C(CappedCylinder U,U) :=
    (⟨eU.symm,eU.symm.continuous⟩ : C(UnitCap Poincare4D.Euclidean4,U)).comp
      (capTopInverse.comp FW)
  have hr : IsProperMap r := eU.symm.isProperMap.comp (proper_capTopInverse.comp hFW)
  have heL : r.comp (top U) = ContinuousMap.id U := by
    apply ContinuousMap.ext
    intro x
    change eU.symm (capTopInverse (top (UnitCap Poincare4D.Euclidean4) (eU x))) = x
    rw [capTopInverse_top,eU.symm_apply_apply]
  let L := (ContinuousMap.Homotopy.refl (ContinuousMap.id U)).cast heL.symm rfl
  have hL : IsProperMap L := isProperMap_snd_of_compactSpace
  obtain ⟨_,_,_,S,hS⟩ := standard_top_proper_equivalence (E := Poincare4D.Euclidean4)
  let Q := ((ContinuousMap.Homotopy.refl GW).comp S).compContinuousMap FW
  have hQ : IsProperMap Q := proper_homotopy_whisker S hS FW hFW GW hGW
  have heQ₀ : GW.comp ((ContinuousMap.id (StandardCap Poincare4D.Euclidean4)).comp FW) =
      GW.comp FW := by apply ContinuousMap.ext;intro w;rfl
  have heQ₁ : GW.comp (((top (UnitCap Poincare4D.Euclidean4)).comp capTopInverse).comp FW) =
      (top U).comp r := by apply ContinuousMap.ext;intro w;rfl
  let Q' := Q.cast heQ₀ heQ₁
  let R₀ := HW.symm.trans Q'
  have hR₀ : IsProperMap R₀ := proper_homotopy_trans HW.symm Q'
    (proper_homotopy_symm HW hHW) hQ
  have hi : IsProperMap (top U) := by
    apply isProperMap_of_comp_of_t2 (top U).continuous r.continuous
    rw [show (r : CappedCylinder U → U) ∘ top U = id from congrArg DFunLike.coe heL]
    exact isProperMap_id
  exact ⟨r,L,R₀.symm,hi,hr,hL,proper_homotopy_symm R₀ hR₀⟩

end Poincare4D.ProperCobordism
