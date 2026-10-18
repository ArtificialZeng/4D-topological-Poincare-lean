import StationaryCapControl

/-! The actual transfer is a strong deformation retraction at the top end
when the actual puncture inverse homotopy is stationary on its cap. Every
homotopy is proper as one map from the complete closed-time cylinder. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ProperCobordism
open Set Metric Topology
open scoped ContinuousMap
universe u
variable {X : Type u} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]

/-- Stationary cap data produce a genuine proper strong deformation
retraction of the literal capped space onto its whole top face. -/
theorem capped_top_strong_deformation {U : Set X} (hU : IsOpen U)
    (F : C(X, Euclidean4)) (G : C(Euclidean4, X))
    (H : (G.comp F).Homotopy (ContinuousMap.id X))
    (hF : IsProperMap F) (hG : IsProperMap G) (hH : IsProperMap H)
    (hFU : ∀ x, x ∈ U ↔ F x ∈ UnitCap Euclidean4)
    (hGU : ∀ y, y ∈ UnitCap Euclidean4 ↔ G y ∈ U)
    (hHU : ∀ s x, x ∈ U ↔ H (s, x) ∈ U)
    (hfix : ∀ s x, x ∈ U → H (s, x) = x)
    (hGF : ∀ x ∈ U, G (F x) = x)
    (hFG : ∀ y ∈ UnitCap Euclidean4, F (G y) = y) :
    ∃ (r : C(CappedCylinder U, U))
      (R : (ContinuousMap.id (CappedCylinder U)).HomotopyRel
        ((top U).comp r) (range (top U))),
      r.comp (top U) = ContinuousMap.id U ∧
      IsProperMap (top U) ∧ IsProperMap r ∧ IsProperMap R := by
  let : LocallyCompactSpace (CappedCylinder U) := (isOpen_capped hU).locallyCompactSpace
  let FW := capLift F hFU
  let GW := capLift G hGU
  have hFW : IsProperMap FW := proper_capLift isOpen_ball F hFU hF
  have hGW : IsProperMap GW := proper_capLift hU G hGU hG
  let HW := cappedInverseHomotopy F G hFU hGU H hHU
  have hHW : IsProperMap HW := proper_capFamily hU H.toContinuousMap hHU hH
  have hHWfix (s : unitInterval) (x : U) : HW (s, top U x) = top U x := by
    apply Subtype.ext
    exact Prod.ext (hfix s x.val x.property) rfl
  let eU := capRestrictionEquiv F G hFU hGU hGF hFG
  let r : C(CappedCylinder U, U) :=
    (⟨eU.symm, eU.symm.continuous⟩ : C(UnitCap Euclidean4, U)).comp
      (capTopInverse.comp FW)
  have hr : IsProperMap r := eU.symm.isProperMap.comp (proper_capTopInverse.comp hFW)
  have heL : r.comp (top U) = ContinuousMap.id U := by
    apply ContinuousMap.ext
    intro x
    change eU.symm (capTopInverse (top (UnitCap Euclidean4) (eU x))) = x
    rw [capTopInverse_top, eU.symm_apply_apply]
  let S : (ContinuousMap.id (StandardCap Euclidean4)).Homotopy
      ((top (UnitCap Euclidean4)).comp capTopInverse) :=
    (capEndHomotopy (E := Euclidean4) 1).cast rfl
    (by apply ContinuousMap.ext; intro z; exact (top_capTopInverse z).symm)
  have hS : IsProperMap S := proper_capEndHomotopy 1
  have hSfix (s : unitInterval) (y : UnitCap Euclidean4) :
      S (s, top (UnitCap Euclidean4) y) = top (UnitCap Euclidean4) y := by
    change standardCapEquiv.symm
      (capRadial (top (UnitCap Euclidean4) y), slideTime 1 (s, 1)) = _
    have ht : slideTime 1 (s, 1) = 1 := Subtype.ext (by dsimp [slideTime]; ring)
    rw [ht]
    exact standardCapEquiv.symm_apply_apply (top (UnitCap Euclidean4) y)
  let Q := ((ContinuousMap.Homotopy.refl GW).comp S).compContinuousMap FW
  have hQ : IsProperMap Q := proper_homotopy_whisker S hS FW hFW GW hGW
  have hQfix (s : unitInterval) (x : U) : Q (s, top U x) = top U x := by
    change GW (S (s, top (UnitCap Euclidean4) (eU x))) = top U x
    rw [hSfix]
    apply Subtype.ext
    exact Prod.ext (hGF x.val x.property) rfl
  have heQ₀ : GW.comp ((ContinuousMap.id (StandardCap Euclidean4)).comp FW) =
      GW.comp FW := by apply ContinuousMap.ext; intro w; rfl
  have heQ₁ : GW.comp (((top (UnitCap Euclidean4)).comp capTopInverse).comp FW) =
      (top U).comp r := by apply ContinuousMap.ext; intro w; rfl
  let Q' := Q.cast heQ₀ heQ₁
  let R₀ := HW.symm.trans Q'
  have hR₀ : IsProperMap R₀ := proper_homotopy_trans HW.symm Q'
    (proper_homotopy_symm HW hHW) hQ
  have hRfix (s : unitInterval) (x : U) : R₀ (s, top U x) = top U x := by
    change (HW.symm.trans Q') (s, top U x) = _
    rw [ContinuousMap.Homotopy.trans_apply]
    split_ifs
    · exact hHWfix _ x
    · exact hQfix _ x
  let R : (ContinuousMap.id (CappedCylinder U)).HomotopyRel
      ((top U).comp r) (range (top U)) := {
    toHomotopy := R₀
    prop' := by
      intro s w hw
      rcases hw with ⟨x, rfl⟩
      exact hRfix s x }
  have hi : IsProperMap (top U) := by
    apply isProperMap_of_comp_of_t2 (top U).continuous r.continuous
    rw [show (r : CappedCylinder U → U) ∘ top U = id from congrArg DFunLike.coe heL]
    exact isProperMap_id
  exact ⟨r, R, heL, hi, hr, hR₀⟩

end Poincare4D.ProperCobordism
