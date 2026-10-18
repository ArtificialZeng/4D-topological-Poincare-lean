import CollaredCapSlide

/-! Correct the actual bottom inverse on a full collar, and retain properness
at the deleted top face using the collared radial product coordinates. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ProperCobordism
open Set Metric Topology
open scoped ContinuousMap
universe u
variable {X : Type u} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]

omit [T2Space X] [LocallyCompactSpace X] in
private theorem compact_lower_box (U D : Set X) (hD : IsCompact D) :
    IsCompact {w : CappedCylinder U | w.val.1 ∈ D ∧ (w.val.2 : ℝ) ≤ 1 / 2} := by
  apply IsEmbedding.subtypeVal.isCompact_iff.mpr
  have he : (Subtype.val : CappedCylinder U → X × unitInterval) ''
      {w | w.val.1 ∈ D ∧ (w.val.2 : ℝ) ≤ 1 / 2} =
      D ×ˢ {t : unitInterval | (t : ℝ) ≤ 1 / 2} := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact hw
    · intro hz
      have hzt : (z.2 : ℝ) ≤ 1 / 2 := hz.2
      have ht : z.2 < 1 := by change (z.2 : ℝ) < 1; linarith
      exact ⟨⟨z, Or.inl ht⟩, hz, rfl⟩
  rw [he]
  exact hD.prod ((isClosed_le continuous_subtype_val continuous_const).isCompact)

/-- Exact bottom retraction and a whole-cylinder proper deformation fixing
every bottom point. No pre-existing retraction, HEP, or fixed homotopy is an
input: the correction uses the supplied proper inverse homotopy itself. -/
theorem capped_bottom_strong_deformation {U : Set X} (hU : IsOpen U)
    (F : C(X, Euclidean4)) (G : C(Euclidean4, X))
    (H : (G.comp F).Homotopy (ContinuousMap.id X))
    (hF : IsProperMap F) (hG : IsProperMap G) (hH : IsProperMap H)
    (hFU : ∀ x, x ∈ U ↔ F x ∈ UnitCap Euclidean4)
    (hGU : ∀ y, y ∈ UnitCap Euclidean4 ↔ G y ∈ U)
    (hHU : ∀ s x, x ∈ U ↔ H (s, x) ∈ U) :
    ∃ (r : C(CappedCylinder U, X))
      (R : (ContinuousMap.id (CappedCylinder U)).HomotopyRel
        ((bottom U).comp r) (range (bottom U))),
      r.comp (bottom U) = ContinuousMap.id X ∧
      IsProperMap (bottom U) ∧ IsProperMap r ∧ IsProperMap R := by
  let : LocallyCompactSpace (CappedCylinder U) := (isOpen_capped hU).locallyCompactSpace
  let μ (t : unitInterval) : ℝ := min (2 * (t : ℝ)) 1
  have hμ0 (t : unitInterval) : 0 ≤ μ t :=
    le_min (mul_nonneg (by norm_num) t.property.1) (by norm_num)
  have hμ1 (t : unitInterval) : μ t ≤ 1 := min_le_right _ _
  let τ (s t : unitInterval) : unitInterval :=
    ⟨1 - (s : ℝ) * μ t, by
      have hs0 := s.property.1
      have hs1 := s.property.2
      constructor <;> nlinarith [hμ0 t, hμ1 t]⟩
  have hτ : Continuous (fun p : unitInterval × unitInterval => τ p.1 p.2) := by
    apply Continuous.subtype_mk
    change Continuous (fun p : unitInterval × unitInterval => 1 - (p.1 : ℝ) * min (2 * (p.2 : ℝ)) 1)
    fun_prop
  have hτzero (t : unitInterval) : τ 0 t = 1 := Subtype.ext (by simp [τ])
  have hτbottom (s : unitInterval) : τ s 0 = 1 := Subtype.ext (by norm_num [τ, μ])
  have hτupper (t : unitInterval) (ht : 1 / 2 ≤ (t : ℝ)) : τ 1 t = 0 := by
    apply Subtype.ext
    change 1 - (1 : ℝ) * min (2 * (t : ℝ)) 1 = 0
    rw [min_eq_right (by linarith)]
    ring
  let HF := capFamily H.toContinuousMap hHU
  have hHF : IsProperMap HF := proper_capFamily hU H.toContinuousMap hHU hH
  let J : C(unitInterval × CappedCylinder U, unitInterval × CappedCylinder U) :=
    ⟨fun p => (τ p.1 p.2.val.2, p.2),
      (hτ.comp (continuous_fst.prodMk
        (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)))).prodMk continuous_snd⟩
  have hJ : IsProperMap J := by
    apply isProperMap_of_comp_of_t2 J.continuous continuous_snd
    exact (isProperMap_snd_of_compactSpace :
      IsProperMap (Prod.snd : unitInterval × CappedCylinder U → CappedCylinder U))
  let K : C(CappedCylinder U, CappedCylinder U) :=
    (HF.comp J).comp ⟨fun w => (1, w), continuous_const.prodMk continuous_id⟩
  let A : (ContinuousMap.id (CappedCylinder U)).Homotopy K := {
    toContinuousMap := HF.comp J
    map_zero_left := by
      intro w
      apply Subtype.ext
      apply Prod.ext
      · change H (τ 0 w.val.2, w.val.1) = w.val.1
        rw [hτzero, H.apply_one]
        rfl
      · rfl
    map_one_left := fun _ => rfl }
  have hA : IsProperMap A := hHF.comp hJ
  have hAfix (s : unitInterval) (x : X) : A (s, bottom U x) = bottom U x := by
    apply Subtype.ext
    apply Prod.ext
    · change H (τ s 0, x) = x
      rw [hτbottom, H.apply_one]
      rfl
    · rfl
  let FW := capLift F hFU
  let GW := capLift G hGU
  have hFW : IsProperMap FW := proper_capLift isOpen_ball F hFU hF
  have hGW : IsProperMap GW := proper_capLift hU G hGU hG
  let Bhi : C(unitInterval × CappedCylinder U, CappedCylinder U) :=
    ⟨fun p => GW (collaredBottomSlide (p.1, FW p.2)),
      GW.continuous.comp (collaredBottomSlide.continuous.comp
        (continuous_fst.prodMk (FW.continuous.comp continuous_snd)))⟩
  have hBhi : IsProperMap Bhi :=
    hGW.comp (proper_collaredBottomSlide.comp (isProperMap_id.prodMap hFW))
  have htSlide (s t : unitInterval) : slideTime 0 (s, t) ≤ t := by
    change (1 - (s : ℝ)) * (t : ℝ) + (s : ℝ) * 0 ≤ (t : ℝ)
    nlinarith [s.property.1, t.property.1]
  let Blo : C(unitInterval × CappedCylinder U, CappedCylinder U) :=
    ⟨fun p => ⟨(H (τ 1 p.2.val.2, p.2.val.1), slideTime 0 (p.1, p.2.val.2)),
      p.2.property.elim
        (fun ht => Or.inl ((htSlide p.1 p.2.val.2).trans_lt ht))
        (fun hx => Or.inr ((hHU _ _).mp hx))⟩, by
      apply Continuous.subtype_mk
      apply Continuous.prodMk
      · apply H.continuous.comp
        exact (hτ.comp (continuous_const.prodMk
          (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)))).prodMk
            (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))
      · dsimp [slideTime]
        fun_prop⟩
  have hseam (p : unitInterval × CappedCylinder U) (ht : (p.2.val.2 : ℝ) = 1 / 2) :
      Blo p = Bhi p := by
    apply Subtype.ext
    apply Prod.ext
    · change H (τ 1 p.2.val.2, p.2.val.1) =
        G ((collaredBottomSlide (p.1, FW p.2)).val.1)
      rw [hτupper _ ht.ge, H.apply_zero,
        collaredBottomSlide_low _ _ (show ((FW p.2).val.2 : ℝ) ≤ 1 / 2 from ht.le)]
      rfl
    · rfl
  let B : C(unitInterval × CappedCylinder U, CappedCylinder U) :=
    ⟨fun p => if (p.2.val.2 : ℝ) ≤ 1 / 2 then Blo p else Bhi p,
      Blo.continuous.if_le Bhi.continuous (by fun_prop) continuous_const hseam⟩
  have hBheight (s : unitInterval) (w : CappedCylinder U) :
      (B (s, w)).val.2 = slideTime 0 (s, w.val.2) := by
    change (if (w.val.2 : ℝ) ≤ 1 / 2 then Blo (s, w) else Bhi (s, w)).val.2 = _
    split_ifs <;> rfl
  have hBzero (w : CappedCylinder U) : B (0, w) = K w := by
    change (if (w.val.2 : ℝ) ≤ 1 / 2 then Blo (0, w) else Bhi (0, w)) = K w
    split_ifs with ht
    · apply Subtype.ext
      apply Prod.ext
      · rfl
      · apply Subtype.ext
        simp [Blo, K, J, HF, slideTime, capFamily]
    · apply Subtype.ext
      apply Prod.ext
      · change G ((collaredBottomSlide (0, FW w)).val.1) = H (τ 1 w.val.2, w.val.1)
        rw [collaredBottomSlide.apply_zero, hτupper _ (le_of_not_ge ht), H.apply_zero]
        rfl
      · change slideTime 0 (0, w.val.2) = w.val.2
        apply Subtype.ext
        simp [slideTime]
  have hBfix (s : unitInterval) (x : X) : B (s, bottom U x) = bottom U x := by
    change (if ((0 : unitInterval) : ℝ) ≤ 1 / 2 then Blo (s, bottom U x)
      else Bhi (s, bottom U x)) = _
    rw [ite_eq_left (by norm_num)]
    apply Subtype.ext
    apply Prod.ext
    · change H (τ 1 0, x) = x
      rw [hτbottom, H.apply_one]
      rfl
    · apply Subtype.ext
      simp [Blo, bottom, slideTime]
  have hB : IsProperMap B := by
    apply isProperMap_iff_isCompact_preimage.mpr
    refine ⟨B.continuous, ?_⟩
    intro C hC
    let Cx : Set X := (fun w : CappedCylinder U => w.val.1) '' C
    have hCx : IsCompact Cx := hC.image (continuous_fst.comp continuous_subtype_val)
    let D : Set X := Prod.snd '' (H ⁻¹' Cx)
    have hD : IsCompact D := (hH.isCompact_preimage hCx).image continuous_snd
    let T : Set (CappedCylinder U) := {w | w.val.1 ∈ D ∧ (w.val.2 : ℝ) ≤ 1 / 2}
    have hT : IsCompact T := compact_lower_box U D hD
    apply ((isCompact_univ.prod hT).union (hBhi.isCompact_preimage hC)).of_isClosed_subset
      (hC.isClosed.preimage B.continuous)
    intro p hp
    by_cases ht : (p.2.val.2 : ℝ) ≤ 1 / 2
    · left
      refine ⟨mem_univ _, ?_, ht⟩
      have hb : B p = Blo p := ite_eq_left ht
      have hx : H (τ 1 p.2.val.2, p.2.val.1) ∈ Cx := by
        refine ⟨B p, hp, ?_⟩
        rw [hb]
        rfl
      exact ⟨(τ 1 p.2.val.2, p.2.val.1), hx, rfl⟩
    · right
      have hb : B p = Bhi p := ite_eq_right ht
      change Bhi p ∈ C
      rw [← hb]
      exact hp
  let r : C(CappedCylinder U, X) :=
    ⟨fun w => (B (1, w)).val.1,
      (continuous_fst.comp continuous_subtype_val).comp
        (B.continuous.comp (continuous_const.prodMk continuous_id))⟩
  let B' : K.Homotopy ((bottom U).comp r) := {
    toContinuousMap := B
    map_zero_left := hBzero
    map_one_left := by
      intro w
      apply Subtype.ext
      apply Prod.ext
      · rfl
      · change (B (1, w)).val.2 = 0
        rw [hBheight]
        apply Subtype.ext
        simp [slideTime] }
  have hrb : r.comp (bottom U) = ContinuousMap.id X := by
    apply ContinuousMap.ext
    intro x
    exact congrArg (fun w : CappedCylinder U => w.val.1) (hBfix 1 x)
  have hslice : IsProperMap (fun w : CappedCylinder U => ((1 : unitInterval), w)) := by
    apply isProperMap_of_comp_of_t2 (continuous_const.prodMk continuous_id) continuous_snd
    exact isProperMap_id
  have hr : IsProperMap r := by
    apply isProperMap_of_comp_of_t2 r.continuous (bottom U).continuous
    have he : (bottom U) ∘ r = fun w => B (1, w) := by
      funext w
      exact (B'.apply_one w).symm
    rw [he]
    exact hB.comp hslice
  let R₀ := A.trans B'
  have hR₀ : IsProperMap R₀ := proper_homotopy_trans A B' hA hB
  let R : (ContinuousMap.id (CappedCylinder U)).HomotopyRel
      ((bottom U).comp r) (range (bottom U)) := {
    toHomotopy := R₀
    prop' := by
      intro s w hw
      rcases hw with ⟨x, rfl⟩
      change (A.trans B') (s, bottom U x) = _
      rw [ContinuousMap.Homotopy.trans_apply]
      split_ifs
      · exact hAfix _ x
      · exact hBfix _ x }
  have hi : IsProperMap (bottom U) := by
    apply isProperMap_of_comp_of_t2 (bottom U).continuous
      (continuous_fst.comp continuous_subtype_val)
    exact (isProperMap_id : IsProperMap (id : X → X))
  exact ⟨r, R, hrb, hi, hr, hR₀⟩

end Poincare4D.ProperCobordism
