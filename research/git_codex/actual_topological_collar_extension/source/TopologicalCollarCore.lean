import TopologicalCollarTarget

noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
open Poincare4D.ActualRegularCollarIsotopyExtension
  (collarInterval collarCutoff contDiff_collarCutoff collarCutoff_mem collarCutoff_out collarCutoff_one)

namespace Poincare4D.ActualTopologicalCollarExtension

section Product
variable {X : Type} [TopologicalSpace X] {a b : ℝ}
variable (Ψ : ℝ → X ≃ₜ X) (χ : ℝ → ℝ)

/-- The actual time rescaling in a product collar is jointly continuous. -/
theorem continuous_scale (hχ : Continuous χ) :
    Continuous (fun z : ℝ × (collarInterval a b × X) => (z.1 * χ z.2.1.val, z.2.2)) :=
  (continuous_fst.mul (hχ.comp (continuous_subtype_val.comp
    (continuous_fst.comp continuous_snd)))).prodMk (continuous_snd.comp continuous_snd)

/-- No smoothness of Ψ is used: the literal forward/inverse product maps. -/
def productFamily (hΨ : Continuous (fun z : ℝ × X => Ψ z.1 z.2))
    (hΨi : Continuous (fun z : ℝ × X => (Ψ z.1).symm z.2))
    (hχ : Continuous χ) (t : ℝ) :
    (collarInterval a b × X) ≃ₜ (collarInterval a b × X) where
  toFun p := (p.1, Ψ (t * χ p.1.val) p.2)
  invFun p := (p.1, (Ψ (t * χ p.1.val)).symm p.2)
  left_inv p := Prod.ext rfl ((Ψ _).symm_apply_apply p.2)
  right_inv p := Prod.ext rfl ((Ψ _).apply_symm_apply p.2)
  continuous_toFun := continuous_fst.prodMk
    ((hΨ.comp (continuous_scale χ hχ)).comp (continuous_const.prodMk continuous_id))
  continuous_invFun := continuous_fst.prodMk
    ((hΨi.comp (continuous_scale χ hχ)).comp (continuous_const.prodMk continuous_id))
end Product

/-- Full frozen pure-topological collar extension; the ambient map is actually
constructed by open-subset identity extension with the compact literal image.
This produces a genuine jointly continuous isotopy, not just individual maps. -/
theorem topologicalCollarExtensionTarget_holds : topologicalCollarExtensionTarget := by
  intro W X _ _ _ a b O F s hs K hK Ψ hΨ0 hΨ hΨi hΨfix
  obtain ⟨has, hsb⟩ := hs
  let d := min (s - a) (b - s)
  have hd0 : 0 < d := lt_min (by linarith) (by linarith)
  have hda : d ≤ s - a := min_le_left _ _
  have hdb : d ≤ b - s := min_le_right _ _
  let sm := s - d / 2
  let im := s - d / 4
  let ip := s + d / 4
  let sp := s + d / 2
  have hsmi : sm < im := by dsimp [sm, im]; linarith
  have hipp : ip < sp := by dsimp [ip, sp]; linarith
  have hasm : a < sm := by dsimp [sm]; linarith
  have hspb : sp < b := by dsimp [sp]; linarith
  let χ := collarCutoff sm im ip sp
  have hχ : Continuous χ := contDiff_collarCutoff.continuous
  have hχout : ∀ h, h ∉ Ioo sm sp → χ h = 0 := fun _ hh => collarCutoff_out hsmi hipp hh
  have hχone : ∀ h ∈ Icc im ip, χ h = 1 := fun _ hh => collarCutoff_one hsmi hipp hh
  let D := productFamily (a := a) (b := b) Ψ χ hΨ hΨi hχ
  let Kp : Set (collarInterval a b × X) := {p | p.1.val ∈ Icc sm sp ∧ p.2 ∈ K}
  have hKp : IsCompact Kp := by
    have hb : IsCompact {h : collarInterval a b | h.val ∈ Icc sm sp} := by
      rw [Subtype.isCompact_iff]
      have he : Subtype.val '' {h : collarInterval a b | h.val ∈ Icc sm sp} = Icc sm sp := by
        ext h
        constructor
        · rintro ⟨q, hq, rfl⟩; exact hq
        · intro hh
          exact ⟨⟨h, show h ∈ Ioo a b from ⟨lt_of_lt_of_le hasm hh.1,
            lt_of_le_of_lt hh.2 hspb⟩⟩, hh, rfl⟩
      rw [he]
      exact isCompact_Icc
    exact hb.prod hK
  have hDfix : ∀ t p, p ∉ Kp → D t p = p := by
    intro t p hp
    refine Prod.ext rfl ?_
    change Ψ (t * χ p.1.val) p.2 = p.2
    by_cases hh : p.1.val ∈ Icc sm sp
    · exact hΨfix _ _ (fun hk => hp ⟨hh, hk⟩)
    · rw [hχout _ (fun h => hh (Ioo_subset_Icc_self h)), mul_zero, hΨ0]
      rfl
  have hD : Continuous (fun z : ℝ × (collarInterval a b × X) => D z.1 z.2) :=
    (continuous_fst.comp continuous_snd).prodMk (hΨ.comp (continuous_scale χ hχ))
  have hDi : Continuous (fun z : ℝ × (collarInterval a b × X) => (D z.1).symm z.2) :=
    (continuous_fst.comp continuous_snd).prodMk (hΨi.comp (continuous_scale χ hχ))
  let R : ℝ → O ≃ₜ O := fun t => F.symm.trans ((D t).trans F)
  have hR : Continuous (fun z : ℝ × O => R z.1 z.2) :=
    F.continuous.comp (hD.comp (continuous_fst.prodMk (F.symm.continuous.comp continuous_snd)))
  have hRi : Continuous (fun z : ℝ × O => (R z.1).symm z.2) :=
    F.continuous.comp (hDi.comp (continuous_fst.prodMk (F.symm.continuous.comp continuous_snd)))
  have hS : IsCompact (support O F sm sp K) :=
    hKp.image (continuous_subtype_val.comp F.continuous)
  have hSO : support O F sm sp K ⊆ (O : Set W) := by
    rintro y ⟨p, _, rfl⟩
    exact (F p).property
  have hRfix : ∀ t (x : O), x.val ∉ support O F sm sp K → R t x = x := by
    intro t x hx
    have hp : F.symm x ∉ Kp := by
      intro hp
      apply hx
      exact ⟨F.symm x, hp, congrArg Subtype.val (F.apply_symm_apply x)⟩
    change F (D t (F.symm x)) = x
    rw [hDfix t _ hp, F.apply_symm_apply]
  obtain ⟨H, hH, hHi, hform, hformi, hfix, hrefl⟩ :=
    OpenSubsetHomeomorph.exists_identityExtension O hS.isClosed hSO R hR hRi hRfix
  have hR0 : R 0 = Homeomorph.refl O := by
    apply Homeomorph.ext
    intro x
    change F ((F.symm x).1, Ψ (0 * χ (F.symm x).1.val) (F.symm x).2) = x
    rw [zero_mul, hΨ0]
    exact F.apply_symm_apply x
  have hF : ∀ t p, H t (F p).val = (F (p.1, Ψ (t * χ p.1.val) p.2)).val := by
    intro t p
    rw [hform t _ (F p).property]
    change (F (D t (F.symm (F p)))).val = _
    rw [F.symm_apply_apply]
    rfl
  have hFi : ∀ t p, (H t).symm (F p).val =
      (F (p.1, (Ψ (t * χ p.1.val)).symm p.2)).val := by
    intro t p
    rw [hformi t _ (F p).property]
    change (F ((D t).symm (F.symm (F p)))).val = _
    rw [F.symm_apply_apply]
    rfl
  refine ⟨sm, sp, χ, H, hasm, ?_, ?_, hspb, hχ, fun h => collarCutoff_mem h, hχout,
    ⟨im, ip, hsmi, ?_, ?_, hipp, hχone⟩, hrefl 0 hR0, hH, hHi, hF, hFi, ?_, hS, hSO, hfix, ?_, ?_, ?_⟩
  · dsimp [sm]; linarith
  · dsimp [sp]; linarith
  · dsimp [im]; linarith
  · dsimp [ip]; linarith
  · intro t p hp
    rw [hF, hp, mul_one]
  · intro t y hy
    have he := hform t y hy
    have hmem : H t y ∈ O := by rw [he]; exact (R t ⟨y, hy⟩).property
    refine ⟨hmem, ?_⟩
    have e : (⟨H t y, hmem⟩ : O) = R t ⟨y, hy⟩ := Subtype.ext he
    rw [e]
    change (F.symm (F (D t (F.symm ⟨y, hy⟩)))).1 = _
    rw [F.symm_apply_apply]
    rfl
  · intro t y hy
    have he := hformi t y hy
    have hmem : (H t).symm y ∈ O := by rw [he]; exact ((R t).symm ⟨y, hy⟩).property
    refine ⟨hmem, ?_⟩
    have e : (⟨(H t).symm y, hmem⟩ : O) = (R t).symm ⟨y, hy⟩ := Subtype.ext he
    rw [e]
    change (F.symm (F ((D t).symm (F.symm ⟨y, hy⟩)))).1 = _
    rw [F.symm_apply_apply]
    rfl
  · intro Z hZ t y hy
    exact hfix t y (fun hk => Set.disjoint_left.mp hZ hy hk)

end Poincare4D.ActualTopologicalCollarExtension
