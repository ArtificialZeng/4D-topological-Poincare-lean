import H3YModelBStage

/-! # H3YModelBCompl — Exact coverage `Wfinal = Kmodelᶜ` and `modelB_negligible` (MODEL)
Part 3 of the 25-set union chain proving `modelB_negligible : Pi1Negligible (X := ModelFour) Kmodel`
for the T2 B-active MODEL inhabitant (`bActiveModelPackageR5F`). -/
noncomputable section
set_option autoImplicit false

open Set Function Metric Topology TopologicalSpace
open scoped ContinuousMap unitInterval

namespace Poincare4D.H3Y.Model

open Poincare4D.H3Y
open Poincare4D.Section10Skeleton (Pi1Negligible)

private theorem WA_sub_Kcompl : WA ⊆ Kmodelᶜ := by
  intro x hx; unfold WA at hx
  rcases hx with ((((((hx | hx) | hx) | hx) | hx) | hx) | hx) | hx
  · exact hx.1
  · exact hSubA1 hx
  · exact hSubA2 hx
  · exact hSubA3 hx
  · exact hSubShad false (Or.inl rfl) hx
  · exact hSubShad false (Or.inr rfl) hx
  · exact hSubShad true (Or.inl rfl) hx
  · exact hSubShad true (Or.inr rfl) hx

private theorem WB_sub_Kcompl : WB ⊆ Kmodelᶜ := by
  intro x hx; unfold WB at hx
  rcases hx with (((hx | hx) | hx) | hx) | hx
  · exact WA_sub_Kcompl hx
  · exact hSubB (fun q h => ⟨abs_lt.mpr ⟨by linarith [h.1], h.2.1⟩, h.2.2⟩) (fun q h => Or.inl (by rw [abs_of_pos (by linarith [h.1])]; exact h.1)) hx
  · exact hSubB (fun q h => ⟨abs_lt.mpr ⟨by linarith [h.1], by linarith [h.2.1]⟩, h.2.2⟩) (fun q h => Or.inl (by rw [abs_of_neg (by linarith [h.2.1])]; linarith [h.2.1])) hx
  · exact hSubB (fun q h => ⟨h.1, abs_lt.mpr ⟨by linarith [h.2.1], h.2.2⟩⟩) (fun q h => Or.inr (by rw [abs_of_pos (by linarith [h.2.1])]; exact h.2.1)) hx
  · exact hSubB (fun q h => ⟨h.1, abs_lt.mpr ⟨by linarith [h.2.1], by linarith [h.2.2]⟩⟩) (fun q h => Or.inr (by rw [abs_of_neg (by linarith [h.2.2])]; linarith [h.2.2])) hx

private theorem WC_sub_Kcompl : WC ⊆ Kmodelᶜ := by
  intro x hx; unfold WC at hx
  rcases hx with (((hx | hx) | hx) | hx) | hx
  · exact WB_sub_Kcompl hx
  · exact hSubC (Or.inl rfl) (fun q h => ⟨abs_lt.mpr ⟨by linarith [h.1], h.2.1⟩, by linarith [h.1]⟩) hx
  · exact hSubC (Or.inl rfl) (fun q h => ⟨abs_lt.mpr ⟨by linarith [h.1], by linarith [h.2.1]⟩, by linarith [h.2.1]⟩) hx
  · exact hSubC (Or.inr rfl) (fun q h => ⟨abs_lt.mpr ⟨by linarith [h.1], h.2.1⟩, by linarith [h.1]⟩) hx
  · exact hSubC (Or.inr rfl) (fun q h => ⟨abs_lt.mpr ⟨by linarith [h.1], by linarith [h.2.1]⟩, by linarith [h.2.1]⟩) hx

private theorem WD_sub_Kcompl : WD ⊆ Kmodelᶜ := by
  intro x hx; unfold WD at hx
  rcases hx with (((((hx | hx) | hx) | hx) | hx) | hx) | hx
  · exact WC_sub_Kcompl hx
  · exact liftOpen_sub_Kcompl (fun _ h => ⟨h.1, h.2.1⟩) (fun q h => ⟨h.1, abs_lt.mpr ⟨by linarith [h.2.1], h.2.2⟩⟩)
      (fun _ _ q h hd => by linarith [h.2.1, hd.2]) (fun _ hp _ _ ha => by linarith [hp.2.2.2.2, ha.1])
      (fun _ hp _ _ ht => by linarith [hp.2.2.2.1, (mu_le_half_bounds_mk ht.1).1]) hx
  · exact liftOpen_sub_Kcompl (fun _ h => ⟨h.1, h.2.1⟩) (fun q h => ⟨h.1, abs_lt.mpr ⟨by linarith [h.2.1], by linarith [h.2.2]⟩⟩)
      (fun _ _ q h hd => by linarith [h.2.2, hd.2]) (fun _ hp _ _ ha => by linarith [hp.2.2.2.2, ha.1])
      (fun _ hp _ _ ht => by linarith [hp.2.2.2.1, (mu_le_half_bounds_mk ht.1).1]) hx
  · exact liftOpen_sub_Kcompl (fun _ h => ⟨abs_lt.mpr ⟨by linarith [h.1], h.2.1⟩, abs_lt.mpr ⟨h.2.2.1, by linarith [h.2.2.2]⟩⟩)
      (fun q h => ⟨h.1, abs_lt.mpr ⟨by linarith [h.2.1], h.2.2⟩⟩)
      (fun _ _ q h hd => by linarith [h.2.1, hd.2]) (fun _ hp _ _ ha => by nlinarith [hp.1, ha.1])
      (fun _ hp _ _ ht => by linarith [hp.2.2.2, (mu_le_half_bounds_mk ht.1).1]) hx
  · exact liftOpen_sub_Kcompl (fun _ h => ⟨abs_lt.mpr ⟨by linarith [h.1], h.2.1⟩, abs_lt.mpr ⟨h.2.2.1, by linarith [h.2.2.2]⟩⟩)
      (fun q h => ⟨h.1, abs_lt.mpr ⟨by linarith [h.2.1], by linarith [h.2.2]⟩⟩)
      (fun _ _ q h hd => by linarith [h.2.2, hd.2]) (fun _ hp _ _ ha => by nlinarith [hp.1, ha.1])
      (fun _ hp _ _ ht => by linarith [hp.2.2.2, (mu_le_half_bounds_mk ht.1).1]) hx
  · exact liftOpen_sub_Kcompl (fun _ h => ⟨abs_lt.mpr ⟨h.1, by linarith [h.2.1]⟩, abs_lt.mpr ⟨h.2.2.1, by linarith [h.2.2.2]⟩⟩)
      (fun q h => ⟨h.1, abs_lt.mpr ⟨by linarith [h.2.1], h.2.2⟩⟩)
      (fun _ _ q h hd => by linarith [h.2.1, hd.2]) (fun _ hp _ _ ha => by nlinarith [hp.2.1, ha.1])
      (fun _ hp _ _ ht => by linarith [hp.2.2.2, (mu_le_half_bounds_mk ht.1).1]) hx
  · exact liftOpen_sub_Kcompl (fun _ h => ⟨abs_lt.mpr ⟨h.1, by linarith [h.2.1]⟩, abs_lt.mpr ⟨h.2.2.1, by linarith [h.2.2.2]⟩⟩)
      (fun q h => ⟨h.1, abs_lt.mpr ⟨by linarith [h.2.1], by linarith [h.2.2]⟩⟩)
      (fun _ _ q h hd => by linarith [h.2.2, hd.2]) (fun _ hp _ _ ha => by nlinarith [hp.2.1, ha.1])
      (fun _ hp _ _ ht => by linarith [hp.2.2.2, (mu_le_half_bounds_mk ht.1).1]) hx

theorem Wfinal_eq_Kcompl : Wfinal = Kmodelᶜ := by
  ext x; constructor
  · intro hx; unfold Wfinal at hx
    rcases hx with (((hx | hx) | hx) | hx) | hx
    · exact WD_sub_Kcompl hx
    · exact hSubQ (Or.inl rfl) (Or.inl rfl) hx
    · exact hSubQ (Or.inr rfl) (Or.inl rfl) hx
    · exact hSubQ (Or.inl rfl) (Or.inr rfl) hx
    · exact hSubQ (Or.inr rfl) (Or.inr rfl) hx
  · intro hxK
    have inWD : ∀ y ∈ WD, y ∈ Wfinal := fun _ h => Or.inl (Or.inl (Or.inl (Or.inl h)))
    have inWC : ∀ y ∈ WC, y ∈ Wfinal := fun _ h => inWD _ (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))))
    have inWB : ∀ y ∈ WB, y ∈ Wfinal := fun _ h => inWC _ (Or.inl (Or.inl (Or.inl (Or.inl h))))
    have inWA : ∀ y ∈ WA, y ∈ Wfinal := fun _ h => inWB _ (Or.inl (Or.inl (Or.inl (Or.inl h))))
    by_cases hm : x ∈ Mtop
    · exact inWA x (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (And.intro hxK hm))))))))
    · have ht0 : x.val.2 = 0 := by
        have hnn : 0 ≤ x.val.2 := by rcases x.property with h | h | ⟨-, h, -⟩ <;> linarith
        by_contra hne; exact hm (Or.inl (lt_of_le_of_ne hnn (Ne.symm hne)))
      have hcl : x.val.1 ∈ clU1 := by by_contra hn; exact hm (Or.inr hn)
      have hU2 : x.val.1 ∈ U2 := ⟨by linarith [hcl.1], by linarith [hcl.2.1], by linarith [hcl.2.2.1], by linarith [hcl.2.2.2]⟩
      have hB : (x.val.1 2, x.val.1 3) ∈ Bbox := ⟨hU2.2.2.1, hU2.2.2.2⟩
      have hnotD : ¬(x.val.1 1 = 0 ∧ x.val.1 3 = 0) := fun hd => hxK (Or.inl (Or.inl (by
        obtain ⟨s, hs⟩ := (dStd_mem_U2_iff hU2).mpr ((mem_modelD_iff _).mpr ⟨hd.1, hd.2⟩)
        exact ⟨s, Subtype.ext (Prod.ext hs ht0.symm)⟩)))
      have hnotA : ¬(x.val.1 0 ^ 2 + x.val.1 1 ^ 2 = 1 ∧ x.val.1 2 = 0) := fun ha => hxK (Or.inl (Or.inr (by
        obtain ⟨s, hs⟩ := (aStd_mem_U2_iff hU2).mpr ((mem_modelA_iff _).mpr ⟨ha.1, ha.2⟩)
        exact ⟨s, Subtype.ext (Prod.ext hs ht0.symm)⟩)))
      have hnotT : ¬(mu (⟨x.val.1 0, x.val.1 1⟩ - c0) ≤ 1 / 2 ∧ |x.val.1 2| ≤ 1 / 8 ∧ |x.val.1 3| ≤ 1 / 8) :=
        fun ht => hxK (Or.inr ⟨ht0, ht.1, ht.2.1, ht.2.2⟩)
      rcases lt_trichotomy (x.val.1 1) 0 with h1n | h1z | h1p
      · rcases lt_trichotomy (x.val.1 0 ^ 2 + x.val.1 1 ^ 2) 1 with hrn | hrz | hrp
        · exact inWA x (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨by linarith, ⟨hU2.1, hU2.2.1, (abs_lt.mp hU2.2.1).1, h1n, hrn⟩, hB⟩)))))))
        · have hx2ne : x.val.1 2 ≠ 0 := fun h => hnotA ⟨hrz, h⟩
          rcases lt_or_gt_of_ne hx2ne with h2n | h2p
          · exact inWC x (Or.inr ⟨by linarith, ⟨hU2.1, hU2.2.1, by linarith, by linarith⟩, ⟨by linarith [(abs_lt.mp hU2.2.2.1).1], h2n, hU2.2.2.2⟩⟩)
          · exact inWC x (Or.inl (Or.inr ⟨by linarith, ⟨hU2.1, hU2.2.1, by linarith, by linarith⟩, ⟨h2p, (abs_lt.mp hU2.2.2.1).2, hU2.2.2.2⟩⟩))
        · exact inWA x (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨by linarith, ⟨hU2.1, hU2.2.1, by linarith, by linarith⟩, hB⟩))))))
      · have hx3ne : x.val.1 3 ≠ 0 := fun h => hnotD ⟨h1z, h⟩
        rcases lt_trichotomy (x.val.1 0 ^ 2 + x.val.1 1 ^ 2) 1 with hrn | hrz | hrp
        · rcases lt_or_gt_of_ne hx3ne with h3n | h3p
          · exact inWD x (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨by linarith, ⟨hU2.1, hU2.2.1, by linarith, by linarith, hrn⟩, ⟨hU2.2.2.1, by linarith [(abs_lt.mp hU2.2.2.2).1], h3n⟩⟩)))))
          · exact inWD x (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨by linarith, ⟨hU2.1, hU2.2.1, by linarith, by linarith, hrn⟩, ⟨hU2.2.2.1, h3p, (abs_lt.mp hU2.2.2.2).2⟩⟩))))))
        · have hx2ne : x.val.1 2 ≠ 0 := fun h => hnotA ⟨hrz, h⟩
          have hca : (x.val.1 0, x.val.1 1) ∈ P_ca := ⟨(abs_lt.mp hU2.1).1, (abs_lt.mp hU2.1).2, by linarith, by linarith⟩
          rcases lt_or_gt_of_ne hx2ne with h2n | h2p <;> rcases lt_or_gt_of_ne hx3ne with h3n | h3p
          · exact Or.inr ⟨by linarith, hca, ⟨by linarith, hU2.2.2.1, by linarith, hU2.2.2.2⟩⟩
          · exact Or.inl (Or.inl (Or.inr ⟨by linarith, hca, ⟨by linarith, hU2.2.2.1, by linarith, hU2.2.2.2⟩⟩))
          · exact Or.inl (Or.inr ⟨by linarith, hca, ⟨by linarith, hU2.2.2.1, by linarith, hU2.2.2.2⟩⟩)
          · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨by linarith, hca, ⟨by linarith, hU2.2.2.1, by linarith, hU2.2.2.2⟩⟩)))
        · have hx0gt : 1 < |x.val.1 0| := by rw [h1z] at hrp; nlinarith [sq_abs (x.val.1 0), abs_nonneg (x.val.1 0)]
          rcases lt_or_gt_of_ne (by intro h; rw [h] at hx0gt; norm_num at hx0gt : x.val.1 0 ≠ 0) with h0n | h0p
          · have hcl' : (x.val.1 0, x.val.1 1) ∈ P_cl := ⟨(abs_lt.mp hU2.1).1, by rw [abs_of_neg h0n] at hx0gt; linarith, by linarith, by linarith⟩
            rcases lt_or_gt_of_ne hx3ne with h3n | h3p
            · exact inWD x (Or.inr ⟨by linarith, hcl', ⟨hU2.2.2.1, by linarith [(abs_lt.mp hU2.2.2.2).1], h3n⟩⟩)
            · exact inWD x (Or.inl (Or.inr ⟨by linarith, hcl', ⟨hU2.2.2.1, h3p, (abs_lt.mp hU2.2.2.2).2⟩⟩))
          · have hcr' : (x.val.1 0, x.val.1 1) ∈ P_cr := ⟨by rw [abs_of_pos h0p] at hx0gt; linarith, (abs_lt.mp hU2.1).2, by linarith, by linarith⟩
            rcases lt_or_gt_of_ne hx3ne with h3n | h3p
            · exact inWD x (Or.inl (Or.inl (Or.inr ⟨by linarith, hcr', ⟨hU2.2.2.1, by linarith [(abs_lt.mp hU2.2.2.2).1], h3n⟩⟩)))
            · exact inWD x (Or.inl (Or.inl (Or.inl (Or.inr ⟨by linarith, hcr', ⟨hU2.2.2.1, h3p, (abs_lt.mp hU2.2.2.2).2⟩⟩))))
      · rcases lt_trichotomy (x.val.1 0 ^ 2 + x.val.1 1 ^ 2) 1 with hrn | hrz | hrp
        · by_cases hmu : mu (⟨x.val.1 0, x.val.1 1⟩ - c0) ≤ 1 / 2
          · have hdp : (x.val.1 0, x.val.1 1) ∈ P_dp := ⟨hU2.1, hU2.2.1, h1p, (abs_lt.mp hU2.2.1).2, hrn⟩
            have hout : 1 / 8 < |x.val.1 2| ∨ 1 / 8 < |x.val.1 3| := by by_contra h; push_neg at h; exact hnotT ⟨hmu, h.1, h.2⟩
            rcases hout with h2 | h3
            · rcases lt_or_gt_of_ne (by intro h; rw [h] at h2; norm_num at h2 : x.val.1 2 ≠ 0) with h2n | h2p
              · exact inWB x (Or.inl (Or.inl (Or.inr ⟨by linarith, hdp, ⟨by linarith [(abs_lt.mp hU2.2.2.1).1], by rw [abs_of_neg h2n] at h2; linarith, hU2.2.2.2⟩⟩)))
              · exact inWB x (Or.inl (Or.inl (Or.inl (Or.inr ⟨by linarith, hdp, ⟨by rw [abs_of_pos h2p] at h2; linarith, (abs_lt.mp hU2.2.2.1).2, hU2.2.2.2⟩⟩))))
            · rcases lt_or_gt_of_ne (by intro h; rw [h] at h3; norm_num at h3 : x.val.1 3 ≠ 0) with h3n | h3p
              · exact inWB x (Or.inr ⟨by linarith, hdp, ⟨hU2.2.2.1, by linarith [(abs_lt.mp hU2.2.2.2).1], by rw [abs_of_neg h3n] at h3; linarith⟩⟩)
              · exact inWB x (Or.inl (Or.inr ⟨by linarith, hdp, ⟨hU2.2.2.1, by rw [abs_of_pos h3p] at h3; linarith, (abs_lt.mp hU2.2.2.2).2⟩⟩))
          · push_neg at hmu
            let z := psi.symm ⟨x.val.1 0, x.val.1 1⟩
            have hzn : ‖z‖ = 2 * r0 * mu (⟨x.val.1 0, x.val.1 1⟩ - c0) := psiInv_norm _
            have hmu_lt : mu (⟨x.val.1 0, x.val.1 1⟩ - c0) < 1 := (mu_lt_iff_halfDisk _).mpr (by rw [sub_add_cancel]; exact ⟨h1p, hrn⟩)
            have hz1 : r0 < ‖z‖ := by rw [hzn]; nlinarith [r0_pos]
            have hz2 : ‖z‖ < 2 * r0 := by rw [hzn]; nlinarith [r0_pos]
            have hzne : z ≠ 0 := norm_pos_iff.mp (lt_trans r0_pos hz1)
            have hcoord : z.im ≠ 0 ∨ z.re ≠ 0 := by by_contra h; push_neg at h; exact hzne (Complex.ext h.2 h.1)
            have hps : (x.val.1 0, x.val.1 1) = cToR2 (psi z) := by simp [z, cToR2]
            rcases hcoord with him | hre
            · rcases lt_or_gt_of_ne him with hn | hp
              · exact inWA x (Or.inl (Or.inl (Or.inr ⟨by linarith, ⟨z, ⟨hz1, hz2, by linarith⟩, hps.symm⟩, hB⟩)))
              · exact inWA x (Or.inl (Or.inl (Or.inl (Or.inr ⟨by linarith, ⟨z, ⟨hz1, hz2, by linarith⟩, hps.symm⟩, hB⟩))))
            · let z' := -Complex.I * z
              have hz'n : ‖z'‖ = ‖z‖ := by simp [z']
              have hz'im : z'.im = -z.re := by simp [z']
              have hps' : (x.val.1 0, x.val.1 1) = cToR2 (psi (mulIHomeo z')) := by
                have : mulIHomeo z' = z := by simp [mulIHomeo, z', ← mul_assoc]
                rw [this]; exact hps
              rcases lt_or_gt_of_ne hre with hn | hp
              · exact inWA x (Or.inl (Or.inr ⟨by linarith, ⟨z', ⟨by rw [hz'n]; exact hz1, by rw [hz'n]; exact hz2, by rw [hz'im]; linarith⟩, hps'.symm⟩, hB⟩))
              · exact inWA x (Or.inr ⟨by linarith, ⟨z', ⟨by rw [hz'n]; exact hz1, by rw [hz'n]; exact hz2, by rw [hz'im]; linarith⟩, hps'.symm⟩, hB⟩)
        · have hx2ne : x.val.1 2 ≠ 0 := fun h => hnotA ⟨hrz, h⟩
          rcases lt_or_gt_of_ne hx2ne with h2n | h2p
          · exact inWC x (Or.inl (Or.inl (Or.inr ⟨by linarith, ⟨hU2.1, hU2.2.1, by linarith, by linarith⟩, ⟨by linarith [(abs_lt.mp hU2.2.2.1).1], h2n, hU2.2.2.2⟩⟩)))
          · exact inWC x (Or.inl (Or.inl (Or.inl (Or.inr ⟨by linarith, ⟨hU2.1, hU2.2.1, by linarith, by linarith⟩, ⟨h2p, (abs_lt.mp hU2.2.2.1).2, hU2.2.2.2⟩⟩))))
        · exact inWA x (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨by linarith, ⟨hU2.1, hU2.2.1, by linarith, by linarith⟩, hB⟩)))))

theorem modelFour_compl_simplyConnected : SimplyConnectedSet Kmodelᶜ :=
  Wfinal_eq_Kcompl ▸ Wfinal_simplyConnected

theorem modelB_negligible : Pi1Negligible (X := ModelFour) Kmodel :=
  pi1Negligible_of_simplyConnected modelFour_simplyConnected modelFour_compl_simplyConnected

#print axioms modelFour_compl_simplyConnected
#print axioms modelB_negligible
end Poincare4D.H3Y.Model
