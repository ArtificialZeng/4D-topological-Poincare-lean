import H3YModelBStage
noncomputable section
set_option autoImplicit false

-- === BEGIN H3YModelBCompl ===
section Mod_H3YModelBCompl
-- stripped: import H3YModelBStage

/-! # H3YModelBCompl — Exact coverage `Wfinal = Kmodelᶜ` and `modelB_negligible` (MODEL)
Part 3 of the 25-set union chain proving `modelB_negligible : Pi1Negligible (X := ModelFour) Kmodel`
for the T2 B-active MODEL inhabitant (`bActiveModelPackageR5F`). -/
-- stripped: noncomputable section
-- stripped: set_option autoImplicit false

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
end Mod_H3YModelBCompl

-- === BEGIN H3YModelLift ===
section Mod_H3YModelLift
-- stripped: import H3YModelBCompl

/-! # H3YModelLift — Level transport, shadow annulus, framing lift, and `bActiveModelSceneR5F` (MODEL)
Constructs the coherent B-active **MODEL** scene `bActiveModelSceneR5F : H3SceneR5F`
(ambient `ℝ × ModelFour`, `slabCount = 6`, `minActive4` counts, connected levels, Point 1
constant heights pinned to `cuts 1`, B1 tower carrier and roots) and the homeomorphism
transport helpers used by `H3YModelPackageR5F`. This is a MODEL — not the actual anchored H2/H3 object. -/
-- stripped: noncomputable section
-- stripped: set_option autoImplicit false

open Set Function Metric Topology TopologicalSpace
open scoped ContinuousMap unitInterval

namespace Poincare4D.H3Y.Model

open Poincare4D.H3Y
open Poincare4D.Section10Skeleton (Pi1Negligible)
open Poincare4D.CompactTriadInterface (Sphere2)
open Poincare4D.CoreCassonTarget (OpenAttachingRegion)

/-! ## 1. Homeomorphism transport of `SimplyConnectedSet`, `Pi1Negligible`, and framing -/

def homeoC {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) : C(X, Y) :=
  ⟨e, e.continuous⟩

theorem pathConnectedSpace_of_univ {X : Type*} [TopologicalSpace X]
    (h : IsPathConnected (univ : Set X)) : PathConnectedSpace X := by
  rcases h with ⟨x, _, hx⟩
  exact ⟨⟨x⟩, fun a b => (hx (mem_univ a)).joined.symm.trans (hx (mem_univ b)).joined⟩

theorem simplyConnected_homeo {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {A : Set X} (hA : SimplyConnectedSet A) : SimplyConnectedSet (e '' A) := by
  refine ⟨hA.1.image e.continuous, fun y γ => ?_⟩
  let x : A := ⟨e.symm y.val, by rcases y.property with ⟨a, ha, he⟩; rwa [← he, e.symm_apply_apply]⟩
  let f : C((e '' A : Set Y), A) :=
    ⟨fun z => ⟨e.symm z.val, by rcases z.property with ⟨a, ha, he⟩; rwa [← he, e.symm_apply_apply]⟩,
      (e.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let g : C(A, (e '' A : Set Y)) :=
    ⟨fun z => ⟨e z.val, mem_image_of_mem e z.property⟩,
      (e.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hgf : ∀ z : (e '' A : Set Y), g (f z) = z := fun z => Subtype.ext (e.apply_symm_apply z.val)
  let γA : Path x x := γ.map f.continuous
  have hnull := (hA.2 x γA).map g
  have hxy : g x = y := Subtype.ext (e.apply_symm_apply y.val)
  have h1 : ∀ t, (γA.map g.continuous) t = γ t := fun t => Subtype.ext (congrArg Subtype.val (hgf (γ t)))
  have h2 : ∀ t, ((Path.refl x).map g.continuous) t = (Path.refl y) t := fun _ => hxy
  rcases hnull with ⟨F⟩
  exact mkPathHomotopy ⟨fun st => F st, F.continuous⟩
    (fun t => (F.map_zero_left t).trans (h1 t)) (fun t => (F.map_one_left t).trans (h2 t))
    (fun s => (F.prop' s 0 (Or.inl rfl)).trans hxy) (fun s => (F.prop' s 1 (Or.inr rfl)).trans hxy)

theorem pi1Negligible_homeo {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {K : Set X} (hX : SimplyConnectedSet (univ : Set X))
    (hC : SimplyConnectedSet Kᶜ) : Pi1Negligible (e '' K) := by
  have hY : SimplyConnectedSet (univ : Set Y) := by
    have : e '' (univ : Set X) = univ := image_univ.trans e.surjective.range_eq
    rw [← this]; exact simplyConnected_homeo e hX
  have hCY : SimplyConnectedSet (e '' K)ᶜ := by
    have : e '' Kᶜ = (e '' K)ᶜ := by
      ext y; constructor
      · rintro ⟨x, hx, rfl⟩ ⟨x', hx', he⟩; exact hx (e.injective he ▸ hx')
      · intro hy; exact ⟨e.symm y, fun hk => hy ⟨e.symm y, hk, e.apply_symm_apply y⟩, e.apply_symm_apply y⟩
    rw [← this]; exact simplyConnected_homeo e hC
  exact pi1Negligible_of_simplyConnected hY hCY

def modelFraming_mapHomeo {L : Type} [TopologicalSpace L] (e : ModelFour ≃ₜ L) :
    GenericSourceFramingRead (by linarith [r0_pos] : r0 / 2 < r0)
      ((homeoC e).comp modelTargetFrame) rModel rModel_ok
      ((homeoC e).comp modelGluedDisk)
      (range ((e ∘ toModelFour0) ∘ dStd)) (range ((e ∘ toModelFour0) ∘ aStd)) where
  outer :=
    { reference := modelRef
      collar := modelCollar.trans e.toOpenPartialHomeomorph
      center_domain := fun z => ⟨trivial, ⟨(modelOuterRay.center_domain z).2, trivial⟩⟩
      center_read := fun _ => rfl
      sample_domain := fun z => ⟨trivial, ⟨(modelOuterRay.sample_domain z).2, trivial⟩⟩
      sample_normal := modelOuterRay.sample_normal
      d_read := fun x hx => by
        rw [← modelOuterRay.d_read x hx.1]
        constructor
        · rintro ⟨s, hs⟩; exact ⟨s, e.injective hs⟩
        · rintro ⟨s, hs⟩; exact ⟨s, congrArg e hs⟩
      a_read := fun x hx => by
        rw [← modelOuterRay.a_read x hx.1]
        constructor
        · rintro ⟨s, hs⟩; exact ⟨s, e.injective hs⟩
        · rintro ⟨s, hs⟩; exact ⟨s, congrArg e hs⟩ }
  tube := modelTube.trans e.toOpenPartialHomeomorph
  center_read := fun z => ⟨⟨(modelFramingRead.center_read z).1, trivial⟩, rfl⟩
  seam_in := fun z => ⟨trivial, by
    change e.symm (e (collarSeamProbe (by linarith [r0_pos] : r0 / 2 < r0) modelTargetFrame rModel rModel_ok z)) ∈ modelTube.target
    rw [e.symm_apply_apply]; exact modelFramingRead.seam_in z⟩
  outer_in := fun z => ⟨trivial, by
    change e.symm (e (modelOuterRay.sample z)) ∈ modelTube.target
    rw [e.symm_apply_apply]; exact modelFramingRead.outer_in z⟩
  seam_base := fun z => by
    change (modelRefHomeo.symm (modelCollar.symm (e.symm (e (modelTargetFrame _))))).1 = z.val
    rw [e.symm_apply_apply]; exact modelFramingRead.seam_base z
  outer_base := fun z => by
    change (modelRefHomeo.symm (modelCollar.symm (e.symm (e (modelOuterRay.sample z))))).1 = 2 * z.val
    rw [e.symm_apply_apply]; exact modelFramingRead.outer_base z
  seam_nonzero := fun z => by
    change (modelRefHomeo.symm (modelCollar.symm (e.symm (e (modelTargetFrame _))))).2 ≠ 0
    rw [e.symm_apply_apply]; exact modelFramingRead.seam_nonzero z
  outer_nonzero := fun z => by
    change (modelRefHomeo.symm (modelCollar.symm (e.symm (e (modelOuterRay.sample z))))).2 ≠ 0
    rw [e.symm_apply_apply]; exact modelFramingRead.outer_nonzero z

theorem modelFraming_mapHomeo_defect_zero {L : Type} [TopologicalSpace L] (e : ModelFour ≃ₜ L) :
    (modelFraming_mapHomeo e).defect = 0 := by
  have heq : (modelFraming_mapHomeo e).outerGauge = (modelFraming_mapHomeo e).seamGauge := by
    ext z
    have h1 : normalValue (modelFraming_mapHomeo e).tube (modelFraming_mapHomeo e).outer.sample
        (modelFraming_mapHomeo e).outer_in z = normalProbe rModel := by
      change (modelRefHomeo.symm (modelCollar.symm (e.symm (e (modelOuterRay.sample z))))).2 = normalProbe rModel
      rw [e.symm_apply_apply]; change (modelRefHomeo.symm (modelRefHomeo (2 * z.val, normalProbe rModel))).2 = _; simp
    have h2 : normalValue (modelFraming_mapHomeo e).tube
        (collarSeamProbe _ ((homeoC e).comp modelTargetFrame) rModel rModel_ok)
        (modelFraming_mapHomeo e).seam_in z = normalProbe rModel := by
      change (modelRefHomeo.symm (modelCollar.symm (e.symm (e (modelTargetFrame _))))).2 = normalProbe rModel
      rw [e.symm_apply_apply]; change (modelRefHomeo.symm (modelRefHomeo (z.val, normalProbe rModel))).2 = _; simp
    change normalValue (modelFraming_mapHomeo e).tube (modelFraming_mapHomeo e).outer.sample (modelFraming_mapHomeo e).outer_in z /
        ((‖normalValue (modelFraming_mapHomeo e).tube (modelFraming_mapHomeo e).outer.sample (modelFraming_mapHomeo e).outer_in z‖ : ℝ) : ℂ) =
      normalValue (modelFraming_mapHomeo e).tube (collarSeamProbe _ ((homeoC e).comp modelTargetFrame) rModel rModel_ok)
          (modelFraming_mapHomeo e).seam_in z /
        ((‖normalValue (modelFraming_mapHomeo e).tube (collarSeamProbe _ ((homeoC e).comp modelTargetFrame) rModel rModel_ok)
          (modelFraming_mapHomeo e).seam_in z‖ : ℝ) : ℂ)
    rw [h1, h2]
  unfold GenericSourceFramingRead.defect; rw [heq, sub_self]

/-! ## 2. Clean shadow annulus `modelShadow` and root loop `modelRoot` on `ModelFour` -/

private theorem modelRoot_mem (t : unitInterval) :
    ((1 / 2 : ℝ) : ℂ) * psi.symm (loopC t) ∈ Metric.sphere (0 : ℂ) (rootR unaryTree) := by
  rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  change (1 / 2 : ℝ) * ‖psiInv (loopC t)‖ = r0
  rw [psiInv_norm, loopC_mu]; ring

def modelRoot : C(unitInterval, OpenAttachingRegion unaryTree) :=
  ⟨fun t => (⟨((1 / 2 : ℝ) : ℂ) * psi.symm (loopC t), modelRoot_mem t⟩,
    ⟨0, by rw [mem_ball_zero_iff, norm_zero]; unfold GlobalSelfPlumbing.normalRadius; norm_num⟩),
   ((continuous_const.mul (psi.symm.continuous.comp loopC.continuous)).subtype_mk modelRoot_mem).prodMk continuous_const⟩

theorem modelRoot_covers (z : OpenAttachingRegion unaryTree) (hz : (z.2 : ℂ) = 0) :
    ∃ t, modelRoot t = z := by
  have hmu : mu (psi (2 * z.1.val) - c0) = 1 := by
    change mu (psiFun (2 * z.1.val) - c0) = 1
    rw [psiFun_mu, norm_mul, Complex.norm_ofNat, mem_sphere_zero_iff_norm.mp z.1.property]
    change 2 * r0 / (2 * r0) = 1; exact div_self (mul_pos two_pos r0_pos).ne'
  obtain ⟨t, ht⟩ := loopC_surj hmu
  refine ⟨t, Prod.ext (Subtype.ext ?_) (Subtype.ext hz.symm)⟩
  change ((1 / 2 : ℝ) : ℂ) * psi.symm (loopC t) = z.1.val
  rw [ht, psi.symm_apply_apply]; ring

def modelShadow : C(unitInterval × unitInterval, ModelFour) :=
  ⟨fun st => toModelFour0 (modelRef ((((1 + st.1.val) / 2 : ℝ) : ℂ) * psi.symm (loopC st.2), 0)),
   continuous_toModelFour0.comp (modelRefHomeo.continuous.comp
     (((Complex.continuous_ofReal.comp ((continuous_const.add (continuous_subtype_val.comp continuous_fst)).div_const 2)).mul
       (psi.symm.continuous.comp (loopC.continuous.comp continuous_snd))).prodMk continuous_const))⟩

theorem modelShadow_mu (st : unitInterval × unitInterval) :
    mu (⟨(modelShadow st).val.1 0, (modelShadow st).val.1 1⟩ - c0) = (1 + st.1.val) / 2 := by
  change mu (psiFun ((((1 + st.1.val) / 2 : ℝ) : ℂ) * psi.symm (loopC st.2)) - c0) = (1 + st.1.val) / 2
  rw [psiFun_mu, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [st.1.property.1])]
  change (1 + st.1.val) / 2 * ‖psiInv (loopC st.2)‖ / (2 * r0) = (1 + st.1.val) / 2
  rw [psiInv_norm, loopC_mu]; field_simp [r0_pos.ne']

theorem modelShadow_x0_le_one (st : unitInterval × unitInterval) :
    |(modelShadow st).val.1 0| ≤ 1 := by
  have hle : mu (⟨(modelShadow st).val.1 0, (modelShadow st).val.1 1⟩ - c0) ≤ 1 := by
    rw [modelShadow_mu]; linarith [st.1.property.2]
  have hhd := (mu_le_iff_halfDisk _).mp hle
  rw [sub_add_cancel] at hhd; dsimp at hhd; exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

theorem modelShadow_injective : InjOn modelShadow {st : unitInterval × unitInterval | st.2.val < 1} := by
  intro st1 h1 st2 h2 heq
  have hs : st1.1 = st2.1 := Subtype.ext (by
    have hm1 := modelShadow_mu st1; have hm2 := modelShadow_mu st2
    rw [heq] at hm1; linarith)
  have hre : modelRef ((((1 + st1.1.val) / 2 : ℝ) : ℂ) * psi.symm (loopC st1.2), 0) =
      modelRef ((((1 + st2.1.val) / 2 : ℝ) : ℂ) * psi.symm (loopC st2.2), 0) :=
    congrArg (fun p : ModelFour => p.val.1) heq
  have hz := congrArg Prod.fst (modelRefHomeo.injective hre)
  rw [hs] at hz
  have hne : (((1 + st2.1.val) / 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by linarith [st2.1.property.1] : (1 + st2.1.val) / 2 ≠ 0)
  have hloop : loopC st1.2 = loopC st2.2 := psi.symm.injective (mul_left_cancel₀ hne hz)
  exact Prod.ext hs (loopC_injOn h1 h2 hloop)

/-! ## 3. Minimal 4-handle active counts (`minActive4`) & `bActiveModelSceneR5F` -/

def mB2 : ℕ → ℕ | 1 => 1 | _ => 0
def mB3 : ℕ → ℕ | 1 => 1 | _ => 0
def mX2 (_ : ℕ) : ℕ := 0
def mX3 : ℕ → ℕ | 0 => 1 | 1 => 1 | _ => 0
def mBcount : ℕ → ℕ | 1 => 1 | _ => 0

def exchEquiv : ∀ i, Fin (mX3 i) ≃ Fin (mX2 i) ⊕ (Fin (mB2 i) ⊕ Fin (mB3 (i + 1)))
  | 0 => { toFun := fun j => Sum.inr (Sum.inr j), invFun := fun | Sum.inl j => j.elim0 | Sum.inr (Sum.inl j) => j.elim0 | Sum.inr (Sum.inr j) => j,
           left_inv := fun _ => rfl, right_inv := fun | Sum.inl j => j.elim0 | Sum.inr (Sum.inl j) => j.elim0 | Sum.inr (Sum.inr _) => rfl }
  | 1 => { toFun := fun j => Sum.inr (Sum.inl j), invFun := fun | Sum.inl j => j.elim0 | Sum.inr (Sum.inl j) => j | Sum.inr (Sum.inr j) => j.elim0,
           left_inv := fun _ => rfl, right_inv := fun | Sum.inl j => j.elim0 | Sum.inr (Sum.inl _) => rfl | Sum.inr (Sum.inr j) => j.elim0 }
  | _ + 2 => { toFun := fun j => j.elim0, invFun := fun | Sum.inl j => j.elim0 | Sum.inr (Sum.inl j) => j.elim0 | Sum.inr (Sum.inr j) => j.elim0,
               left_inv := fun j => j.elim0, right_inv := fun | Sum.inl j => j.elim0 | Sum.inr (Sum.inl j) => j.elim0 | Sum.inr (Sum.inr j) => j.elim0 }

def mBHeight (i : ℕ) : ℝ := 2 * (i : ℝ)
def mXHeight (i : ℕ) : ℝ := 2 * (i : ℝ) + 1

def lvl (h : ℝ) : ModelFour ≃ₜ ({p : ℝ × ModelFour | p.1 = h} : Set (ℝ × ModelFour)) where
  toFun x := ⟨(h, x), rfl⟩
  invFun p := p.val.2
  left_inv _ := rfl
  right_inv p := Subtype.ext (Prod.ext p.property.symm rfl)
  continuous_toFun := (continuous_const.prodMk continuous_id).subtype_mk _
  continuous_invFun := continuous_snd.comp continuous_subtype_val

theorem pi1Negligible_empty_lvl (h : ℝ) :
    Pi1Negligible (X := ({p : ℝ × ModelFour | p.1 = h} : Set (ℝ × ModelFour))) ∅ := by
  have hu : SimplyConnectedSet (univ : Set ({p : ℝ × ModelFour | p.1 = h} : Set (ℝ × ModelFour))) := by
    rw [← image_univ.trans (lvl h).surjective.range_eq]; exact simplyConnected_homeo (lvl h) modelFour_simplyConnected
  exact pi1Negligible_of_simplyConnected hu (by rwa [compl_empty])

/-- The coherent B-active **MODEL** scene `bActiveModelSceneR5F : H3SceneR5F`.
MODEL ONLY: lives in `ℝ × ModelFour`, not the actual anchored `W U`. -/
def bActiveModelSceneR5F : H3SceneR5F where
  Amb := ℝ × ModelFour
  topAmb := inferInstance
  t2Amb := inferInstance
  height p := p.1
  flowMap t p := (p.1 + t, p.2)
  flowDom := univ
  critical := ∅
  flow_zero w := ⟨trivial, Prod.ext (add_zero _) rfl⟩
  flow_strict w t _ ht _ := lt_add_of_pos_right w.1 ht
  Boffset i := mBHeight i - H3.dir i * (1 / 2)
  Bscale _ := 1
  Bscale_pos _ := one_pos
  Bcut1 _ := 1 / 2
  Xoffset i := mXHeight i - H3.dir i * (1 / 2)
  Xscale _ := 1
  Xscale_pos _ := one_pos
  Xcut1 _ := 1 / 2
  FixedCharB _ := PUnit
  FixedCharX _ := PUnit
  charBVal i _ := (mBHeight i, topBase)
  charXVal i _ := (mXHeight i, topBase)
  charBHeight _ _ := 1 / 2
  charXHeight _ _ := 1 / 2
  B_height i _ := by dsimp [mBHeight]; ring
  X_height i _ := by dsimp [mXHeight]; ring
  slabCount := 6
  slabCarrier i s := {p : ℝ × ModelFour | p.1 = mBHeight i + (s.val : ℝ) / 10}
  Bcarrier i := {p | p.1 = mBHeight i}
  Xcarrier i := {p | p.1 = mXHeight i}
  Bmiddle i := {p | p.1 = mBHeight i}
  Xmiddle i := {p | p.1 = mXHeight i}
  Xlower i := {p | p.1 = mXHeight i}
  N1 i := {p | p.1 = mBHeight i}
  N7 i := {p | p.1 = mBHeight i}
  M1 i := {p | p.1 = mXHeight i}
  M2 i := {p | p.1 = mXHeight i}
  N1_sub_N7 _ := subset_rfl
  Bmiddle_sub_N7 _ := subset_rfl
  M1_sub_M2 _ := subset_rfl
  charB_in_Bmiddle _ _ := rfl
  charX_in_Xmiddle _ _ := rfl
  N1_bdry _ := ∅
  N7_bdry _ := ∅
  B2 := mB2
  B3 := mB3
  X2 := mX2
  X3 := mX3
  AIndex i := Fin (mX3 i)
  unverifiedMap _ := LinearMap.id
  cellularBoundary i := (LinearEquiv.funCongrLeft ℤ ℤ (exchEquiv i).symm).toLinearMap
  excision i := (LinearEquiv.funCongrLeft ℤ ℤ (exchEquiv i).symm).bijective
  origD i _ := (homeoC (lvl (mXHeight i))).comp modelM2Sphere
  augA i _ := range ((homeoC (lvl (mXHeight i))).comp modelM2Sphere)
  Bcount := mBcount
  Btree _ _ := unaryTree
  BtowerCarrier i _ := lvl (mBHeight i) '' modelTowerCarrier
  BplusCarrier i _ := lvl (mXHeight i) '' modelTowerCarrier
  BtargetRoot i _ := (homeoC (lvl (mBHeight i))).comp modelTargetRoot
  BplusRoot i _ := (homeoC (lvl (mXHeight i))).comp modelTargetRoot
  BtargetRoot_in i _ z := ⟨modelTargetRoot z, ⟨rfl, by
    change mu (psiFun z.1.val - c0) ≤ 1 / 2
    rw [psiFun_mu, mem_sphere_zero_iff_norm.mp z.1.property]
    change r0 / (2 * r0) ≤ 1 / 2; rw [div_le_iff₀ (mul_pos two_pos r0_pos)]; linarith,
    le_of_lt (lt_of_le_of_lt (Complex.abs_re_le_norm z.2.val) (mem_ball_zero_iff.mp z.2.property)),
    le_of_lt (lt_of_le_of_lt (Complex.abs_im_le_norm z.2.val) (mem_ball_zero_iff.mp z.2.property))⟩, rfl⟩
  BplusRoot_in i _ z := ⟨modelTargetRoot z, ⟨rfl, by
    change mu (psiFun z.1.val - c0) ≤ 1 / 2
    rw [psiFun_mu, mem_sphere_zero_iff_norm.mp z.1.property]
    change r0 / (2 * r0) ≤ 1 / 2; rw [div_le_iff₀ (mul_pos two_pos r0_pos)]; linarith,
    le_of_lt (lt_of_le_of_lt (Complex.abs_re_le_norm z.2.val) (mem_ball_zero_iff.mp z.2.property)),
    le_of_lt (lt_of_le_of_lt (Complex.abs_im_le_norm z.2.val) (mem_ball_zero_iff.mp z.2.property))⟩, rfl⟩

#print axioms bActiveModelSceneR5F
end Poincare4D.H3Y.Model
end Mod_H3YModelLift

-- === BEGIN H3YModelMiddleR5F ===
section Mod_H3YModelMiddleR5F
-- stripped: import H3YModelLift
/-! # H3YModelMiddleR5F — Coherent B-active MODEL middle phase (`MiddleR5F`) (MODEL)
Part 1 of the T2 B-active MODEL package (`bActiveModelMiddleR5F`). MODEL ONLY: lives in
`ℝ × ModelFour`, not the actual anchored `W U`. -/
-- stripped: noncomputable section
-- stripped: set_option autoImplicit false
open Set Function Metric Topology TopologicalSpace
open scoped ContinuousMap unitInterval
namespace Poincare4D.H3Y
open Poincare4D.H3Y.Model
open Poincare4D.Section10Skeleton (Pi1Negligible)
open Poincare4D.CompactTriadInterface (Sphere2)
abbrev MS := bActiveModelSceneR5F
def mBd (i : ℕ) : Fin (MS.B3 i) → C(Sphere2, MS.N7 i) :=
  fun _ => (homeoC (lvl (mBHeight i))).comp ⟨toModelFour0 ∘ dStd, continuous_toModelFour0.comp dStd.continuous⟩
def mBa (i : ℕ) : Fin (MS.B2 i) → C(Sphere2, MS.N7 i) :=
  fun _ => (homeoC (lvl (mBHeight i))).comp ⟨toModelFour0 ∘ aStd, continuous_toModelFour0.comp aStd.continuous⟩
def mBpair1 : SceneSheetPair (S := MS) (mBd 1) (mBa 1) where
  k := 0
  j := 0
  first := ⟨dHit1, aHit1, congrArg (fun x => lvl (mBHeight 1) (toModelFour0 x)) dStd_aStd_hit1⟩
  second := ⟨dHit2, aHit2, congrArg (fun x => lvl (mBHeight 1) (toModelFour0 x)) dStd_aStd_hit2⟩
  distinct := fun h => by
    have hx := congrArg (fun p : SceneSheetHit (S := MS) (mBd 1) (mBa 1) 0 0 => p.x.val 0) h
    change (-1 / 3 : ℝ) = 1 / 3 at hx; norm_num at hx
  signFirst := 1
  signSecond := -1
  sign_unit := Or.inl rfl
  opposite := by norm_num
  dArc := dArc
  aArc := aArc
  d_start := dArc_endpoints.1
  d_end := dArc_endpoints.2
  a_start := aArc_endpoints.1
  a_end := aArc_endpoints.2
  d_embedded := dArc_isEmbedding
  a_embedded := aArc_isEmbedding
  d_clean t h0 h1 _ y heq := dArc_clean h0 h1 y (congrArg (fun p : MS.N7 1 => p.val.2.val.1) heq)
  a_clean t h0 h1 _ x heq := aArc_clean h0 h1 x (congrArg (fun p : MS.N7 1 => p.val.2.val.1) heq)
def mBpair : ∀ i, Fin (MS.Bcount i) → SceneSheetPair (S := MS) (mBd i) (mBa i)
  | 0, j => j.elim0
  | 1, _ => mBpair1
  | _ + 2, j => j.elim0
def mBcov1 : (Fin (MS.Bcount 1) × Bool) ≃ SceneSheetEvent (S := MS) (mBd 1) (mBa 1) :=
  Equiv.ofBijective (fun jb => (mBpair 1 jb.1).event jb.2) ⟨by
    rintro ⟨j1, b1⟩ ⟨j2, b2⟩ heq
    have hj : j1 = j2 := Subsingleton.elim _ _
    have hb : b1 = b2 := by
      cases b1 <;> cases b2 <;> try rfl
      · exact (mBpair1.distinct (by simpa [SceneSheetPair.event, mBpair] using heq)).elim
      · exact (mBpair1.distinct (by simpa [SceneSheetPair.event, mBpair] using heq.symm)).elim
    exact Prod.ext hj hb, by
    rintro ⟨k, j, h⟩
    have hEqStd : dStd h.x = aStd h.y := congrArg (fun p : MS.N7 1 => p.val.2.val.1) h.equal
    have hk : k = 0 := Subsingleton.elim _ _; have hj : j = 0 := Subsingleton.elim _ _
    subst hk; subst hj
    rcases (dStd_eq_aStd_iff h.x h.y).mp hEqStd with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · refine ⟨(0, false), ?_⟩
      change (⟨0, 0, mBpair1.first⟩ : SceneSheetEvent (S := MS) (mBd 1) (mBa 1)) = ⟨0, 0, h⟩
      rcases h with ⟨x, y, eq⟩; dsimp at hx hy; subst hx; subst hy; rfl
    · refine ⟨(0, true), ?_⟩
      change (⟨0, 0, mBpair1.second⟩ : SceneSheetEvent (S := MS) (mBd 1) (mBa 1)) = ⟨0, 0, h⟩
      rcases h with ⟨x, y, eq⟩; dsimp at hx hy; subst hx; subst hy; rfl⟩
def mBcoverage : ∀ i, (Fin (MS.Bcount i) × Bool) ≃ SceneSheetEvent (S := MS) (mBd i) (mBa i)
  | 0 => { toFun := fun jb => jb.1.elim0, invFun := fun e => e.1.elim0, left_inv := fun jb => jb.1.elim0, right_inv := fun e => e.1.elim0 }
  | 1 => mBcov1
  | _ + 2 => { toFun := fun jb => jb.1.elim0, invFun := fun e => e.1.elim0, left_inv := fun jb => jb.1.elim0, right_inv := fun e => e.1.elim0 }
def mCollarFrame (h : ℝ) :
    SceneCollarFrame (S := MS) ({p : ℝ × ModelFour | p.1 = h}) unaryTree (lvl h '' modelTowerCarrier) where
  cut := r0 / 2
  cut_pos := by positivity [r0_pos]
  cut_lt := by change r0 / 2 < r0; linarith [r0_pos]
  frame := (homeoC (lvl h)).comp modelTargetFrame
  frame_embedding := (lvl h).isEmbedding.comp modelTargetFrame_isEmbedding
  frame_in_tower := by rintro _ ⟨z, rfl⟩; exact ⟨modelTargetFrame z, modelTargetFrame_in_tower z, rfl⟩
  closedCut := r0 / 4
  closedCut_pos := by positivity [r0_pos]
  closedCut_lt := by linarith [r0_pos]
def mCleanAtt1 (j : Fin (MS.Bcount 1)) : SceneCleanAttachment (S := MS) (mBpair 1 j) j where
  root := modelRoot
  root_closed := Prod.ext (Subtype.ext (by change ((1 / 2 : ℝ) : ℂ) * psi.symm (loopC 0) = _; rw [loopC_closed])) rfl
  root_normal_zero _ := rfl
  root_covers := modelRoot_covers
  root_simple t1 h1 t2 h2 heq := by
    have hz : ((1 / 2 : ℝ) : ℂ) * psi.symm (loopC t1) = ((1 / 2 : ℝ) : ℂ) * psi.symm (loopC t2) :=
      congrArg (fun z : CoreCassonTarget.OpenAttachingRegion unaryTree => z.1.val) heq
    exact loopC_injOn h1 h2 (psi.symm.injective (mul_left_cancel₀ (by norm_num : (((1 / 2 : ℝ) : ℂ) ≠ 0)) hz))
  loop := (homeoC (lvl (mBHeight 1))).comp
    ⟨fun t => toModelFour0 (modelRef (psi.symm (loopC t), 0)),
     continuous_toModelFour0.comp (modelRefHomeo.continuous.comp ((psi.symm.continuous.comp loopC.continuous).prodMk continuous_const))⟩
  d_half t := by
    apply Subtype.ext; apply Prod.ext rfl; apply Subtype.ext; apply Prod.ext _ rfl
    change modelRef (psi.symm (loopC ⟨t.val / 2, _⟩), 0) = dStd (dArc t)
    have hlc : loopC ⟨t.val / 2, by constructor <;> linarith [t.property.1, t.property.2]⟩ = ⟨2 * t.val - 1, 0⟩ := by
      change loopCFun _ = _; rw [loopCFun, if_pos (by linarith [t.property.2])]; apply Complex.ext <;> simp <;> ring
    have hpsi : psi (psi.symm (loopC ⟨t.val / 2, by constructor <;> linarith [t.property.1, t.property.2]⟩)) = ⟨2 * t.val - 1, 0⟩ := by
      rw [psi.apply_symm_apply, hlc]
    ext k; fin_cases k
    · change (psi (psi.symm _)).re = 3 * ((2 * t.val - 1) / 3); rw [hpsi]; dsimp; ring
    · change (psi (psi.symm _)).im = 0; rw [hpsi]; rfl
    · change (0 : ℝ) = 3 * 0; ring
    · change (0 : ℝ) = max 0 (1 - 2 * Real.sqrt (1 - ((2 * t.val - 1) / 3) ^ 2))
      have hb : ((2 * t.val - 1) / 3) ^ 2 ≤ 1 / 9 := by nlinarith [t.property.1, t.property.2]
      have hsq : 1 / 2 < Real.sqrt (1 - ((2 * t.val - 1) / 3) ^ 2) := by
        rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by norm_num]; exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
      exact (max_eq_left (by linarith)).symm
  a_half t := by
    apply Subtype.ext; apply Prod.ext rfl; apply Subtype.ext; apply Prod.ext _ rfl
    change modelRef (psi.symm (loopC ⟨(t.val + 1) / 2, _⟩), 0) = aStd (aArc t)
    have hlc : loopC ⟨(t.val + 1) / 2, by constructor <;> linarith [t.property.1, t.property.2]⟩ =
        ⟨Real.cos (Real.pi * t.val), Real.sin (Real.pi * t.val)⟩ := by
      change loopCFun _ = _; unfold loopCFun; split_ifs with hle
      · have ht0 : t.val = 0 := by linarith [t.property.1]
        apply Complex.ext <;> simp [ht0] <;> ring
      · have h2t : 2 * ((t.val + 1) / 2) - 1 = t.val := by ring
        rw [h2t]
    have hpsi : psi (psi.symm (loopC ⟨(t.val + 1) / 2, by constructor <;> linarith [t.property.1, t.property.2]⟩)) =
        ⟨Real.cos (Real.pi * t.val), Real.sin (Real.pi * t.val)⟩ := by rw [psi.apply_symm_apply, hlc]
    ext k; fin_cases k
    · change (psi (psi.symm _)).re = rhoA 0 * Real.cos (Real.pi * t.val); rw [hpsi]; simp [rhoA]
    · change (psi (psi.symm _)).im = rhoA 0 * Real.sin (Real.pi * t.val); rw [hpsi]; simp [rhoA]
    · rfl
    · rfl
  shadow := (homeoC (lvl (mBHeight 1))).comp modelShadow
  shadow_root t := by
    apply Subtype.ext; apply Prod.ext rfl; apply Subtype.ext; apply Prod.ext _ rfl
    change modelRef ((((1 + (0 : ℝ)) / 2 : ℝ) : ℂ) * psi.symm (loopC t), 0) =
      modelRef (((1 / 2 : ℝ) : ℂ) * psi.symm (loopC t), 0); norm_num
  shadow_loop t := by
    apply Subtype.ext; apply Prod.ext rfl; apply Subtype.ext; apply Prod.ext _ rfl
    change modelRef ((((1 + (1 : ℝ)) / 2 : ℝ) : ℂ) * psi.symm (loopC t), 0) = modelRef (psi.symm (loopC t), 0)
    have h1 : (((1 + (1 : ℝ)) / 2 : ℝ) : ℂ) = 1 := by norm_num
    rw [h1, one_mul]
  shadow_closed s := congrArg (fun c => lvl (mBHeight 1) (toModelFour0 (modelRef ((((1 + s.val) / 2 : ℝ) : ℂ) * psi.symm c, 0)))) loopC_closed
  shadow_injective _ h1 _ h2 heq := modelShadow_injective h1 h2 ((lvl _).injective heq)
  shadow_off_sheets s t hs := by
    have hmu : mu (⟨(modelShadow (s, t)).val.1 0, (modelShadow (s, t)).val.1 1⟩ - c0) < 1 := by rw [modelShadow_mu]; linarith
    have hhd := (mu_lt_iff_halfDisk _).mp hmu; rw [sub_add_cancel] at hhd; dsimp at hhd
    have hU2 : (modelShadow (s, t)).val.1 ∈ U2 :=
      ⟨abs_lt.mpr ⟨by nlinarith, by nlinarith⟩, abs_lt.mpr ⟨by nlinarith, by nlinarith⟩,
       by change |(0 : ℝ)| < 3 / 8; norm_num, by change |(0 : ℝ)| < 3 / 8; norm_num⟩
    refine ⟨fun _ ⟨sp, hsp⟩ => ?_, fun _ ⟨sp, hsp⟩ => ?_⟩
    · have hm := (mem_modelD_iff _).mp ((dStd_mem_U2_iff hU2).mp ⟨sp, congrArg (fun p : MS.N7 1 => p.val.2.val.1) hsp⟩)
      linarith [hm.1, hhd.1]
    · have hm := (mem_modelA_iff _).mp ((aStd_mem_U2_iff hU2).mp ⟨sp, congrArg (fun p : MS.N7 1 => p.val.2.val.1) hsp⟩)
      linarith [hm.1, hhd.2]
  shadow_off_towers s t hs _ ⟨x, hx, heq⟩ := by
    have hmu := modelShadow_mu (s, t); rw [(lvl _).injective heq] at hmu; linarith [hx.2.1]
/-- Coherent B-active **MODEL** middle phase `MiddleR5F bActiveModelSceneR5F`. -/
def bActiveModelMiddleR5F : MiddleR5F MS where
  slab := Fin.castLE (by decide : 5 ≤ 6)
  slab_injective := Fin.castLE_injective _
  N_in _ _ hx := Or.inl (Or.inl hx)
  N_middle _ := inter_self _
  M1_in _ _ hx := Or.inl (Or.inl hx)
  M1_middle _ := inter_self _
  M2_in _ _ hx := Or.inl (Or.inl (Or.inl (Or.inl hx)))
  lower_connected i := pathConnectedSpace_of_univ (by
    rw [← image_univ.trans (lvl (mXHeight i)).surjective.range_eq]
    exact (simplyConnected_homeo (lvl (mXHeight i)) modelFour_simplyConnected).1)
  middle_connected i := pathConnectedSpace_of_univ (by
    rw [← image_univ.trans (lvl (mXHeight i)).surjective.range_eq]
    exact (simplyConnected_homeo (lvl (mXHeight i)) modelFour_simplyConnected).1)
  bare_ascending_closed i := by
    rcases i with _ | _ | k
    · have hEq : {x : MS.Xmiddle 0 | ∃ α, x.val ∈ Subtype.val '' MS.augA 0 α} = lvl (mXHeight 0) '' range modelM2Sphere := by
        ext x; constructor
        · rintro ⟨_, _, ⟨s, rfl⟩, he⟩; exact ⟨modelM2Sphere s, mem_range_self s, Subtype.ext he⟩
        · rintro ⟨_, ⟨s, rfl⟩, rfl⟩; exact ⟨0, _, ⟨s, rfl⟩, rfl⟩
      rw [hEq]; exact (lvl (mXHeight 0)).isClosedMap _ modelM2Sphere_closedEmbedding.isClosed_range
    · have hEq : {x : MS.Xmiddle 1 | ∃ α, x.val ∈ Subtype.val '' MS.augA 1 α} = lvl (mXHeight 1) '' range modelM2Sphere := by
        ext x; constructor
        · rintro ⟨_, _, ⟨s, rfl⟩, he⟩; exact ⟨modelM2Sphere s, mem_range_self s, Subtype.ext he⟩
        · rintro ⟨_, ⟨s, rfl⟩, rfl⟩; exact ⟨0, _, ⟨s, rfl⟩, rfl⟩
      rw [hEq]; exact (lvl (mXHeight 1)).isClosedMap _ modelM2Sphere_closedEmbedding.isClosed_range
    · have hEq : {x : MS.Xmiddle (k + 2) | ∃ α, x.val ∈ Subtype.val '' MS.augA (k + 2) α} = ∅ := by
        ext x; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_exists]; intro α; exact α.elim0
      rw [hEq]; exact isClosed_empty
  bare_ascending_complement_connected i := by
    rcases i with _ | _ | k
    · have hEq : ({x : MS.Xmiddle 0 | ∃ α, x.val ∈ Subtype.val '' MS.augA 0 α}ᶜ : Set (MS.Xmiddle 0)) = lvl (mXHeight 0) '' (range modelM2Sphere)ᶜ := by
        ext x; constructor
        · intro hx; exact ⟨(lvl (mXHeight 0)).symm x, fun ⟨s, hs⟩ => hx ⟨0, _, ⟨s, rfl⟩, congrArg Subtype.val (by simpa using congrArg (lvl (mXHeight 0)) hs)⟩, (lvl (mXHeight 0)).apply_symm_apply x⟩
        · rintro ⟨y, hy, rfl⟩ ⟨_, _, ⟨s, rfl⟩, he⟩; exact hy ⟨s, (lvl (mXHeight 0)).injective (Subtype.ext he)⟩
      rw [hEq]; exact isPathConnected_iff_pathConnectedSpace.mp (simplyConnected_homeo (lvl (mXHeight 0)) modelM2_compl_simplyConnected).1
    · have hEq : ({x : MS.Xmiddle 1 | ∃ α, x.val ∈ Subtype.val '' MS.augA 1 α}ᶜ : Set (MS.Xmiddle 1)) = lvl (mXHeight 1) '' (range modelM2Sphere)ᶜ := by
        ext x; constructor
        · intro hx; exact ⟨(lvl (mXHeight 1)).symm x, fun ⟨s, hs⟩ => hx ⟨0, _, ⟨s, rfl⟩, congrArg Subtype.val (by simpa using congrArg (lvl (mXHeight 1)) hs)⟩, (lvl (mXHeight 1)).apply_symm_apply x⟩
        · rintro ⟨y, hy, rfl⟩ ⟨_, _, ⟨s, rfl⟩, he⟩; exact hy ⟨s, (lvl (mXHeight 1)).injective (Subtype.ext he)⟩
      rw [hEq]; exact isPathConnected_iff_pathConnectedSpace.mp (simplyConnected_homeo (lvl (mXHeight 1)) modelM2_compl_simplyConnected).1
    · have hEq : ({x : MS.Xmiddle (k + 2) | ∃ α, x.val ∈ Subtype.val '' MS.augA (k + 2) α}ᶜ : Set (MS.Xmiddle (k + 2))) = univ := by
        ext x; simp only [mem_compl_iff, mem_setOf_eq, mem_univ, iff_true, not_exists]; intro α; exact α.elim0
      rw [hEq]; exact isPathConnected_iff_pathConnectedSpace.mp (by
        rw [← image_univ.trans (lvl (mXHeight (k + 2))).surjective.range_eq]
        exact (simplyConnected_homeo (lvl (mXHeight (k + 2))) modelFour_simplyConnected).1)
  N7_height := mBHeight
  M_height := mXHeight
  N7_level _ x := x.property
  M2_level _ x := x.property
  N7_height_eq i := by dsimp [MS, bActiveModelSceneR5F, mBHeight]; ring
  M_height_eq i := by dsimp [MS, bActiveModelSceneR5F, mXHeight]; ring
  Bd := mBd
  Ba := mBa
  Bpair := mBpair
  Bcoverage := mBcoverage
  Bcoverage_eq i j b := by
    rcases i with _ | _ | k
    · exact j.elim0
    · rfl
    · exact j.elim0
  Btowers_off_sheets i j x hx := by
    rcases i with _ | _ | k
    · exact j.elim0
    · rcases hx with ⟨y, hy, rfl⟩
      have hbd := mu_le_half_bounds_mk hy.2.1
      have hU2 : y.val.1 ∈ U2 := ⟨abs_lt.mpr ⟨by nlinarith, by nlinarith⟩, abs_lt.mpr ⟨by nlinarith, by nlinarith⟩,
        by linarith [hy.2.2.1], by linarith [hy.2.2.2]⟩
      refine ⟨fun _ ⟨s, hs⟩ => ?_, fun _ ⟨s, hs⟩ => ?_⟩
      · have hm := (mem_modelD_iff _).mp ((dStd_mem_U2_iff hU2).mp ⟨s, congrArg (fun p : MS.N7 1 => p.val.2.val.1) hs⟩)
        linarith [hm.1, hbd.1]
      · have hm := (mem_modelA_iff _).mp ((aStd_mem_U2_iff hU2).mp ⟨s, congrArg (fun p : MS.N7 1 => p.val.2.val.1) hs⟩)
        linarith [hm.1, hbd.2]
    · exact j.elim0
  Bnegligible i := by
    rcases i with _ | _ | k
    · have hE : ({x : MS.N7 0 | (∃ k, x ∈ range (mBd 0 k)) ∨ ∃ j, x ∈ range (mBa 0 j)} ∪ ⋃ j, MS.BtowerCarrier 0 j) = ∅ := by
        ext x; simp only [mem_union, mem_setOf_eq, mem_iUnion, mem_empty_iff_false, iff_false, not_or, not_exists]
        exact ⟨⟨fun k => k.elim0, fun j => j.elim0⟩, fun j => j.elim0⟩
      rw [hE]; exact pi1Negligible_empty_lvl (mBHeight 0)
    · have hEq : ({x : MS.N7 1 | (∃ k, x ∈ range (mBd 1 k)) ∨ ∃ j, x ∈ range (mBa 1 j)} ∪ ⋃ j, MS.BtowerCarrier 1 j) = lvl (mBHeight 1) '' Kmodel := by
        ext x; constructor
        · rintro ((⟨k, s, rfl⟩ | ⟨j, s, rfl⟩) | ⟨_, ⟨j, rfl⟩, ⟨y, hy, rfl⟩⟩)
          · exact ⟨toModelFour0 (dStd s), Or.inl (Or.inl ⟨s, rfl⟩), rfl⟩
          · exact ⟨toModelFour0 (aStd s), Or.inl (Or.inr ⟨s, rfl⟩), rfl⟩
          · exact ⟨y, Or.inr hy, rfl⟩
        · rintro ⟨y, (⟨s, rfl⟩ | ⟨s, rfl⟩) | hy, rfl⟩
          · exact Or.inl (Or.inl ⟨0, s, rfl⟩)
          · exact Or.inl (Or.inr ⟨0, s, rfl⟩)
          · exact Or.inr (mem_iUnion.mpr ⟨0, y, hy, rfl⟩)
      rw [hEq]; exact pi1Negligible_homeo (lvl (mBHeight 1)) modelFour_simplyConnected modelFour_compl_simplyConnected
    · have hE : ({x : MS.N7 (k + 2) | (∃ k', x ∈ range (mBd (k + 2) k')) ∨ ∃ j, x ∈ range (mBa (k + 2) j)} ∪ ⋃ j, MS.BtowerCarrier (k + 2) j) = ∅ := by
        ext x; simp only [mem_union, mem_setOf_eq, mem_iUnion, mem_empty_iff_false, iff_false, not_or, not_exists]
        exact ⟨⟨fun k' => k'.elim0, fun j => j.elim0⟩, fun j => j.elim0⟩
      rw [hE]; exact pi1Negligible_empty_lvl (mBHeight (k + 2))
  casson _ _ := Homeomorph.refl _
  casson_N7_shell _ _ := image_id _
  casson_N7_boundary _ _ _ _ := rfl
  aIndexEquiv := exchEquiv
  BminusCarrier i _ := lvl (mXHeight i) '' modelTowerCarrier
  BminusRoot i _ := (homeoC (lvl (mXHeight i))).comp modelTargetRoot
  BminusRoot_in i j z := ⟨modelTargetRoot z, ⟨rfl, by
    change mu (psiFun z.1.val - c0) ≤ 1 / 2
    rw [psiFun_mu, mem_sphere_zero_iff_norm.mp z.1.property]
    change r0 / (2 * r0) ≤ 1 / 2; rw [div_le_iff₀ (mul_pos two_pos r0_pos)]; linarith,
    le_of_lt (lt_of_le_of_lt (Complex.abs_re_le_norm z.2.val) (mem_ball_zero_iff.mp z.2.property)),
    le_of_lt (lt_of_le_of_lt (Complex.abs_im_le_norm z.2.val) (mem_ball_zero_iff.mp z.2.property))⟩, rfl⟩
  BplusCollar i _ := mCollarFrame (mXHeight i)
  BtargetCollar i _ := mCollarFrame (mBHeight i)
  BminusCollar i _ := mCollarFrame (mXHeight i)
  Bradius _ _ := rModel
  Bradius_ok _ _ := rModel_ok
  minusRadius _ _ := rModel
  minusRadius_ok _ _ := rModel_ok
  Battachment i j := match i, j with | 0, j => j.elim0 | 1, j => mCleanAtt1 j | _ + 2, j => j.elim0
  Bshadows_disjoint _ j j' hne := (hne (Subsingleton.elim j j')).elim
  plus_pushed i j := match i, j with
    | 0, j => j.elim0
    | 1, _ =>
      { collar := (homeoC (lvl (mXHeight 1))).comp (modelShadow.comp ⟨Subtype.val, continuous_subtype_val⟩)
        collar_root := fun t => by
          apply Subtype.ext; apply Prod.ext rfl; apply Subtype.ext; apply Prod.ext _ rfl
          change modelRef ((((1 + (0 : ℝ)) / 2 : ℝ) : ℂ) * psi.symm (loopC t), 0) = modelRef (((1 / 2 : ℝ) : ℂ) * psi.symm (loopC t), 0); norm_num
        along_time := ContinuousMap.const _ (1 : ℝ)
        along_arrive := fun _ => Prod.ext (by change mXHeight 1 = mBHeight 1 + 1; unfold mBHeight mXHeight; norm_num) rfl }
    | _ + 2, j => j.elim0
  minus_attachment i j := match i, j with | 0, j => mCleanAtt1 j | _ + 1, j => j.elim0
  minus_shadows_disjoint _ j j' hne := (hne (Subsingleton.elim j j')).elim
  minus_pushed i j := match i, j with
    | 0, _ =>
      { collar := (homeoC (lvl (mXHeight 0))).comp (modelShadow.comp ⟨Subtype.val, continuous_subtype_val⟩)
        collar_root := fun t => by
          apply Subtype.ext; apply Prod.ext rfl; apply Subtype.ext; apply Prod.ext _ rfl
          change modelRef ((((1 + (0 : ℝ)) / 2 : ℝ) : ℂ) * psi.symm (loopC t), 0) = modelRef (((1 / 2 : ℝ) : ℂ) * psi.symm (loopC t), 0); norm_num
        along_time := ContinuousMap.const _ (-1 : ℝ)
        along_arrive := fun _ => Prod.ext (by change mXHeight 0 = mBHeight 1 + (-1); unfold mBHeight mXHeight; norm_num) rfl }
    | _ + 1, j => j.elim0
  origD_off_plus_collar i j st _ := by
    rcases i with _ | _ | k
    · exact j.elim0
    · rintro ⟨_, ⟨s, rfl⟩, he⟩
      have h1 := congrArg (fun p : ℝ × ModelFour => p.2.val.1 0) he
      linarith [modelM2Sphere_x0_ge_nine s, (abs_le.mp (modelShadow_x0_le_one st.val)).2]
    · exact j.elim0
  origD_off_minus_collar i j st _ := by
    rcases i with _ | k
    · rintro ⟨_, ⟨s, rfl⟩, he⟩
      have h1 := congrArg (fun p : ℝ × ModelFour => p.2.val.1 0) he
      linarith [modelM2Sphere_x0_ge_nine s, (abs_le.mp (modelShadow_x0_le_one st.val)).2]
    · exact j.elim0
end Poincare4D.H3Y
end Mod_H3YModelMiddleR5F

-- === BEGIN H3YModelPackageR5F ===
section Mod_H3YModelPackageR5F
-- stripped: import H3YModelMiddleR5F

/-! # H3YModelPackageR5F — T1/T2/T3 B-active MODEL inhabitant & obstruction-free check (MODEL)
HONESTY LABEL: this is a MODEL in `ModelFour`. It shows that the contract R5F is not contradictory
on a B-active configuration. It is NOT the anchored H2/H3 object and closes no leaf of H3. -/
-- stripped: noncomputable section
-- stripped: set_option autoImplicit false

open Set Function Metric Topology TopologicalSpace
open scoped ContinuousMap unitInterval

namespace Poincare4D.H3Y

open Poincare4D.H3Y.Model

def bActiveModelPassR5F : PassR5F MS bActiveModelMiddleR5F where
  basis _ := LinearEquiv.refl ℤ _
  matching _ := Equiv.refl _
  delta _ _ _ := rfl
  descending := MS.origD
  embedded i _ := (lvl (mXHeight i)).isClosedEmbedding.comp modelM2Sphere_closedEmbedding
  pass_off_plus_collar := bActiveModelMiddleR5F.origD_off_plus_collar
  pass_off_minus_collar := bActiveModelMiddleR5F.origD_off_minus_collar
  pass_negligible i := by
    rcases i with _ | _ | k
    · have hE : {x : MS.M2 0 | (∃ k, x ∈ range (MS.origD 0 k)) ∨ ∃ α, x ∈ MS.augA 0 α} = lvl (mXHeight 0) '' range modelM2Sphere := by
        ext x; constructor
        · rintro (⟨_, s, rfl⟩ | ⟨_, s, rfl⟩) <;> exact ⟨modelM2Sphere s, mem_range_self s, rfl⟩
        · rintro ⟨_, ⟨s, rfl⟩, rfl⟩; exact Or.inl ⟨0, s, rfl⟩
      rw [hE]; exact pi1Negligible_homeo (lvl (mXHeight 0)) modelFour_simplyConnected modelM2_compl_simplyConnected
    · have hE : {x : MS.M2 1 | (∃ k, x ∈ range (MS.origD 1 k)) ∨ ∃ α, x ∈ MS.augA 1 α} = lvl (mXHeight 1) '' range modelM2Sphere := by
        ext x; constructor
        · rintro (⟨_, s, rfl⟩ | ⟨_, s, rfl⟩) <;> exact ⟨modelM2Sphere s, mem_range_self s, rfl⟩
        · rintro ⟨_, ⟨s, rfl⟩, rfl⟩; exact Or.inl ⟨0, s, rfl⟩
      rw [hE]; exact pi1Negligible_homeo (lvl (mXHeight 1)) modelFour_simplyConnected modelM2_compl_simplyConnected
    · have hE : {x : MS.M2 (k + 2) | (∃ k', x ∈ range (MS.origD (k + 2) k')) ∨ ∃ α, x ∈ MS.augA (k + 2) α} = ∅ := by
        ext x; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_or, not_exists]
        exact ⟨fun k' => k'.elim0, fun α => α.elim0⟩
      rw [hE]; exact pi1Negligible_empty_lvl (mXHeight (k + 2))

def bActiveModelTowersR5F : TowersR5F MS bActiveModelMiddleR5F bActiveModelPassR5F where
  Xcount _ := 0
  Xtree _ j := j.elim0
  XtowerCarrier _ j := j.elim0
  Xcollar _ j := j.elim0
  Xradius _ j := j.elim0
  Xradius_ok _ j := j.elim0
  negligible i := by
    have hEq : {x : MS.M2 i | (∃ k, x ∈ range (bActiveModelPassR5F.descending i k)) ∨ (∃ α, x ∈ MS.augA i α) ∨
        ∃ t : Fin 0, x ∈ t.elim0} =
        {x : MS.M2 i | (∃ k, x ∈ range (bActiveModelPassR5F.descending i k)) ∨ ∃ α, x ∈ MS.augA i α} := by
      ext x; simp only [mem_setOf_eq]; exact ⟨fun h => h.elim Or.inl (fun h2 => h2.elim Or.inr (fun ⟨t, _⟩ => t.elim0)),
        fun h => h.elim Or.inl (fun h2 => Or.inr (Or.inl h2))⟩
    rw [hEq]; exact bActiveModelPassR5F.pass_negligible i
  X_off_D _ t := t.elim0
  X_off_A _ t := t.elim0
  X_off_plus _ t := t.elim0
  X_off_minus _ t := t.elim0
  X_off_plus_collar _ _ _ t := t.elim0
  X_off_minus_collar _ _ _ t := t.elim0
  minusSourceFraming i j := match i, j with
    | 0, _ => ⟨(homeoC (lvl (mXHeight 0))).comp modelGluedDisk, _, _, modelFraming_mapHomeo (lvl (mXHeight 0)), modelFraming_mapHomeo_defect_zero (lvl (mXHeight 0))⟩
    | _ + 1, j => j.elim0
  minusTargetFraming i j := match i, j with
    | 0, _ => ⟨(homeoC (lvl (mBHeight 1))).comp modelGluedDisk, modelFraming_mapHomeo (lvl (mBHeight 1)), modelFraming_mapHomeo_defect_zero (lvl (mBHeight 1))⟩
    | _ + 1, j => j.elim0
  Xframing _ j := j.elim0

/-- T2 GATE ROOT (MODEL ONLY): coherent B-active MODEL inhabitant of `PackageR5F`.
Connected middle, 6 ≥ 5 slabs, one B1 tower with two distinct opposite-sign physical hits,
Point 1 normalized heights pinned to `cuts 1`, Point 2 zero-defect Whitney framing, Row 10
`frame_in_tower`. Rules out a contradictory R5F contract; NOT the actual anchored H2/H3 object. -/
def bActiveModelPackageR5F : PackageR5F bActiveModelSceneR5F where
  middle := bActiveModelMiddleR5F
  ident i v α := by simp [MS, bActiveModelSceneR5F, bActiveModelMiddleR5F, LinearEquiv.funCongrLeft]
  pass := bActiveModelPassR5F
  towers := bActiveModelTowersR5F

theorem bActiveModel_is_active : ActivePackageR5F bActiveModelSceneR5F :=
  ⟨⟨0, by decide⟩, ⟨bActiveModelPackageR5F⟩⟩

/-- T1 GATE ROOT (MODEL ONLY): `ActivePackageR5F` is inhabited by the coherent B-active MODEL
scene `bActiveModelSceneR5F` in `ModelFour`. Rules out a contradictory R5F contract; NOT the
anchored H2/H3 object and closes no leaf of H3. -/
theorem activePackageR5F_inhabited :
    ∃ S : Poincare4D.H3Y.H3SceneR5F, Poincare4D.H3Y.ActivePackageR5F S :=
  ⟨bActiveModelSceneR5F, bActiveModel_is_active⟩

/-- T2 COMPILED OBSTRUCTION-FREE CHECK (MODEL ONLY): applies every `sceneR5F_*` obstruction check
from `H3YChecksR5F` directly to `bActiveModelPackageR5F`, proving none of the obstructions in
`CHANGES_R5F.md` applies to this coherent B-active MODEL inhabitant. -/
theorem bActiveModel_obstruction_free :
    5 ≤ bActiveModelSceneR5F.slabCount ∧
    (0 < bActiveModelSceneR5F.Bcount 1) ∧
    (∀ i, PathConnectedSpace (bActiveModelSceneR5F.Xmiddle i)) ∧
    (bActiveModelPackageR5F.middle.Bpair 1 0).first ≠ (bActiveModelPackageR5F.middle.Bpair 1 0).second ∧
    (∀ i x, bActiveModelSceneR5F.charBHeight i x = bActiveModelSceneR5F.Bcut1 i) ∧
    (∀ i x, bActiveModelSceneR5F.charXHeight i x = bActiveModelSceneR5F.Xcut1 i) ∧
    (∀ i, Bijective (bActiveModelSceneR5F.unverifiedMap i)) ∧
    (∀ i j, RelativeGaugeExtension (rootR_pos _)
      (bActiveModelPackageR5F.towers.minusSourceFraming i j).read.seamGauge
      (bActiveModelPackageR5F.towers.minusSourceFraming i j).read.outerGauge) ∧
    (∀ i j, RelativeGaugeExtension (rootR_pos _)
      (bActiveModelPackageR5F.towers.minusTargetFraming i j).read.seamGauge
      (bActiveModelPackageR5F.towers.minusTargetFraming i j).read.outerGauge) ∧
    (∀ i j, range (bActiveModelPackageR5F.middle.BminusCollar i j).frame ⊆
      bActiveModelPackageR5F.middle.BminusCarrier i j) :=
  ⟨by decide,
   by decide,
   bActiveModelPackageR5F.middle.middle_connected,
   (bActiveModelPackageR5F.middle.Bpair 1 0).distinct,
   fun _ _ => rfl,
   fun _ _ => rfl,
   fun _ => ⟨fun _ _ h => h, fun y => ⟨y, rfl⟩⟩,
   fun i j => ((bActiveModelPackageR5F.towers.minusSourceFraming i j).read.defect_zero_iff_extension).mp
     (bActiveModelPackageR5F.towers.minusSourceFraming i j).defect_zero,
   fun i j => ((bActiveModelPackageR5F.towers.minusTargetFraming i j).read.defect_zero_iff_extension).mp
     (bActiveModelPackageR5F.towers.minusTargetFraming i j).defect_zero,
   fun i j => (bActiveModelPackageR5F.middle.BminusCollar i j).frame_in_tower⟩

#print axioms activePackageR5F_inhabited
#print axioms bActiveModelPackageR5F
#print axioms bActiveModel_is_active
#print axioms bActiveModel_obstruction_free
end Poincare4D.H3Y
end Mod_H3YModelPackageR5F

