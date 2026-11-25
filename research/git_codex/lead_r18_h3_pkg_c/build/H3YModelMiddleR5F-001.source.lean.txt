import H3YModelBCompl
/-! # H3YModelMiddleR5F — `Wfinal = Kmodelᶜ`, `modelB_negligible`, framing lift & `bActiveModelSceneR5F` (MODEL) -/
noncomputable section
set_option autoImplicit false
open Set Function Metric Topology TopologicalSpace
open scoped ContinuousMap unitInterval
namespace Poincare4D.H3Y.Model
open Poincare4D.H3Y
open Poincare4D.Section10Skeleton (Pi1Negligible)
open Poincare4D.CompactTriadInterface (Sphere2)
open Poincare4D.CoreCassonTarget (OpenAttachingRegion)
private theorem WA_sub_Kcompl : WA ⊆ Kmodelᶜ := by
  intro x hx; unfold WA at hx; rcases hx with ((((((hx | hx) | hx) | hx) | hx) | hx) | hx) | hx
  · exact hx.1
  · exact hSubA1 hx
  · exact hSubA2 hx
  · exact hSubA3 hx
  · exact hSubShad false (Or.inl rfl) hx
  · exact hSubShad false (Or.inr rfl) hx
  · exact hSubShad true (Or.inl rfl) hx
  · exact hSubShad true (Or.inr rfl) hx
private theorem WB_sub_Kcompl : WB ⊆ Kmodelᶜ := by
  intro x hx; unfold WB at hx; rcases hx with (((hx | hx) | hx) | hx) | hx
  · exact WA_sub_Kcompl hx
  · exact hSubB (fun q h => ⟨abs_lt.mpr ⟨by linarith [h.1], h.2.1⟩, h.2.2⟩) (fun q h => Or.inl (by rw [abs_of_pos (by linarith [h.1])]; exact h.1)) hx
  · exact hSubB (fun q h => ⟨abs_lt.mpr ⟨by linarith [h.1], by linarith [h.2.1]⟩, h.2.2⟩) (fun q h => Or.inl (by rw [abs_of_neg (by linarith [h.2.1])]; linarith [h.2.1])) hx
  · exact hSubB (fun q h => ⟨h.1, abs_lt.mpr ⟨by linarith [h.2.1], h.2.2⟩⟩) (fun q h => Or.inr (by rw [abs_of_pos (by linarith [h.2.1])]; exact h.2.1)) hx
  · exact hSubB (fun q h => ⟨h.1, abs_lt.mpr ⟨by linarith [h.2.1], by linarith [h.2.2]⟩⟩) (fun q h => Or.inr (by rw [abs_of_neg (by linarith [h.2.2])]; linarith [h.2.2])) hx
private theorem WC_sub_Kcompl : WC ⊆ Kmodelᶜ := by
  intro x hx; unfold WC at hx; rcases hx with (((hx | hx) | hx) | hx) | hx
  · exact WB_sub_Kcompl hx
  · exact hSubC (lo := 0) (hi := 3 / 8) (Or.inl rfl) (fun q h => ⟨abs_lt.mpr ⟨by linarith [h.1], h.2.1⟩, by linarith [h.1]⟩) hx
  · exact hSubC (lo := -3 / 8) (hi := 0) (Or.inl rfl) (fun q h => ⟨abs_lt.mpr ⟨by linarith [h.1], by linarith [h.2.1]⟩, by linarith [h.2.1]⟩) hx
  · exact hSubC (lo := 0) (hi := 3 / 8) (Or.inr rfl) (fun q h => ⟨abs_lt.mpr ⟨by linarith [h.1], h.2.1⟩, by linarith [h.1]⟩) hx
  · exact hSubC (lo := -3 / 8) (hi := 0) (Or.inr rfl) (fun q h => ⟨abs_lt.mpr ⟨by linarith [h.1], by linarith [h.2.1]⟩, by linarith [h.2.1]⟩) hx
private theorem WD_sub_Kcompl : WD ⊆ Kmodelᶜ := by
  intro x hx; unfold WD at hx; rcases hx with (((((hx | hx) | hx) | hx) | hx) | hx) | hx
  · exact WC_sub_Kcompl hx
  · exact liftOpen_sub_Kcompl (fun _ h => ⟨h.1, h.2.1⟩) (fun q h => ⟨h.1, abs_lt.mpr ⟨by linarith [h.2.1], h.2.2⟩⟩) (fun _ _ q h hd => by linarith [h.2.1, hd.2]) (fun _ hp _ _ ha => by linarith [hp.2.2.2.2, ha.1]) (fun _ hp _ _ ht => by linarith [hp.2.2.2.1, (mu_half_pair ht.1).1]) hx
  · exact liftOpen_sub_Kcompl (fun _ h => ⟨h.1, h.2.1⟩) (fun q h => ⟨h.1, abs_lt.mpr ⟨by linarith [h.2.1], by linarith [h.2.2]⟩⟩) (fun _ _ q h hd => by linarith [h.2.2, hd.2]) (fun _ hp _ _ ha => by linarith [hp.2.2.2.2, ha.1]) (fun _ hp _ _ ht => by linarith [hp.2.2.2.1, (mu_half_pair ht.1).1]) hx
  · exact liftOpen_sub_Kcompl (fun _ h => ⟨abs_lt.mpr ⟨by linarith [h.1], h.2.1⟩, abs_lt.mpr ⟨h.2.2.1, by linarith [h.2.2.2]⟩⟩) (fun q h => ⟨h.1, abs_lt.mpr ⟨by linarith [h.2.1], h.2.2⟩⟩) (fun _ _ q h hd => by linarith [h.2.1, hd.2]) (fun _ hp _ _ ha => by nlinarith [hp.1, ha.1]) (fun _ hp _ _ ht => by linarith [hp.2.2.2, (mu_half_pair ht.1).1]) hx
  · exact liftOpen_sub_Kcompl (fun _ h => ⟨abs_lt.mpr ⟨by linarith [h.1], h.2.1⟩, abs_lt.mpr ⟨h.2.2.1, by linarith [h.2.2.2]⟩⟩) (fun q h => ⟨h.1, abs_lt.mpr ⟨by linarith [h.2.1], by linarith [h.2.2]⟩⟩) (fun _ _ q h hd => by linarith [h.2.2, hd.2]) (fun _ hp _ _ ha => by nlinarith [hp.1, ha.1]) (fun _ hp _ _ ht => by linarith [hp.2.2.2, (mu_half_pair ht.1).1]) hx
  · exact liftOpen_sub_Kcompl (fun _ h => ⟨abs_lt.mpr ⟨by linarith [h.1], by linarith [h.2.1]⟩, abs_lt.mpr ⟨h.2.2.1, by linarith [h.2.2.2]⟩⟩) (fun q h => ⟨h.1, abs_lt.mpr ⟨by linarith [h.2.1], h.2.2⟩⟩) (fun _ _ q h hd => by linarith [h.2.1, hd.2]) (fun _ hp _ _ ha => by nlinarith [hp.2.1, ha.1]) (fun _ hp _ _ ht => by linarith [hp.2.2.2, (mu_half_pair ht.1).1]) hx
  · exact liftOpen_sub_Kcompl (fun _ h => ⟨abs_lt.mpr ⟨by linarith [h.1], by linarith [h.2.1]⟩, abs_lt.mpr ⟨h.2.2.1, by linarith [h.2.2.2]⟩⟩) (fun q h => ⟨h.1, abs_lt.mpr ⟨by linarith [h.2.1], by linarith [h.2.2]⟩⟩) (fun _ _ q h hd => by linarith [h.2.2, hd.2]) (fun _ hp _ _ ha => by nlinarith [hp.2.1, ha.1]) (fun _ hp _ _ ht => by linarith [hp.2.2.2, (mu_half_pair ht.1).1]) hx
theorem Wfinal_eq_Kcompl : Wfinal = Kmodelᶜ := by
  ext x; constructor
  · intro hx; unfold Wfinal at hx; rcases hx with (((hx | hx) | hx) | hx) | hx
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
    · exact inWA x (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨hxK, hm⟩)))))))
    · have ht0 : x.val.2 = 0 := by
        have hnn : 0 ≤ x.val.2 := by rcases x.property with h | h | ⟨-, h, -⟩ <;> linarith
        by_contra hne; exact hm (Or.inl (lt_of_le_of_ne hnn (Ne.symm hne)))
      have hcl : x.val.1 ∈ clU1 := by by_contra hn; exact hm (Or.inr hn)
      have hU2 : x.val.1 ∈ U2 := ⟨by linarith [hcl.1], by linarith [hcl.2.1], by linarith [hcl.2.2.1], by linarith [hcl.2.2.2]⟩
      have hB : (x.val.1 2, x.val.1 3) ∈ Bbox := ⟨hU2.2.2.1, hU2.2.2.2⟩
      have hnotD : ¬(x.val.1 1 = 0 ∧ x.val.1 3 = 0) := fun hd => hxK (Or.inl (Or.inl (by
        obtain ⟨s, hs⟩ := (dStd_mem_U2_iff hU2).mpr ((mem_modelD_iff _).mpr ⟨hd.1, hd.2⟩); exact ⟨s, Subtype.ext (Prod.ext hs ht0.symm)⟩)))
      have hnotA : ¬(x.val.1 0 ^ 2 + x.val.1 1 ^ 2 = 1 ∧ x.val.1 2 = 0) := fun ha => hxK (Or.inl (Or.inr (by
        obtain ⟨s, hs⟩ := (aStd_mem_U2_iff hU2).mpr ((mem_modelA_iff _).mpr ⟨ha.1, ha.2⟩); exact ⟨s, Subtype.ext (Prod.ext hs ht0.symm)⟩)))
      have hnotT : ¬(mu (⟨x.val.1 0, x.val.1 1⟩ - c0) ≤ 1 / 2 ∧ |x.val.1 2| ≤ 1 / 8 ∧ |x.val.1 3| ≤ 1 / 8) := fun ht => hxK (Or.inr ⟨ht0, ht.1, ht.2.1, ht.2.2⟩)
      rcases lt_trichotomy (x.val.1 1) 0 with h1n | h1z | h1p
      · rcases lt_trichotomy (x.val.1 0 ^ 2 + x.val.1 1 ^ 2) 1 with hrn | hrz | hrp
        · exact inWA x (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨by linarith, ⟨hU2.1, hU2.2.1, (abs_lt.mp hU2.2.1).1, h1n, hrn⟩, hB⟩)))))))
        · rcases lt_or_gt_of_ne (fun h => hnotA ⟨hrz, h⟩ : x.val.1 2 ≠ 0) with h2n | h2p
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
            have hout : 1 / 8 < |x.val.1 2| ∨ 1 / 8 < |x.val.1 3| := by by_contra h; exact hnotT ⟨hmu, not_lt.mp (not_or.mp h).1, not_lt.mp (not_or.mp h).2⟩
            rcases hout with h2 | h3
            · rcases lt_or_gt_of_ne (by intro h; rw [h] at h2; norm_num at h2 : x.val.1 2 ≠ 0) with h2n | h2p
              · exact inWB x (Or.inl (Or.inl (Or.inr ⟨by linarith, hdp, ⟨by linarith [(abs_lt.mp hU2.2.2.1).1], by rw [abs_of_neg h2n] at h2; linarith, hU2.2.2.2⟩⟩)))
              · exact inWB x (Or.inl (Or.inl (Or.inl (Or.inr ⟨by linarith, hdp, ⟨by rw [abs_of_pos h2p] at h2; linarith, (abs_lt.mp hU2.2.2.1).2, hU2.2.2.2⟩⟩))))
            · rcases lt_or_gt_of_ne (by intro h; rw [h] at h3; norm_num at h3 : x.val.1 3 ≠ 0) with h3n | h3p
              · exact inWB x (Or.inr ⟨by linarith, hdp, ⟨hU2.2.2.1, by linarith [(abs_lt.mp hU2.2.2.2).1], by rw [abs_of_neg h3n] at h3; linarith⟩⟩)
              · exact inWB x (Or.inl (Or.inr ⟨by linarith, hdp, ⟨hU2.2.2.1, by rw [abs_of_pos h3p] at h3; linarith, (abs_lt.mp hU2.2.2.2).2⟩⟩))
          · have hmu' : 1 / 2 < mu (⟨x.val.1 0, x.val.1 1⟩ - c0) := not_le.mp hmu
            let z := psi.symm ⟨x.val.1 0, x.val.1 1⟩
            have hzn : ‖z‖ = 2 * r0 * mu (⟨x.val.1 0, x.val.1 1⟩ - c0) := psiInv_norm _
            have hmu_lt : mu (⟨x.val.1 0, x.val.1 1⟩ - c0) < 1 := (mu_lt_iff_halfDisk _).mpr (by rw [sub_add_cancel]; exact ⟨h1p, hrn⟩)
            have hz1 : r0 < ‖z‖ := by rw [hzn]; nlinarith [r0_pos, hmu']
            have hz2 : ‖z‖ < 2 * r0 := by rw [hzn]; nlinarith [r0_pos]
            have hzne : z ≠ 0 := norm_pos_iff.mp (lt_trans r0_pos hz1)
            have hcoord : z.im ≠ 0 ∨ z.re ≠ 0 := by by_contra h; exact hzne (Complex.ext (not_ne_iff.mp (not_or.mp h).2) (not_ne_iff.mp (not_or.mp h).1))
            have hps : (x.val.1 0, x.val.1 1) = cToR2 (psi z) := by simp [z, cToR2]
            rcases hcoord with him | hre
            · rcases lt_or_gt_of_ne him with hn | hp
              · exact inWA x (Or.inl (Or.inl (Or.inr ⟨by linarith, ⟨z, ⟨hz1, hz2, by linarith⟩, hps.symm⟩, hB⟩)))
              · exact inWA x (Or.inl (Or.inl (Or.inl (Or.inr ⟨by linarith, ⟨z, ⟨hz1, hz2, by linarith⟩, hps.symm⟩, hB⟩))))
            · let z' := -Complex.I * z
              have hz'n : ‖z'‖ = ‖z‖ := by simp [z']
              have hz'im : z'.im = -z.re := by simp [z']
              have hps' : (x.val.1 0, x.val.1 1) = cToR2 (psi (mulIHomeo z')) := by
                have hmI : mulIHomeo z' = z := by simp [mulIHomeo, z', ← mul_assoc]
                rw [hmI]; exact hps
              rcases lt_or_gt_of_ne hre with hn | hp
              · exact inWA x (Or.inl (Or.inr ⟨by linarith, ⟨z', ⟨by rw [hz'n]; exact hz1, by rw [hz'n]; exact hz2, by rw [hz'im]; linarith⟩, hps'.symm⟩, hB⟩))
              · exact inWA x (Or.inr ⟨by linarith, ⟨z', ⟨by rw [hz'n]; exact hz1, by rw [hz'n]; exact hz2, by rw [hz'im]; linarith⟩, hps'.symm⟩, hB⟩)
        · rcases lt_or_gt_of_ne (fun h => hnotA ⟨hrz, h⟩ : x.val.1 2 ≠ 0) with h2n | h2p
          · exact inWC x (Or.inl (Or.inl (Or.inr ⟨by linarith, ⟨hU2.1, hU2.2.1, by linarith, by linarith⟩, ⟨by linarith [(abs_lt.mp hU2.2.2.1).1], h2n, hU2.2.2.2⟩⟩)))
          · exact inWC x (Or.inl (Or.inl (Or.inl (Or.inr ⟨by linarith, ⟨hU2.1, hU2.2.1, by linarith, by linarith⟩, ⟨h2p, (abs_lt.mp hU2.2.2.1).2, hU2.2.2.2⟩⟩))))
        · exact inWA x (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨by linarith, ⟨hU2.1, hU2.2.1, by linarith, by linarith⟩, hB⟩)))))
theorem modelFour_compl_simplyConnected : SimplyConnectedSet Kmodelᶜ := Wfinal_eq_Kcompl ▸ Wfinal_simplyConnected
theorem modelB_negligible : Pi1Negligible (X := ModelFour) Kmodel :=
  pi1Negligible_of_simplyConnected modelFour_simplyConnected modelFour_compl_simplyConnected
theorem simplyConnected_homeo {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {A : Set X} (hA : SimplyConnectedSet A) : SimplyConnectedSet (e '' A) := by
  refine ⟨hA.1.image e.continuous, fun y γ => ?_⟩
  have hmem : ∀ z : (e '' A : Set Y), e.symm z.val ∈ A := fun z => by rcases z.property with ⟨a, ha, he⟩; rwa [← he, e.symm_apply_apply]
  let x : A := ⟨e.symm y.val, hmem y⟩
  let f : C((e '' A : Set Y), A) := ⟨fun z => ⟨e.symm z.val, hmem z⟩, (e.symm.continuous.comp continuous_subtype_val).subtype_mk hmem⟩
  let g : C(A, (e '' A : Set Y)) := ⟨fun z => ⟨e z.val, mem_image_of_mem e z.property⟩, (e.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hgf : ∀ z : (e '' A : Set Y), g (f z) = z := fun z => Subtype.ext (e.apply_symm_apply z.val)
  have hm := (hA.2 x (γ.map f.continuous)).map g
  have hp_eq : (γ.map f.continuous).map g.continuous = γ.cast (hgf y) (hgf y) := by ext t; exact congrArg Subtype.val (hgf (γ t))
  have hq_eq : (Path.refl x).map g.continuous = (Path.refl y).cast (hgf y) (hgf y) := by ext t; exact congrArg Subtype.val (hgf y)
  rw [hp_eq, hq_eq] at hm; rcases hm with ⟨F⟩
  exact mkPathHomotopy ⟨fun st => F st, F.continuous⟩ (fun t => F.map_zero_left t) (fun t => F.map_one_left t)
    (fun s => (F.prop' s 0 (Or.inl rfl)).trans (by simp [Path.cast, γ.source]))
    (fun s => (F.prop' s 1 (Or.inr rfl)).trans (by simp [Path.cast, γ.target]))
theorem pi1Negligible_homeo {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {K : Set X} (hX : SimplyConnectedSet (univ : Set X)) (hC : SimplyConnectedSet Kᶜ) : Pi1Negligible (e '' K) := by
  have hY : SimplyConnectedSet (univ : Set Y) := by
    have hu : e '' (univ : Set X) = univ := e.surjective.range_eq ▸ image_univ; rw [← hu]; exact simplyConnected_homeo e hX
  have hCY : SimplyConnectedSet (e '' K)ᶜ := by
    have hc : e '' Kᶜ = (e '' K)ᶜ := by
      ext y; exact ⟨fun ⟨x, hx, he⟩ ⟨x', hx', he'⟩ => hx (e.injective (he.trans he'.symm) ▸ hx'),
        fun hy => ⟨e.symm y, fun hk => hy ⟨e.symm y, hk, e.apply_symm_apply y⟩, e.apply_symm_apply y⟩⟩
    rw [← hc]; exact simplyConnected_homeo e hC
  exact pi1Negligible_of_simplyConnected hY hCY
theorem pi1Negligible_empty_homeo {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (hX : SimplyConnectedSet (univ : Set X)) : Pi1Negligible (∅ : Set Y) := by
  simpa using pi1Negligible_homeo e (K := ∅) hX (by simpa using hX)
theorem r0_half_lt : r0 / 2 < rootR unaryTree := by change r0 / 2 < r0; linarith [r0_pos]
def modelFraming_mapHomeo {L : Type} [TopologicalSpace L] (e : ModelFour ≃ₜ L) :
    GenericSourceFramingRead r0_half_lt ((homeoCM e).comp modelTargetFrame) rModel rModel_ok
      ((homeoCM e).comp modelGluedDisk) (range ((e ∘ toModelFour0) ∘ dStd)) (range ((e ∘ toModelFour0) ∘ aStd)) where
  outer :=
    { reference := modelRef, collar := modelCollar.trans e.toOpenPartialHomeomorph
      center_domain := fun z => ⟨trivial, ⟨(modelOuterRay.center_domain z).2, trivial⟩⟩, center_read := fun _ => rfl
      sample_domain := fun z => ⟨trivial, ⟨(modelOuterRay.sample_domain z).2, trivial⟩⟩, sample_normal := modelOuterRay.sample_normal
      d_read := fun x hx => by rw [← modelOuterRay.d_read x hx.1]; exact ⟨fun ⟨s, hs⟩ => ⟨s, e.injective hs⟩, fun ⟨s, hs⟩ => ⟨s, congrArg e hs⟩⟩
      a_read := fun x hx => by rw [← modelOuterRay.a_read x hx.1]; exact ⟨fun ⟨s, hs⟩ => ⟨s, e.injective hs⟩, fun ⟨s, hs⟩ => ⟨s, congrArg e hs⟩⟩ }
  tube := modelTube.trans e.toOpenPartialHomeomorph
  center_read := fun z => ⟨⟨(modelFramingRead.center_read z).1, trivial⟩, rfl⟩
  seam_in := fun z => ⟨trivial, by change e.symm (e (collarSeamProbe r0_half_lt modelTargetFrame rModel rModel_ok z)) ∈ modelTube.target; rw [e.symm_apply_apply]; exact modelFramingRead.seam_in z⟩
  outer_in := fun z => ⟨trivial, by change e.symm (e (modelOuterRay.sample z)) ∈ modelTube.target; rw [e.symm_apply_apply]; exact modelFramingRead.outer_in z⟩
  seam_base := fun z => by change (modelRefHomeo.symm (modelCollar.symm (e.symm (e (modelTargetFrame _))))).1 = z.val; rw [e.symm_apply_apply]; exact modelFramingRead.seam_base z
  outer_base := fun z => by change (modelRefHomeo.symm (modelCollar.symm (e.symm (e (modelOuterRay.sample z))))).1 = 2 * z.val; rw [e.symm_apply_apply]; exact modelFramingRead.outer_base z
  seam_nonzero := fun z => by change (modelRefHomeo.symm (modelCollar.symm (e.symm (e (modelTargetFrame _))))).2 ≠ 0; rw [e.symm_apply_apply]; exact modelFramingRead.seam_nonzero z
  outer_nonzero := fun z => by change (modelRefHomeo.symm (modelCollar.symm (e.symm (e (modelOuterRay.sample z))))).2 ≠ 0; rw [e.symm_apply_apply]; exact modelFramingRead.outer_nonzero z
theorem modelFraming_mapHomeo_defect_zero {L : Type} [TopologicalSpace L] (e : ModelFour ≃ₜ L) :
    (modelFraming_mapHomeo e).defect = 0 := by
  unfold GenericSourceFramingRead.defect
  have heq : (modelFraming_mapHomeo e).outerGauge = (modelFraming_mapHomeo e).seamGauge := by
    ext z
    have h1 : normalValue (modelFraming_mapHomeo e).tube (modelFraming_mapHomeo e).outer.sample (modelFraming_mapHomeo e).outer_in z = normalProbe rModel := by
      change (modelRefHomeo.symm (modelCollar.symm (e.symm (e (modelOuterRay.sample z))))).2 = normalProbe rModel
      rw [e.symm_apply_apply]; change (modelRefHomeo.symm (modelRefHomeo (2 * z.val, normalProbe rModel))).2 = _; simp
    have h2 : normalValue (modelFraming_mapHomeo e).tube (collarSeamProbe r0_half_lt ((homeoCM e).comp modelTargetFrame) rModel rModel_ok) (modelFraming_mapHomeo e).seam_in z = normalProbe rModel := by
      change (modelRefHomeo.symm (modelCollar.symm (e.symm (e (modelTargetFrame _))))).2 = normalProbe rModel
      rw [e.symm_apply_apply]; change (modelRefHomeo.symm (modelRefHomeo (z.val, normalProbe rModel))).2 = _; simp
    change normalValue (modelFraming_mapHomeo e).tube (modelFraming_mapHomeo e).outer.sample (modelFraming_mapHomeo e).outer_in z /
        ((‖normalValue (modelFraming_mapHomeo e).tube (modelFraming_mapHomeo e).outer.sample (modelFraming_mapHomeo e).outer_in z‖ : ℝ) : ℂ) =
      normalValue (modelFraming_mapHomeo e).tube (collarSeamProbe r0_half_lt ((homeoCM e).comp modelTargetFrame) rModel rModel_ok) (modelFraming_mapHomeo e).seam_in z /
        ((‖normalValue (modelFraming_mapHomeo e).tube (collarSeamProbe r0_half_lt ((homeoCM e).comp modelTargetFrame) rModel rModel_ok) (modelFraming_mapHomeo e).seam_in z‖ : ℝ) : ℂ)
    rw [h1, h2]
  rw [heq, sub_self]
private theorem modelRoot_mem (t : unitInterval) :
    (((1 / 2 : ℝ) : ℂ) * psi.symm (loopC t)) ∈ sphere (0 : ℂ) (rootR unaryTree) := by
  rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  change (1 / 2 : ℝ) * ‖psiInv (loopC t)‖ = r0; rw [psiInv_norm, loopC_mu]; ring
def modelRoot : C(unitInterval, OpenAttachingRegion unaryTree) :=
  ⟨fun t => (⟨((1 / 2 : ℝ) : ℂ) * psi.symm (loopC t), modelRoot_mem t⟩,
    ⟨0, by rw [mem_ball_zero_iff, norm_zero]; unfold GlobalSelfPlumbing.normalRadius; norm_num⟩),
   ((continuous_const.mul (psi.symm.continuous.comp loopC.continuous)).subtype_mk modelRoot_mem).prodMk continuous_const⟩
theorem modelRoot_covers (z : OpenAttachingRegion unaryTree) (hz : (z.2 : ℂ) = 0) : ∃ t, modelRoot t = z := by
  have hz1 : ‖z.1.val‖ = r0 := mem_sphere_zero_iff_norm.mp z.1.property
  have hmu : mu (psi (2 * z.1.val) - c0) = 1 := by
    change mu (psiFun (2 * z.1.val) - c0) = 1; rw [psiFun_mu, norm_mul, Complex.norm_ofNat, hz1]
    exact div_self (mul_pos two_pos r0_pos).ne'
  obtain ⟨t, ht⟩ := loopC_surj hmu
  refine ⟨t, Prod.ext (Subtype.ext ?_) (Subtype.ext hz.symm)⟩
  change ((1 / 2 : ℝ) : ℂ) * psi.symm (loopC t) = z.1.val; rw [ht, psi.symm_apply_apply]; push_cast; ring
theorem modelTargetRoot_in_tower (z : OpenAttachingRegion unaryTree) : modelTargetRoot z ∈ modelTowerCarrier := by
  have hz1 : ‖z.1.val‖ = r0 := mem_sphere_zero_iff_norm.mp z.1.property
  exact ⟨rfl, by change mu (psiFun z.1.val - c0) ≤ 1 / 2; rw [psiFun_mu, hz1]; exact (div_le_iff₀ (mul_pos two_pos r0_pos)).mpr (by linarith [r0_pos]),
    le_of_lt (lt_of_le_of_lt (Complex.abs_re_le_norm z.2.val) (mem_ball_zero_iff.mp z.2.property)),
    le_of_lt (lt_of_le_of_lt (Complex.abs_im_le_norm z.2.val) (mem_ball_zero_iff.mp z.2.property))⟩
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
theorem modelShadow_x0_le_one (st : unitInterval × unitInterval) : |(modelShadow st).val.1 0| ≤ 1 := by
  have hle : mu (⟨(modelShadow st).val.1 0, (modelShadow st).val.1 1⟩ - c0) ≤ 1 := by rw [modelShadow_mu]; linarith [st.1.property.2]
  have hhd := (mu_le_iff_halfDisk _).mp hle; rw [sub_add_cancel] at hhd; dsimp at hhd; exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
theorem modelShadow_injective : InjOn modelShadow {st : unitInterval × unitInterval | st.2.val < 1} := by
  intro st1 h1 st2 h2 heq
  have hs : st1.1 = st2.1 := Subtype.ext (by have hm1 := modelShadow_mu st1; have hm2 := modelShadow_mu st2; rw [heq] at hm1; linarith)
  have hre : modelRef ((((1 + st1.1.val) / 2 : ℝ) : ℂ) * psi.symm (loopC st1.2), 0) = modelRef ((((1 + st2.1.val) / 2 : ℝ) : ℂ) * psi.symm (loopC st2.2), 0) :=
    congrArg (fun p : ModelFour => p.val.1) heq
  have hz := congrArg Prod.fst (modelRefHomeo.injective hre); rw [hs] at hz
  have hne : (((1 + st2.1.val) / 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by linarith [st2.1.property.1] : (1 + st2.1.val) / 2 ≠ 0)
  exact Prod.ext hs (loopC_injOn h1 h2 (psi.symm.injective (mul_left_cancel₀ hne hz)))
abbrev lvl (h : ℝ) : ModelFour ≃ₜ ({p : ℝ × ModelFour | p.1 = h} : Set (ℝ × ModelFour)) := lvlGen h
theorem lvl_pathConnected (h : ℝ) : PathConnectedSpace {p : ℝ × ModelFour | p.1 = h} :=
  lvlGen_pathConnected h modelFour_simplyConnected.1
instance instNeZero_mB2_one : NeZero (mB2 1) := ⟨by decide⟩
instance instNeZero_mB3_one : NeZero (mB3 1) := ⟨by decide⟩
instance instNeZero_mBcount_one : NeZero (mBcount 1) := ⟨by decide⟩
instance instNeZero_mX3_zero : NeZero (mX3 0) := ⟨by decide⟩
instance instNeZero_mX3_one : NeZero (mX3 1) := ⟨by decide⟩
instance instSubsingleton_fin_mBcount (i : ℕ) : Subsingleton (Fin (mBcount i)) :=
  ⟨fun a b => by rcases i with _ | _ | k; exact a.elim0; exact Subsingleton.elim (α := Fin 1) a b; exact a.elim0⟩
end Poincare4D.H3Y.Model
namespace Poincare4D.H3Y
open Poincare4D.H3Y.Model
/-- The coherent B-active **MODEL** scene `bActiveModelSceneR5F : H3SceneR5F` (MODEL ONLY). -/
@[reducible] def bActiveModelSceneR5F : H3SceneR5F :=
  { Amb := ℝ × ModelFour, topAmb := inferInstance, t2Amb := inferInstance, height := fun p => p.1
    flowMap := fun t p => (p.1 + t, p.2), flowDom := univ, critical := ∅
    flow_zero := fun w => ⟨trivial, Prod.ext (add_zero _) rfl⟩, flow_strict := fun w _ _ ht _ => lt_add_of_pos_right w.1 ht
    Boffset := fun i => mBHeight i - H3.dir i * (1 / 2), Bscale := fun _ => 1, Bscale_pos := fun _ => one_pos, Bcut1 := fun _ => 1 / 2
    Xoffset := fun i => mXHeight i - H3.dir i * (1 / 2), Xscale := fun _ => 1, Xscale_pos := fun _ => one_pos, Xcut1 := fun _ => 1 / 2
    FixedCharB := fun _ => PUnit, FixedCharX := fun _ => PUnit
    charBVal := fun i _ => (mBHeight i, topBase), charXVal := fun i _ => (mXHeight i, topBase)
    charBHeight := fun _ _ => 1 / 2, charXHeight := fun _ _ => 1 / 2
    B_height := fun i _ => by dsimp [mBHeight]; ring, X_height := fun i _ => by dsimp [mXHeight]; ring
    slabCount := 6, slabCarrier := fun i s => {p : ℝ × ModelFour | p.1 = mBHeight i + (s.val : ℝ) / 10}
    Bcarrier := fun i => {p | p.1 = mBHeight i}, Xcarrier := fun i => {p | p.1 = mXHeight i}
    Bmiddle := fun i => {p | p.1 = mBHeight i}, Xmiddle := fun i => {p | p.1 = mXHeight i}, Xlower := fun i => {p | p.1 = mXHeight i}
    N1 := fun i => {p | p.1 = mBHeight i}, N7 := fun i => {p | p.1 = mBHeight i}
    M1 := fun i => {p | p.1 = mXHeight i}, M2 := fun i => {p | p.1 = mXHeight i}
    N1_sub_N7 := fun _ => subset_rfl, Bmiddle_sub_N7 := fun _ => subset_rfl, M1_sub_M2 := fun _ => subset_rfl
    charB_in_Bmiddle := fun _ _ => rfl, charX_in_Xmiddle := fun _ _ => rfl, N1_bdry := fun _ => ∅, N7_bdry := fun _ => ∅
    B2 := mB2, B3 := mB3, X2 := mX2, X3 := mX3, AIndex := fun i => Fin (mX3 i)
    unverifiedMap := fun _ => LinearMap.id, cellularBoundary := fun i => (LinearEquiv.funCongrLeft ℤ ℤ (exchEquiv i).symm).toLinearMap
    excision := fun i => (LinearEquiv.funCongrLeft ℤ ℤ (exchEquiv i).symm).bijective
    origD := fun i _ => (homeoCM (lvl (mXHeight i))).comp modelM2Sphere
    augA := fun i _ => range ((homeoCM (lvl (mXHeight i))).comp modelM2Sphere)
    Bcount := mBcount, Btree := fun _ _ => unaryTree
    BtowerCarrier := fun i _ => lvl (mBHeight i) '' modelTowerCarrier, BplusCarrier := fun i _ => lvl (mXHeight i) '' modelTowerCarrier
    BtargetRoot := fun i _ => (homeoCM (lvl (mBHeight i))).comp modelTargetRoot
    BplusRoot := fun i _ => (homeoCM (lvl (mXHeight i))).comp modelTargetRoot
    BtargetRoot_in := fun _ _ z => ⟨modelTargetRoot z, modelTargetRoot_in_tower z, rfl⟩
    BplusRoot_in := fun _ _ z => ⟨modelTargetRoot z, modelTargetRoot_in_tower z, rfl⟩ }
end Poincare4D.H3Y
