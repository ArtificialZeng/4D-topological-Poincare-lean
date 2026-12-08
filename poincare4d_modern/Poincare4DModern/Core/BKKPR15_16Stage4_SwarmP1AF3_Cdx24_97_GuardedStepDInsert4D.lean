import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_96_GuardedStepDPreparation4D

set_option autoImplicit false
set_option maxRecDepth 4096
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

set_option hygiene false in
macro "cdx24_sd_corridor_insert" : tactic => `(tactic| (
    let pk (j : B.Idx) (hj : e j < n + 1) :
        Σ (ρ : ℝ) (Φ : Euc4 → M),
          FramedWhitneyDiscOnCollar4D r η_W K_full ρ Φ :=
      if h : e j < n then st.pack j h else ⟨ρ_new, Φ_new, W_new⟩
    have hpk_lt : ∀ j hj (h : e j < n), pk j hj = st.pack j h := fun j hj h => by
      dsimp only [pk]; rw [dite_eq_left h]
    have hpk_eq : ∀ j hj (h : ¬ e j < n), j = i₀ ∧ pk j hj = ⟨ρ_new, Φ_new, W_new⟩ := fun j hj h =>
      ⟨he_inj (by omega), by dsimp only [pk]; rw [dite_eq_right h]⟩
    refine ⟨{
      pack := pk
      hρ0 := fun j hj => by by_cases h : e j < n; rw [hpk_lt j hj h]; exact st.hρ0 j h
                            rw [(hpk_eq j hj h).2]; exact hρn0
      hρ1 := fun j hj => by by_cases h : e j < n; rw [hpk_lt j hj h]; exact st.hρ1 j h
                            rw [(hpk_eq j hj h).2]; exact hρn1
      hΦ_sm := fun j hj => by by_cases h : e j < n; rw [hpk_lt j hj h]; exact st.hΦ_sm j h
                              rw [(hpk_eq j hj h).2]; exact hΦn_sm
      hΦ_inj := fun j hj => by by_cases h : e j < n; rw [hpk_lt j hj h]; exact st.hΦ_inj j h
                               rw [(hpk_eq j hj h).2]; exact hΦn_inj
      hΦ_bij := fun j hj => by by_cases h : e j < n; rw [hpk_lt j hj h]; exact st.hΦ_bij j h
                               rw [(hpk_eq j hj h).2]; exact hΦn_bij
      hCol_sub := fun j hj => by
        by_cases h : e j < n
        · rw [hpk_lt j hj h]; exact st.hCol_sub j h
        · obtain ⟨rfl, he⟩ := hpk_eq j hj h; rw [he]; exact hColn_sub
      hW_shell := fun j hj => by
        by_cases h : e j < n
        · rw [hpk_lt j hj h]; exact st.hW_shell j h
        · obtain ⟨rfl, he⟩ := hpk_eq j hj h; rw [he]; exact hShelln
      hF_eq := fun j hj => by
        by_cases h : e j < n
        · rw [hpk_lt j hj h]; exact st.hF_eq j h
        · obtain ⟨rfl, he⟩ := hpk_eq j hj h; rw [he]; exact hFn_eq
      hG_eq := fun j hj => by
        by_cases h : e j < n
        · rw [hpk_lt j hj h]; exact st.hG_eq j h
        · obtain ⟨rfl, he⟩ := hpk_eq j hj h; rw [he]; exact hGn_eq
      hOff_Farc := fun j hj => by
        by_cases h : e j < n
        · rw [hpk_lt j hj h]; exact st.hOff_Farc j h
        · rw [(hpk_eq j hj h).2]; exact hOff_F_i0
      hOff_Garc := fun j hj => by
        by_cases h : e j < n
        · rw [hpk_lt j hj h]; exact st.hOff_Garc j h
        · rw [(hpk_eq j hj h).2]; exact hOff_G_i0
      hFin_M0 := fun j hj α => by
        by_cases h : e j < n
        · rw [hpk_lt j hj h]; exact st.hFin_M0 j h α
        · rw [(hpk_eq j hj h).2]
          by_cases hα : α ∈ B_fin
          · let kb := eB.symm ⟨α, hα⟩; have hkb : B_idx kb = α := by simp [B_idx, kb]
            refine ((hFinBn kb).preimage (f := Prod.map id Subtype.val)
              (Function.Injective.prodMap Function.injective_id Subtype.val_injective).injOn).subset ?_
            rintro ⟨p, v⟩ ⟨hp, hEq⟩
            exact ⟨hp, v.2, by dsimp only [Prod.map, id]; rw [hkb, discCoreMap4D_eq_core]; exact hEq⟩
          · refine Set.finite_empty.subset ?_; rintro ⟨p, v⟩ ⟨hp, hEq⟩
            obtain ⟨kb, hkb⟩ := hB_of α p v (parabLensInt2D_subset_parabLens2D hp) hEq
            exact hα (hkb ▸ (eB kb).2)
      hTr_M0 := fun j hj α p v hp hEq => by
        by_cases h : e j < n
        · rw [hpk_lt j hj h] at hEq ⊢; exact st.hTr_M0 j h α p v hp hEq
        · rw [(hpk_eq j hj h).2] at hEq ⊢
          obtain ⟨kb, hkb⟩ := hB_of α p v (parabLensInt2D_subset_parabLens2D hp) hEq
          have := (hTrBn kb p hp v.1 v.2 (by rw [hkb, discCoreMap4D_eq_core]; exact hEq)).1
          rwa [hkb] at this
      hNoDP_W_M0 := fun j hj α p v hp hEq => by
        by_cases h : e j < n
        · rw [hpk_lt j hj h] at hEq ⊢; exact st.hNoDP_W_M0 j h α p v hp hEq
        · rw [(hpk_eq j hj h).2] at hEq ⊢
          obtain ⟨kb, hkb⟩ := hB_of α p v (parabLensInt2D_subset_parabLens2D hp) hEq
          exact (hTrBn kb p hp v.1 v.2 (by rw [hkb, discCoreMap4D_eq_core]; exact hEq)).2
      hNoDP_M0_M0 := fun j hj α p v hp hEq v' hv' => by
        by_cases h : e j < n
        · rw [hpk_lt j hj h] at hEq hv'; exact st.hNoDP_M0_M0 j h α p v hp hEq v' hv'
        · rw [(hpk_eq j hj h).2] at hEq hv'
          by_contra hne
          obtain ⟨kb, hkb⟩ := hB_of α p v (parabLensInt2D_subset_parabLens2D hp) hEq
          exact hPbadn p hp (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl
            (Set.mem_iUnion.mpr ⟨kb, (v, v'), ⟨Ne.symm hne, by rw [hkb]; exact hEq.symm.trans hv'.symm⟩,
              by rw [hkb]; exact hEq.symm⟩))))))))))
      hNoCross_M0_M0 := fun j hj α β hαβ p v hp hEq ⟨w, hw⟩ => by
        by_cases h : e j < n
        · rw [hpk_lt j hj h] at hEq hw; exact st.hNoCross_M0_M0 j h α β hαβ p v hp hEq ⟨w, hw⟩
        · rw [(hpk_eq j hj h).2] at hEq hw
          obtain ⟨k₁, hk₁⟩ := hB_of α p v (parabLensInt2D_subset_parabLens2D hp) hEq
          obtain ⟨k₂, hk₂⟩ := hB_of β p w (parabLensInt2D_subset_parabLens2D hp) hw.symm
          have hk : k₁ ≠ k₂ := fun he => hαβ (hk₁.symm.trans ((congrArg B_idx he).trans hk₂))
          exact hPbadn p hp (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
            (Set.mem_iUnion.mpr ⟨k₁, Set.mem_iUnion.mpr ⟨k₂, by
              rw [ite_eq_left hk]
              exact ⟨(v, w), by rw [hk₁, hk₂]; exact hEq.symm.trans hw.symm, by rw [hk₁]; exact hEq.symm⟩⟩⟩))))))))))
      hNoPar_M0 := fun j hj α c p v hp hEq ⟨u, hu⟩ => by
        by_cases h : e j < n
        · rw [hpk_lt j hj h] at hEq hu; exact st.hNoPar_M0 j h α c p v hp hEq ⟨u, hu⟩
        · rw [(hpk_eq j hj h).2] at hEq hu
          obtain ⟨kb, hkb⟩ := hB_of α p v (parabLensInt2D_subset_parabLens2D hp) hEq
          obtain ⟨tb, htb⟩ := hT_of c p u (parabLensInt2D_subset_parabLens2D hp) hu.symm
          exact hPbadn p hp (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
            (Set.mem_iUnion.mpr ⟨kb, Set.mem_iUnion.mpr ⟨tb, (u, v),
              by rw [htb, hkb]; exact hu.trans hEq, by rw [hkb]; exact hEq.symm⟩⟩)))))))
      hFin_par := fun j hj c => by
        by_cases h : e j < n
        · rw [hpk_lt j hj h]; exact st.hFin_par j h c
        · rw [(hpk_eq j hj h).2]
          by_cases hc : c ∈ T_fin
          · let tb := eT.symm ⟨c, hc⟩; have htb : T_idx tb = c := by simp [T_idx, tb]
            refine ((hFinTn tb).preimage (f := Prod.map id Subtype.val)
              (Function.Injective.prodMap Function.injective_id Subtype.val_injective).injOn).subset ?_
            rintro ⟨p, u⟩ ⟨hp, hEq⟩
            exact ⟨hp, u.2, by dsimp only [Prod.map, id]; rw [htb, discCoreMap4D_eq_core]; exact hEq⟩
          · refine Set.finite_empty.subset ?_; rintro ⟨p, u⟩ ⟨hp, hEq⟩
            obtain ⟨tb, htb⟩ := hT_of c p u (parabLensInt2D_subset_parabLens2D hp) hEq
            exact hc (htb ▸ (eT tb).2)
      hTr_par := fun j hj c p u hp hEq => by
        by_cases h : e j < n
        · rw [hpk_lt j hj h] at hEq ⊢; exact st.hTr_par j h c p u hp hEq
        · rw [(hpk_eq j hj h).2] at hEq ⊢
          obtain ⟨tb, htb⟩ := hT_of c p u (parabLensInt2D_subset_parabLens2D hp) hEq
          have := (hTrTn tb p hp u.1 u.2 (by rw [htb, discCoreMap4D_eq_core]; exact hEq)).1
          rwa [htb] at this
      hNoDP_W_par := fun j hj c p u hp hEq => by
        by_cases h : e j < n
        · rw [hpk_lt j hj h] at hEq ⊢; exact st.hNoDP_W_par j h c p u hp hEq
        · rw [(hpk_eq j hj h).2] at hEq ⊢
          obtain ⟨tb, htb⟩ := hT_of c p u (parabLensInt2D_subset_parabLens2D hp) hEq
          exact (hTrTn tb p hp u.1 u.2 (by rw [htb, discCoreMap4D_eq_core]; exact hEq)).2
      hNoDP_par_par := fun j hj c p u hp hEq u' hu' => by
        by_cases h : e j < n
        · rw [hpk_lt j hj h] at hEq hu'; exact st.hNoDP_par_par j h c p u hp hEq u' hu'
        · rw [(hpk_eq j hj h).2] at hEq hu'
          by_contra hne
          obtain ⟨tb, htb⟩ := hT_of c p u (parabLensInt2D_subset_parabLens2D hp) hEq
          exact hPbadn p hp (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
            (Set.mem_iUnion.mpr ⟨tb, (u, u'), ⟨Ne.symm hne, by rw [htb]; exact hEq.symm.trans hu'.symm⟩,
              by rw [htb]; exact hEq.symm⟩)))))))))
      hFin_cross := fun i hi j hj hij => by
        by_cases h1 : e i < n <;> by_cases h2 : e j < n
        · rw [hpk_lt i hi h1, hpk_lt j hj h2]; exact st.hFin_cross i h1 j h2 hij
        · rw [hpk_lt i hi h1, (hpk_eq j hj h2).2]
          refine ((hFinWn (aOf i h1)).image Prod.swap).subset ?_
          rintro ⟨p, q⟩ ⟨hp, hq, hEq⟩
          exact ⟨(q, p), ⟨hq, hp, by rw [hW_aOf i h1]; exact hEq.symm⟩, rfl⟩
        · rw [(hpk_eq i hi h1).2, hpk_lt j hj h2]
          refine (hFinWn (aOf j h2)).subset ?_
          rintro ⟨p, q⟩ ⟨hp, hq, hEq⟩; exact ⟨hp, hq, by rw [hW_aOf j h2]; exact hEq⟩
        · exact False.elim (hij ((hpk_eq i hi h1).1.trans (hpk_eq j hj h2).1.symm))
      hCross_int := fun i hi j hj hij p hp q hq hEq => by
        by_cases h1 : e i < n <;> by_cases h2 : e j < n
        · rw [hpk_lt i hi h1, hpk_lt j hj h2] at hEq; exact st.hCross_int i h1 j h2 hij p hp q hq hEq
        · rw [hpk_lt i hi h1, (hpk_eq j hj h2).2] at hEq
          have := hTrWn (aOf i h1) q hq p hp (by rw [hW_aOf i h1]; exact hEq.symm)
          exact ⟨this.2.1, this.1⟩
        · rw [(hpk_eq i hi h1).2, hpk_lt j hj h2] at hEq
          have := hTrWn (aOf j h2) p hp q hq (by rw [hW_aOf j h2]; exact hEq)
          exact ⟨this.1, this.2.1⟩
        · exact False.elim (hij ((hpk_eq i hi h1).1.trans (hpk_eq j hj h2).1.symm))
      hTr_cross := fun i hi j hj hij p hp q hq => by
        by_cases h1 : e i < n <;> by_cases h2 : e j < n
        · rw [hpk_lt i hi h1, hpk_lt j hj h2]; exact st.hTr_cross i h1 j h2 hij p hp q hq
        · rw [hpk_lt i hi h1, (hpk_eq j hj h2).2]; intro hEq
          have := (hTrWn (aOf i h1) q hq p hp (by rw [hW_aOf i h1]; exact hEq.symm)).2.2.1
          rw [hW_aOf i h1] at this; exact cdx24_sd_s24c_tr_symm this hEq
        · rw [(hpk_eq i hi h1).2, hpk_lt j hj h2]; intro hEq
          have := (hTrWn (aOf j h2) p hp q hq (by rw [hW_aOf j h2]; exact hEq)).2.2.1
          rw [hW_aOf j h2] at this; exact this hEq
        · exact False.elim (hij ((hpk_eq i hi h1).1.trans (hpk_eq j hj h2).1.symm))
      hNoDP_cross := fun i hi j hj hij p hp q hq hEq p' hp' hpp' => by
        by_cases h1 : e i < n <;> by_cases h2 : e j < n
        · rw [hpk_lt i hi h1] at hEq ⊢; rw [hpk_lt j hj h2] at hEq
          exact st.hNoDP_cross i h1 j h2 hij p hp q hq hEq p' hp' hpp'
        · rw [hpk_lt i hi h1] at hEq ⊢; rw [(hpk_eq j hj h2).2] at hEq
          intro hdp
          have hq_int := (hTrWn (aOf i h1) q hq p hp (by rw [hW_aOf i h1]; exact hEq.symm)).1
          exact hPbadn q hq_int (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
            (Set.mem_iUnion.mpr ⟨aOf i h1, (p, p'), ⟨hp, hp', Ne.symm hpp', by
              rw [hW_aOf i h1]; exact hdp.symm⟩, by rw [hW_aOf i h1]; exact hEq⟩))))))
        · rw [(hpk_eq i hi h1).2] at hEq ⊢; rw [hpk_lt j hj h2] at hEq
          exact (hTrWn (aOf j h2) p hp q hq (by rw [hW_aOf j h2]; exact hEq)).2.2.2 p' hp' hpp'
        · exact False.elim (hij ((hpk_eq i hi h1).1.trans (hpk_eq j hj h2).1.symm))
      hNoM0_cross := fun i hi j hj hij α p v hp hEq ⟨q, hq, hqEq⟩ => by
        by_cases h1 : e i < n <;> by_cases h2 : e j < n
        · rw [hpk_lt i hi h1] at hEq hqEq; rw [hpk_lt j hj h2] at hqEq
          exact st.hNoM0_cross i h1 j h2 hij α p v hp hEq ⟨q, hq, hqEq⟩
        · rw [hpk_lt i hi h1] at hEq hqEq; rw [(hpk_eq j hj h2).2] at hqEq
          have hq_int := (hTrWn (aOf i h1) q hq p (parabLensInt2D_subset_parabLens2D hp)
            (by rw [hW_aOf i h1]; exact hqEq)).1
          obtain ⟨kb, hkb⟩ := hB_of α q v hq (hqEq.trans hEq)
          exact hPbadn q hq_int (Or.inl (Or.inl (Or.inr
            (Set.mem_iUnion.mpr ⟨aOf i h1, Set.mem_iUnion.mpr ⟨kb, (p, v),
              ⟨hp, by rw [hW_aOf i h1, hkb]; exact hEq⟩, by rw [hW_aOf i h1]; exact hqEq.symm⟩⟩))))
        · rw [(hpk_eq i hi h1).2] at hEq hqEq; rw [hpk_lt j hj h2] at hqEq
          have hp_int := (hTrWn (aOf j h2) p (parabLensInt2D_subset_parabLens2D hp) q hq
            (by rw [hW_aOf j h2]; exact hqEq.symm)).1
          have hq_int := (hTrWn (aOf j h2) p (parabLensInt2D_subset_parabLens2D hp) q hq
            (by rw [hW_aOf j h2]; exact hqEq.symm)).2.1
          obtain ⟨kb, hkb⟩ := hB_of α p v (parabLensInt2D_subset_parabLens2D hp) hEq
          exact hPbadn p hp_int (Or.inl (Or.inl (Or.inr
            (Set.mem_iUnion.mpr ⟨aOf j h2, Set.mem_iUnion.mpr ⟨kb, (q, v),
              ⟨hq_int, by rw [hW_aOf j h2, hkb]; exact hqEq.trans hEq⟩,
              by rw [hW_aOf j h2]; exact hqEq⟩⟩))))
        · exact False.elim (hij ((hpk_eq i hi h1).1.trans (hpk_eq j hj h2).1.symm))
      hNoPar_cross := fun i hi j hj hij c p u hp hEq ⟨q, hq, hqEq⟩ => by
        by_cases h1 : e i < n <;> by_cases h2 : e j < n
        · rw [hpk_lt i hi h1] at hEq hqEq; rw [hpk_lt j hj h2] at hqEq
          exact st.hNoPar_cross i h1 j h2 hij c p u hp hEq ⟨q, hq, hqEq⟩
        · rw [hpk_lt i hi h1] at hEq hqEq; rw [(hpk_eq j hj h2).2] at hqEq
          have hq_int := (hTrWn (aOf i h1) q hq p (parabLensInt2D_subset_parabLens2D hp)
            (by rw [hW_aOf i h1]; exact hqEq)).1
          obtain ⟨tb, htb⟩ := hT_of c q u hq (hqEq.trans hEq)
          exact hPbadn q hq_int (Or.inl (Or.inr
            (Set.mem_iUnion.mpr ⟨aOf i h1, Set.mem_iUnion.mpr ⟨tb, (p, u),
              ⟨hp, by rw [hW_aOf i h1, htb]; exact hEq⟩, by rw [hW_aOf i h1]; exact hqEq.symm⟩⟩)))
        · rw [(hpk_eq i hi h1).2] at hEq hqEq; rw [hpk_lt j hj h2] at hqEq
          have hq_int := (hTrWn (aOf j h2) p (parabLensInt2D_subset_parabLens2D hp) q hq
            (by rw [hW_aOf j h2]; exact hqEq.symm)).2.1
          obtain ⟨tb, htb⟩ := hT_of c p u (parabLensInt2D_subset_parabLens2D hp) hEq
          exact hPbadn p hp (Or.inl (Or.inr
            (Set.mem_iUnion.mpr ⟨aOf j h2, Set.mem_iUnion.mpr ⟨tb, (q, u),
              ⟨hq_int, by rw [hW_aOf j h2, htb]; exact hqEq.trans hEq⟩,
              by rw [hW_aOf j h2]; exact hqEq⟩⟩)))
        · exact False.elim (hij ((hpk_eq i hi h1).1.trans (hpk_eq j hj h2).1.symm))
      hCross_uniq := fun i hi p hp j₁ hj₁ q₁ j₂ hj₂ q₂ h1i h2i hq₁ hq₂ hEq₁ hEq₂ => by
        by_cases h1 : e i < n
        · rw [hpk_lt i hi h1] at hEq₁ hEq₂
          by_cases hj1 : e j₁ < n <;> by_cases hj2 : e j₂ < n
          · rw [hpk_lt j₁ hj₁ hj1] at hEq₁; rw [hpk_lt j₂ hj₂ hj2] at hEq₂
            exact st.hCross_uniq i h1 p hp j₁ hj1 q₁ j₂ hj2 q₂ h1i h2i hq₁ hq₂ hEq₁ hEq₂
          · rw [hpk_lt j₁ hj₁ hj1] at hEq₁; rw [(hpk_eq j₂ hj₂ hj2).2] at hEq₂
            have hq2i := (hTrWn (aOf i h1) q₂ hq₂ p hp (by rw [hW_aOf i h1]; exact hEq₂.symm)).1
            have ha : aOf i h1 ≠ aOf j₁ hj1 := fun h => h1i.symm (by
              have := congrArg W_idx h; simpa [W_idx, aOf] using this)
            exact False.elim (hPbadn q₂ hq2i (Or.inl (Or.inl (Or.inl (Or.inr
              (Set.mem_iUnion.mpr ⟨aOf i h1, Set.mem_iUnion.mpr ⟨aOf j₁ hj1, by
                rw [ite_eq_left ha]
                exact ⟨(p, q₁), ⟨hp, hq₁, by rw [hW_aOf i h1, hW_aOf j₁ hj1]; exact hEq₁⟩,
                  by rw [hW_aOf i h1]; exact hEq₂⟩⟩⟩))))))
          · rw [(hpk_eq j₁ hj₁ hj1).2] at hEq₁; rw [hpk_lt j₂ hj₂ hj2] at hEq₂
            have hq1i := (hTrWn (aOf i h1) q₁ hq₁ p hp (by rw [hW_aOf i h1]; exact hEq₁.symm)).1
            have ha : aOf i h1 ≠ aOf j₂ hj2 := fun h => h2i.symm (by
              have := congrArg W_idx h; simpa [W_idx, aOf] using this)
            exact False.elim (hPbadn q₁ hq1i (Or.inl (Or.inl (Or.inl (Or.inr
              (Set.mem_iUnion.mpr ⟨aOf i h1, Set.mem_iUnion.mpr ⟨aOf j₂ hj2, by
                rw [ite_eq_left ha]
                exact ⟨(p, q₂), ⟨hp, hq₂, by rw [hW_aOf i h1, hW_aOf j₂ hj2]; exact hEq₂⟩,
                  by rw [hW_aOf i h1]; exact hEq₁⟩⟩⟩))))))
          · obtain ⟨rfl, he1⟩ := hpk_eq j₁ hj₁ hj1
            obtain ⟨hj2e, he2⟩ := hpk_eq j₂ hj₂ hj2
            rw [he1] at hEq₁; rw [he2] at hEq₂
            refine ⟨hj2e.symm, ?_⟩
            by_contra hqne
            exact (hTrWn (aOf i h1) q₁ hq₁ p hp (by rw [hW_aOf i h1]; exact hEq₁.symm)).2.2.2
              q₂ hq₂ (Ne.symm hqne) (hEq₂.symm.trans hEq₁)
        · obtain ⟨rfl, hei⟩ := hpk_eq i hi h1
          have hj1 : e j₁ < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj₁) fun h => h1i (he_inj (h.trans hi₀.symm))
          have hj2 : e j₂ < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj₂) fun h => h2i (he_inj (h.trans hi₀.symm))
          rw [hei] at hEq₁ hEq₂; rw [hpk_lt j₁ hj₁ hj1] at hEq₁; rw [hpk_lt j₂ hj₂ hj2] at hEq₂
          have hpi := (hTrWn (aOf j₁ hj1) p hp q₁ hq₁ (by rw [hW_aOf j₁ hj1]; exact hEq₁)).1
          by_cases hjj : j₁ = j₂
          · subst hjj; refine ⟨rfl, ?_⟩
            by_contra hqne
            exact hPbadn p hpi (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
              (Set.mem_iUnion.mpr ⟨aOf j₁ hj1, (q₁, q₂),
                ⟨hq₁, hq₂, hqne, by rw [hW_aOf j₁ hj1]; exact hEq₁.symm.trans hEq₂⟩,
                by rw [hW_aOf j₁ hj1]; exact hEq₁.symm⟩))))))
          · have ha : aOf j₁ hj1 ≠ aOf j₂ hj2 := fun h => hjj (by
              have := congrArg W_idx h; simpa [W_idx, aOf] using this)
            exact False.elim (hPbadn p hpi (Or.inl (Or.inl (Or.inl (Or.inr
              (Set.mem_iUnion.mpr ⟨aOf j₁ hj1, Set.mem_iUnion.mpr ⟨aOf j₂ hj2, by
                rw [ite_eq_left ha]
                exact ⟨(q₁, q₂), ⟨hq₁, hq₂, by rw [hW_aOf j₁ hj1, hW_aOf j₂ hj2]; exact hEq₁.symm.trans hEq₂⟩,
                  by rw [hW_aOf j₁ hj1]; exact hEq₁.symm⟩⟩⟩))))))
      hRoute := fun j hj k p v hp he => by
        by_cases h : e j < n
        · rw [hpk_lt j hj h] at he ⊢
          exact st.hRoute j h k p v hp he
        · rw [(hpk_eq j hj h).2] at he ⊢
          exact hRouten p hp (Set.mem_iUnion.mpr ⟨k,v,he.symm⟩)
      hFin_whit := fun j hj l => by
        by_cases h : e j < n
        · rw [hpk_lt j hj h]; exact st.hFin_whit j h l
        · rw [(hpk_eq j hj h).2]
          by_cases hl : l ∈ Q_fin
          · let qb := eQ.symm ⟨l, hl⟩; have hqb : Q_idx qb = l := by simp [Q_idx, qb]
            refine (hFinQn qb).subset fun p ⟨hp, w, hw⟩ => ⟨hp, w.1, w.2, ?_⟩
            rw [hqb, discCoreMap4D_eq_core]; exact hw
          · refine Set.finite_empty.subset fun p ⟨hp, w, hw⟩ => hl ?_
            exact (Qv.Q.S.whitney_lf.finite_nonempty_inter_compact hShell_cpt).mem_toFinset.mpr
              ⟨W_new.wCore p, (Qv.Q.S.whitney l).range_core_subset ⟨w, hw⟩, hWn_shell p hp⟩
    }, fun j hj => hpk_lt j (Nat.lt_succ_of_lt hj) hj⟩
  ))

end Poincare4DModern.Core
