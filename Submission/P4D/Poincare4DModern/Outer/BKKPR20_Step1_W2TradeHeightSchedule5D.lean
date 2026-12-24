import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_OneFourTradingAndSameLevel5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Finite height scheduling for handle-trading twists. The bound for
one height layer uses the original field, even if other layers have
already been edited. Thus the spacing of the radial blocks is chosen
once, not recursively as a function of the accumulated spread. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical
private abbrev Euc5 := Euc 5

/-- A monotone height trajectory with uniformly controlled pieces in a
finite height partition is uniformly controlled globally. Repeated visits
to a single height band are harmless, because it is an interval. -/
theorem w2_spread_of_finite_height_partition
    (N : ℕ) (c : ℕ → ℝ) (hmono : Monotone c)
    {a b D : ℝ} (hab : a ≤ b) (hD : 0 ≤ D)
    (f r : ℝ → ℝ) (hf : ContinuousOn f (Icc a b)) (hfm : MonotoneOn f (Icc a b))
    (ha : c 0 ≤ f a) (hb : f b ≤ c (N+1))
    (hpiece : ∀ j < N+1, ∀ s t, a ≤ s → s ≤ t → t ≤ b →
      c j ≤ f s → f t ≤ c (j+1) → |r t-r s| ≤ D) :
    |r b-r a| ≤ (N+1:ℝ)*D := by
  induction N generalizing a b with
  | zero => simpa using hpiece 0 (by omega) a b le_rfl hab le_rfl ha hb
  | succ N ih =>
    by_cases hbelow : f b ≤ c (N+1)
    · have h := ih hab hf hfm ha hbelow (fun j hj => hpiece j (by omega))
      push_cast at h ⊢
      linarith
    · by_cases habove : c (N+1) ≤ f a
      · have h := hpiece (N+1) (by omega) a b le_rfl hab le_rfl habove hb
        push_cast
        nlinarith
      · have ⟨m,hm,he⟩ := intermediate_value_Icc hab hf ⟨le_of_not_ge habove,le_of_not_ge hbelow⟩
        have hleft := ih hm.1 (hf.mono (Icc_subset_Icc le_rfl hm.2))
          (hfm.mono (Icc_subset_Icc le_rfl hm.2)) ha he.le
          (fun j hj s t hs hst ht hs' ht' => hpiece j (by omega) s t hs hst (ht.trans hm.2) hs' ht')
        have hright := hpiece (N+1) (by omega) m b hm.1 hm.2 le_rfl he.ge hb
        calc
          |r b-r a| ≤ |r b-r m|+|r m-r a| := by
            rw [show r b-r a = (r b-r m)+(r m-r a) by ring]
            exact abs_add_le _ _
          _ ≤ D+(N+1:ℝ)*D := add_le_add hright hleft
          _ = (↑(N+1)+1)*D := by push_cast; ring


theorem w2_spread_of_gap_isolated_blocks_on_curve
    {M : Type*} [TopologicalSpace M] [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {r_sm : M → ℝ} (hr_cont : Continuous r_sm)
    {X_old X_new : SmoothVectorField 5 M} {R L : ℝ} (hR : 0 ≤ R) (hL : 0 ≤ L)
    (hXold_spread : ∀ (a b : ℝ), a ≤ b → ∀ (γ : ℝ → M),
      IsPosCollinearCurve X_old γ a b → |r_sm (γ b) - r_sm (γ a)| ≤ R)
    {K : ℕ → Set M} {A B : ℕ → ℝ}
    (hAB_le : ∀ m, A m ≤ B m)
    (hAB_width : ∀ m, B m - A m ≤ L)
    (hAB_gap : ∀ m, B m + R < A (m + 1))
    (hK_sub : ∀ m, ∀ w ∈ K m, A m < r_sm w ∧ r_sm w < B m)
    {a b : ℝ} (hab : a ≤ b) {γ : ℝ → M}
    (hγ : IsPosCollinearCurve X_new γ a b)
    (hX_out : ∀ t ∈ Set.Ioo a b, (∀ m : ℕ, γ t ∉ K m) → X_new.toFun (γ t) = X_old.toFun (γ t)) :
    |r_sm (γ b) - r_sm (γ a)| ≤ L + 2 * R := by
  have hA_mono : StrictMono A := strictMono_nat_of_lt_succ fun m => by linarith [hAB_le m, hAB_gap m]
  have hB_mono : StrictMono B := strictMono_nat_of_lt_succ fun m => by linarith [hAB_le (m + 1), hAB_gap m]
  let h : ℝ → ℝ := fun t => r_sm (γ t)
  have hh_cont : ContinuousOn h (Set.Icc a b) := hr_cont.comp_continuousOn hγ.1
  -- Core sublemma: if `h` stays strictly inside `(B m, A (m + 1))` on `(s₁, s₂)`, then `|h s₂ - h s₁| ≤ R`.
  have hgap_inside : ∀ (m : ℕ) {s₁ s₂ : ℝ}, a ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ b →
      (∀ t ∈ Set.Ioo s₁ s₂, B m < h t ∧ h t < A (m + 1)) →
      |h s₂ - h s₁| ≤ R := by
    intro m s₁ s₂ ha1 h12 h2b hins
    have hγ_old : IsPosCollinearCurve X_old γ s₁ s₂ :=
      isPosCollinearCurve_congr_eq (isPosCollinearCurve_mono hγ ha1 h2b) fun t ht =>
        hX_out t ⟨ha1.trans_lt ht.1,ht.2.trans_le h2b⟩ fun j hj => by
          have hj_b := hK_sub j (γ t) hj
          have hti := hins t ht
          by_cases hjm : j ≤ m
          · have : B j ≤ B m := hB_mono.monotone hjm
            linarith [hj_b.2, hti.1]
          · have : A (m + 1) ≤ A j := hA_mono.monotone (by omega)
            linarith [hj_b.1, hti.2]
    exact hXold_spread s₁ s₂ h12 γ hγ_old
  -- No left-to-right gap crossing:
  have hno_lr : ∀ (m : ℕ) {u v : ℝ}, u ∈ Set.Icc a b → v ∈ Set.Icc a b → u ≤ v →
      h u ≤ B m → A (m + 1) ≤ h v → False := by
    intro m u v hu hv huv hhu hhv
    have hsub_uv : Set.Icc u v ⊆ Set.Icc a b := Set.Icc_subset_Icc hu.1 hv.2
    have hh_uv : ContinuousOn h (Set.Icc u v) := hh_cont.mono hsub_uv
    let S₁ : Set ℝ := Set.Icc u v ∩ h ⁻¹' Set.Iic (B m)
    have hS₁_cpt : IsCompact S₁ :=
      isCompact_Icc.of_isClosed_subset (hh_uv.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
        Set.inter_subset_left
    obtain ⟨t₁, ht₁S, ht₁_max⟩ := hS₁_cpt.exists_isMaxOn ⟨u, ⟨le_rfl, huv⟩, hhu⟩ continuousOn_id
    have hsub_t1v : Set.Icc t₁ v ⊆ Set.Icc a b := Set.Icc_subset_Icc (le_trans hu.1 ht₁S.1.1) hv.2
    have hh_t1v : ContinuousOn h (Set.Icc t₁ v) := hh_cont.mono hsub_t1v
    let S₂ : Set ℝ := Set.Icc t₁ v ∩ h ⁻¹' Set.Ici (A (m + 1))
    have hS₂_cpt : IsCompact S₂ :=
      isCompact_Icc.of_isClosed_subset (hh_t1v.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
        Set.inter_subset_left
    obtain ⟨t₂, ht₂S, ht₂_min⟩ := hS₂_cpt.exists_isMinOn ⟨v, ⟨ht₁S.1.2, le_rfl⟩, hhv⟩ continuousOn_id
    have ht₁_le : h t₁ ≤ B m := ht₁S.2
    have ht₂_ge : A (m + 1) ≤ h t₂ := ht₂S.2
    have ht₁_lt_t₂ : t₁ < t₂ := lt_of_le_of_ne ht₂S.1.1 fun hEq => by
      rw [← hEq] at ht₂_ge; linarith [hAB_gap m]
    have hins : ∀ t ∈ Set.Ioo t₁ t₂, B m < h t ∧ h t < A (m + 1) := fun t ht => by
      constructor
      · by_contra hle; push Not at hle
        exact not_lt.mpr (ht₁_max ⟨⟨le_trans ht₁S.1.1 ht.1.le, le_trans ht.2.le ht₂S.1.2⟩, hle⟩) ht.1
      · by_contra hge; push Not at hge
        exact not_lt.mpr (ht₂_min ⟨⟨ht.1.le, le_trans ht.2.le ht₂S.1.2⟩, hge⟩) ht.2
    have hsp := hgap_inside m (le_trans hu.1 ht₁S.1.1) ht₁_lt_t₂.le (le_trans ht₂S.1.2 hv.2) hins
    have hdiff : A (m + 1) - B m ≤ |h t₂ - h t₁| := le_trans (by linarith) (le_abs_self _)
    linarith [hAB_gap m]
  -- No right-to-left gap crossing:
  have hno_rl : ∀ (m : ℕ) {u v : ℝ}, u ∈ Set.Icc a b → v ∈ Set.Icc a b → u ≤ v →
      A (m + 1) ≤ h u → h v ≤ B m → False := by
    intro m u v hu hv huv hhu hhv
    have hsub_uv : Set.Icc u v ⊆ Set.Icc a b := Set.Icc_subset_Icc hu.1 hv.2
    have hh_uv : ContinuousOn h (Set.Icc u v) := hh_cont.mono hsub_uv
    let S₁ : Set ℝ := Set.Icc u v ∩ h ⁻¹' Set.Ici (A (m + 1))
    have hS₁_cpt : IsCompact S₁ :=
      isCompact_Icc.of_isClosed_subset (hh_uv.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
        Set.inter_subset_left
    obtain ⟨t₁, ht₁S, ht₁_max⟩ := hS₁_cpt.exists_isMaxOn ⟨u, ⟨le_rfl, huv⟩, hhu⟩ continuousOn_id
    have hsub_t1v : Set.Icc t₁ v ⊆ Set.Icc a b := Set.Icc_subset_Icc (le_trans hu.1 ht₁S.1.1) hv.2
    have hh_t1v : ContinuousOn h (Set.Icc t₁ v) := hh_cont.mono hsub_t1v
    let S₂ : Set ℝ := Set.Icc t₁ v ∩ h ⁻¹' Set.Iic (B m)
    have hS₂_cpt : IsCompact S₂ :=
      isCompact_Icc.of_isClosed_subset (hh_t1v.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
        Set.inter_subset_left
    obtain ⟨t₂, ht₂S, ht₂_min⟩ := hS₂_cpt.exists_isMinOn ⟨v, ⟨ht₁S.1.2, le_rfl⟩, hhv⟩ continuousOn_id
    have ht₁_ge : A (m + 1) ≤ h t₁ := ht₁S.2
    have ht₂_le : h t₂ ≤ B m := ht₂S.2
    have ht₁_lt_t₂ : t₁ < t₂ := lt_of_le_of_ne ht₂S.1.1 fun hEq => by
      rw [← hEq] at ht₂_le; linarith [hAB_gap m]
    have hins : ∀ t ∈ Set.Ioo t₁ t₂, B m < h t ∧ h t < A (m + 1) := fun t ht => by
      constructor
      · by_contra hle; push Not at hle
        exact not_lt.mpr (ht₂_min ⟨⟨ht.1.le, le_trans ht.2.le ht₂S.1.2⟩, hle⟩) ht.2
      · by_contra hge; push Not at hge
        exact not_lt.mpr (ht₁_max ⟨⟨le_trans ht₁S.1.1 ht.1.le, le_trans ht.2.le ht₂S.1.2⟩, hge⟩) ht.1
    have hsp := hgap_inside m (le_trans hu.1 ht₁S.1.1) ht₁_lt_t₂.le (le_trans ht₂S.1.2 hv.2) hins
    have hdiff : A (m + 1) - B m ≤ |h t₂ - h t₁| := le_trans (by linarith) (neg_le_abs _)
    linarith [hAB_gap m]
  -- Now split on whether `γ` visits any block `K m` on `(a, b)`:
  by_cases hvis : ∃ m : ℕ, ∃ t ∈ Set.Ioo a b, γ t ∈ K m
  · rcases hvis with ⟨m, t₀, ht₀, hγt₀⟩
    -- `γ` cannot visit any `K j` with `j ≠ m` on `(a, b)`:
    have honly_m : ∀ j : ℕ, ∀ t ∈ Set.Ioo a b, γ t ∈ K j → j = m := by
      intro j t ht hγt
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hhj : h t ≤ B (m - 1) := le_trans (hK_sub j (γ t) hγt).2.le (hB_mono.monotone (by omega))
        have hhm : A m ≤ h t₀ := (hK_sub m (γ t₀) hγt₀).1.le
        have hEqm : m - 1 + 1 = m := by omega
        rw [← hEqm] at hhm
        rcases le_total t t₀ with hle | hle
        · exact hno_lr (m - 1) ⟨ht.1.le, ht.2.le⟩ ⟨ht₀.1.le, ht₀.2.le⟩ hle hhj hhm
        · exact hno_rl (m - 1) ⟨ht₀.1.le, ht₀.2.le⟩ ⟨ht.1.le, ht.2.le⟩ hle hhm hhj
      · have hhm : h t₀ ≤ B m := (hK_sub m (γ t₀) hγt₀).2.le
        have hhj : A (m + 1) ≤ h t := le_trans (hA_mono.monotone (by omega)) (hK_sub j (γ t) hγt).1.le
        rcases le_total t₀ t with hle | hle
        · exact hno_lr m ⟨ht₀.1.le, ht₀.2.le⟩ ⟨ht.1.le, ht.2.le⟩ hle hhm hhj
        · exact hno_rl m ⟨ht.1.le, ht.2.le⟩ ⟨ht₀.1.le, ht₀.2.le⟩ hle hhj hhm
    let E : Set ℝ := Set.Icc a b ∩ h ⁻¹' Set.Icc (A m) (B m)
    have hE_cpt : IsCompact E :=
      isCompact_Icc.of_isClosed_subset (hh_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Icc)
        Set.inter_subset_left
    have ht₀E : t₀ ∈ E := ⟨⟨ht₀.1.le, ht₀.2.le⟩, (hK_sub m (γ t₀) hγt₀).1.le, (hK_sub m (γ t₀) hγt₀).2.le⟩
    obtain ⟨t_lo, htloE, htlo_min⟩ := hE_cpt.exists_isMinOn ⟨t₀, ht₀E⟩ continuousOn_id
    obtain ⟨t_hi, hthiE, hthi_max⟩ := hE_cpt.exists_isMaxOn ⟨t₀, ht₀E⟩ continuousOn_id
    have hlo_old : IsPosCollinearCurve X_old γ a t_lo :=
      isPosCollinearCurve_congr_eq (isPosCollinearCurve_mono hγ le_rfl htloE.1.2) fun t ht =>
        hX_out t ⟨ht.1,ht.2.trans_le htloE.1.2⟩ fun j hj => by
          have ht_ab : t ∈ Set.Ioo a b := ⟨ht.1, lt_of_lt_of_le ht.2 htloE.1.2⟩
          have hjm := honly_m j t ht_ab hj
          subst hjm
          have hmem : t ∈ E := ⟨⟨ht_ab.1.le, ht_ab.2.le⟩, (hK_sub j (γ t) hj).1.le, (hK_sub j (γ t) hj).2.le⟩
          exact not_lt.mpr (htlo_min hmem) ht.2
    have hhi_old : IsPosCollinearCurve X_old γ t_hi b :=
      isPosCollinearCurve_congr_eq (isPosCollinearCurve_mono hγ hthiE.1.1 le_rfl) fun t ht =>
        hX_out t ⟨hthiE.1.1.trans_lt ht.1,ht.2⟩ fun j hj => by
          have ht_ab : t ∈ Set.Ioo a b := ⟨lt_of_le_of_lt hthiE.1.1 ht.1, ht.2⟩
          have hjm := honly_m j t ht_ab hj
          subst hjm
          have hmem : t ∈ E := ⟨⟨ht_ab.1.le, ht_ab.2.le⟩, (hK_sub j (γ t) hj).1.le, (hK_sub j (γ t) hj).2.le⟩
          exact not_lt.mpr (hthi_max hmem) ht.1
    have h1 : |h t_lo - h a| ≤ R := hXold_spread a t_lo htloE.1.1 γ hlo_old
    have h2 : |h t_hi - h t_lo| ≤ L := by
      rw [abs_le]; constructor <;> linarith [htloE.2.1, htloE.2.2, hthiE.2.1, hthiE.2.2, hAB_width m]
    have h3 : |h b - h t_hi| ≤ R := hXold_spread t_hi b hthiE.1.2 γ hhi_old
    calc |h b - h a| = |(h b - h t_hi) + (h t_hi - h t_lo) + (h t_lo - h a)| := by ring_nf
      _ ≤ |(h b - h t_hi) + (h t_hi - h t_lo)| + |h t_lo - h a| := abs_add_le _ _
      _ ≤ |h b - h t_hi| + |h t_hi - h t_lo| + |h t_lo - h a| := by linarith [abs_add_le (h b - h t_hi) (h t_hi - h t_lo)]
      _ ≤ R + L + R := by linarith
      _ = L + 2 * R := by ring
  · push Not at hvis
    have hγ_old : IsPosCollinearCurve X_old γ a b :=
      isPosCollinearCurve_congr_eq hγ fun t ht => hX_out t ht fun m hm => hvis m t ht hm
    linarith [hXold_spread a b hab γ hγ_old]

/-- Actual field spread for finitely many height-separated families of radial edit
blocks. Only the original field's spread controls each band's gaps. -/
theorem w2_spread_of_height_scheduled_gap_blocks
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 5) M]
    [IsManifold (𝓘(ℝ,Euc 5)) ∞ M]
    {r F : M → ℝ} (hr : Continuous r)
    (hF : ContMDiff (𝓘(ℝ,Euc 5)) 𝓘(ℝ,ℝ) ∞ F)
    {X Y : SmoothVectorField 5 M} {R L : ℝ} (hR : 0 ≤ R) (hL : 0 ≤ L)
    (hY : ∀ x, 0 ≤ Y.lieDeriv F x)
    (hX : ∀ a b, a ≤ b → ∀ γ : ℝ → M, IsPosCollinearCurve X γ a b →
      |r (γ b)-r (γ a)| ≤ R)
    (N : ℕ) (c : ℕ → ℝ) (hc : Monotone c)
    (hbounds : ∀ x : M, c 0 ≤ F x ∧ F x ≤ c (N+1))
    (K : ℕ → ℕ → Set M) (A B : ℕ → ℕ → ℝ)
    (hAB : ∀ j m, A j m ≤ B j m)
    (hwidth : ∀ j m, B j m-A j m ≤ L)
    (hgap : ∀ j m, B j m+R < A j (m+1))
    (hK : ∀ j m x, x ∈ K j m → A j m < r x ∧ r x < B j m)
    (hYout : ∀ j < N+1, ∀ x : M, c j ≤ F x → F x ≤ c (j+1) →
      (∀ m : ℕ, x ∉ K j m) → Y.toFun x = X.toFun x) :
    ∀ a b, a ≤ b → ∀ γ : ℝ → M, IsPosCollinearCurve Y γ a b →
      |r (γ b)-r (γ a)| ≤ (N+1:ℝ)*(L+2*R) := by
  intro a b hab γ hγ
  have hm := isPosCollinearCurve_monotoneOn hγ hF hY
  refine w2_spread_of_finite_height_partition N c hc hab (by linarith) (F ∘ γ) (r ∘ γ)
    (hF.continuous.comp_continuousOn hγ.1) hm (hbounds _).1 (hbounds _).2 ?_
  intro j hj s t hs hst ht hf₁ hf₂
  refine w2_spread_of_gap_isolated_blocks_on_curve hr hR hL hX (hAB j) (hwidth j) (hgap j) (hK j)
    hst (isPosCollinearCurve_mono hγ hs ht) ?_
  intro u hu huout
  exact hYout j hj (γ u)
    (hf₁.trans (hm ⟨hs,hst.trans ht⟩ ⟨hs.trans hu.1.le,hu.2.le.trans ht⟩ hu.1.le))
    ((hm ⟨hs.trans hu.1.le,hu.2.le.trans ht⟩ ⟨hs.trans hst,ht⟩ hu.2.le).trans hf₂) huout

#print axioms w2_spread_of_finite_height_partition
#print axioms w2_spread_of_height_scheduled_gap_blocks
end Poincare4DModern.Outer
